#!/usr/bin/env python3
"""
HORIZON SENTINEL — détection d'erreurs de prix et d'anomalies tarifaires.

Bibliothèque standard Python 3.11+ uniquement (aucune dépendance à installer).

Sources :
  - flux RSS (Dealabs, marchands, comparateurs…)
  - API Keepa : suivi d'ASIN + recherche de « deals » (chutes de prix Amazon FR/DE/IT/ES)
  - pages produit publiques contenant des données schema.org (JSON-LD)

Chaque prix relevé est stocké dans SQLite. La détection combine :
  médiane 30/90 j, MAD (z-score robuste), minimum historique, moyennes Keepa,
  motifs d'erreur décimale (x10 / x100) et mots-clés « erreur de prix ».

Alertes : Telegram (une alerte par offre, aucune notification si rien de nouveau).

Usage :
  python sentinel.py              # un passage complet
  python sentinel.py --dry-run    # affiche les alertes au lieu de les envoyer
  python sentinel.py --selftest   # teste la logique sur des données simulées (hors ligne)
"""
from __future__ import annotations

import argparse
import hashlib
import html
import json
import os
import re
import sqlite3
import statistics
import sys
import time
import tomllib
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from email.utils import format_datetime, parsedate_to_datetime

try:
    from zoneinfo import ZoneInfo
    PARIS = ZoneInfo("Europe/Paris")
except Exception:  # pragma: no cover
    PARIS = timezone(timedelta(hours=1))

HERE = os.path.dirname(os.path.abspath(__file__))
UA = "Mozilla/5.0 (X11; Linux x86_64) HorizonSentinel/1.0 (veille tarifaire personnelle)"
KEEPA_DOMAINS = {1: "amazon.com", 3: "amazon.de", 4: "amazon.fr", 8: "amazon.it", 9: "amazon.es"}


# --------------------------------------------------------------------------- utilitaires

def now_utc() -> datetime:
    return datetime.now(timezone.utc)


def paris_str(dt: datetime | None = None) -> str:
    return (dt or now_utc()).astimezone(PARIS).strftime("%d/%m/%Y %H:%M")


def http_get(url: str, timeout: int = 25, headers: dict | None = None) -> str:
    req = urllib.request.Request(url, headers={
        "User-Agent": UA,
        "Accept-Language": "fr-FR,fr;q=0.9,en;q=0.6",
        **(headers or {}),
    })
    with urllib.request.urlopen(req, timeout=timeout) as r:
        charset = r.headers.get_content_charset() or "utf-8"
        return r.read().decode(charset, "replace")


def http_post_form(url: str, data: dict, timeout: int = 20) -> str:
    body = urllib.parse.urlencode(data).encode()
    req = urllib.request.Request(url, data=body, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read().decode("utf-8", "replace")


PRICE_RE = re.compile(
    r"(?<![\d,.])(\d{1,3}(?:[   .]\d{3})+|\d+)(?:[,.](\d{1,2}))?\s?(?:€|eur\b|euros?\b)",
    re.I,
)
REF_RE = re.compile(
    r"(?:au lieu de|contre|prix barr[ée]|habituellement|était à|prix conseill[ée]|statt|anstatt|antes|en lugar de)\s*:?\s*"
    r"((?:\d{1,3}(?:[   .]\d{3})+|\d+)(?:[,.]\d{1,2})?\s?(?:€|eur\b|euros?\b))",
    re.I,
)
ERROR_KEYWORDS = re.compile(r"erreur de prix|error de precio|fallo de precio|erreur tarifaire|error fare|mistake fare|bug de prix|price error|prix bug|\bbug\b|erreur d'affichage|fehlpreis|preisfehler", re.I)
EXCLUDE_KEYWORDS = re.compile(
    r"/mois|par mois|abonnement|forfait|location|acompte|\bHT\b|hors taxes?|reconditionn|occasion|"
    r"contrefa|réplique|coque pour|housse pour|protection d'écran|câble pour",
    re.I,
)


def to_float(int_part: str, dec_part: str | None) -> float:
    digits = re.sub(r"[   .]", "", int_part)
    return float(f"{digits}.{dec_part or '0'}")


def parse_prices(text: str) -> list[float]:
    return [to_float(m.group(1), m.group(2)) for m in PRICE_RE.finditer(text or "")]


def parse_ref_price(text: str) -> float | None:
    m = REF_RE.search(text or "")
    if not m:
        return None
    p = parse_prices(m.group(1))
    return p[0] if p else None


def norm_key(*parts: str) -> str:
    s = " ".join(p or "" for p in parts).lower()
    s = PRICE_RE.sub(" ", s)
    s = re.sub(r"[^a-z0-9àâäéèêëîïôöùûüç]+", " ", s).strip()
    return hashlib.sha1(s.encode()).hexdigest()[:16]


def strip_html(s: str) -> str:
    return re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", s or ""))).strip()


# --------------------------------------------------------------------------- modèle

@dataclass
class Obs:
    key: str
    title: str
    price: float
    url: str
    source: str
    merchant: str | None = None
    seller: str | None = None
    category: str | None = None
    reference: str | None = None          # EAN / ASIN / SKU
    claimed_ref_price: float | None = None  # prix barré annoncé (non fiable par défaut)
    shipping: float | None = None
    in_stock: bool | None = None
    published: datetime | None = None
    keepa: dict = field(default_factory=dict)  # avg30, avg90, min (euros)
    sibling_ref: float | None = None       # médiane des autres variantes du même article (boutiques)
    text: str = ""                         # texte brut pour mots-clés

    @property
    def final_price(self) -> float:
        return self.price + (self.shipping or 0.0)


@dataclass
class Verdict:
    priority: str | None
    score: int
    unevaluated: list[str]
    confidence: str
    reference_price: float | None
    reference_label: str
    drop: float | None
    savings: float | None
    hist_min: float | None
    reasons: list[str]
    cancel_risk: str


# --------------------------------------------------------------------------- stockage

SCHEMA = """
CREATE TABLE IF NOT EXISTS prices (
  key TEXT, ts TEXT, price REAL, in_stock INTEGER, source TEXT, title TEXT, url TEXT, merchant TEXT
);
CREATE INDEX IF NOT EXISTS idx_prices_key_ts ON prices(key, ts);
CREATE TABLE IF NOT EXISTS alerts (
  key TEXT, ts TEXT, price REAL, priority TEXT, title TEXT, url TEXT
);
CREATE INDEX IF NOT EXISTS idx_alerts_key ON alerts(key, ts);
CREATE TABLE IF NOT EXISTS last (
  key TEXT PRIMARY KEY, price REAL, ts TEXT, since TEXT
);
CREATE TABLE IF NOT EXISTS runlog (
  ts TEXT, source TEXT, status TEXT, items INTEGER, detail TEXT
);
"""


class DB:
    def __init__(self, path: str):
        os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
        self.c = sqlite3.connect(path)
        self.c.executescript(SCHEMA)

    def history(self, key: str, days: int) -> list[tuple[datetime, float, int | None]]:
        since = (now_utc() - timedelta(days=days)).isoformat()
        rows = self.c.execute(
            "SELECT ts, price, in_stock FROM prices WHERE key=? AND ts>=? ORDER BY ts", (key, since)
        ).fetchall()
        return [(datetime.fromisoformat(t), p, s) for t, p, s in rows]

    def all_time_min(self, key: str) -> float | None:
        r = self.c.execute("SELECT MIN(price) FROM prices WHERE key=?", (key,)).fetchone()
        return r[0] if r and r[0] is not None else None

    def last_price(self, key: str):
        """Dernier prix connu : (prix, date du dernier relevé, date depuis laquelle ce prix est inchangé)."""
        r = self.c.execute("SELECT price, ts, since FROM last WHERE key=?", (key,)).fetchone()
        return (r[0], datetime.fromisoformat(r[1]), datetime.fromisoformat(r[2])) if r else None

    def record(self, o: Obs):
        """Historique compact : une ligne seulement si le prix change (ou une fois par semaine)."""
        now = now_utc()
        prev = self.last_price(o.key)
        changed = not prev or abs(prev[0] - o.final_price) >= 0.005
        if changed or now - prev[1] > timedelta(days=7):
            self.c.execute(
                "INSERT INTO prices VALUES (?,?,?,?,?,?,?,?)",
                (o.key, now.isoformat(), o.final_price,
                 None if o.in_stock is None else int(o.in_stock), o.source, o.title[:300], o.url, o.merchant),
            )
        since = now if changed else prev[2]
        self.c.execute("INSERT OR REPLACE INTO last VALUES (?,?,?,?)",
                       (o.key, o.final_price, now.isoformat(), since.isoformat()))

    def last_alert(self, key: str):
        return self.c.execute(
            "SELECT ts, price FROM alerts WHERE key=? ORDER BY ts DESC LIMIT 1", (key,)
        ).fetchone()

    def save_alert(self, o: Obs, v: Verdict):
        self.c.execute("INSERT INTO alerts VALUES (?,?,?,?,?,?)",
                       (o.key, now_utc().isoformat(), o.final_price, v.priority, o.title[:300], o.url))

    def log(self, source: str, status: str, items: int = 0, detail: str = ""):
        self.c.execute("INSERT INTO runlog VALUES (?,?,?,?,?)",
                       (now_utc().isoformat(), source, status, items, detail[:500]))

    def prune(self, keep_days: int = 180):
        cut = (now_utc() - timedelta(days=keep_days)).isoformat()
        self.c.execute("DELETE FROM prices WHERE ts<?", (cut,))
        self.c.execute("DELETE FROM last WHERE ts<?", ((now_utc() - timedelta(days=30)).isoformat(),))
        self.c.execute("DELETE FROM runlog WHERE ts<?", ((now_utc() - timedelta(days=30)).isoformat(),))

    def commit(self):
        self.c.commit()


# --------------------------------------------------------------------------- sources

def ns_local(tag: str) -> str:
    return tag.rsplit("}", 1)[-1].lower()


def parse_rss(xml_text: str, feed: dict) -> list[Obs]:
    out: list[Obs] = []
    root = ET.fromstring(xml_text)
    items = root.findall(".//item") or root.findall(".//{http://www.w3.org/2005/Atom}entry")
    for it in items:
        f: dict[str, str] = {}
        for child in it:
            name = ns_local(child.tag)
            val = child.text or child.attrib.get("href") or ""
            # Dealabs/Pepper expose souvent <pepper:merchant name=".." price="..">
            for a, v in child.attrib.items():
                f.setdefault(f"{name}.{ns_local(a)}", v)
            f.setdefault(name, val)
        title = strip_html(f.get("title", ""))
        link = f.get("link", "") or f.get("guid", "")
        desc = strip_html(f.get("description", "") or f.get("summary", "") or f.get("encoded", ""))
        text = f"{title} {desc}"
        if feed.get("error_feed"):
            text += " [erreur de prix]"  # flux dédié aux erreurs signalées

        price = None
        for k in ("price", "merchant.price"):
            if f.get(k):
                ps = parse_prices(str(f[k]).replace("€", "") + " €")
                if ps:
                    price = ps[0]
                    break
        if price is None:
            ps = parse_prices(title) or parse_prices(desc)
            price = ps[0] if ps else None
        if not price or price <= 0:
            continue

        merchant = f.get("merchant.name") or f.get("merchant") or None
        if not merchant:
            m = re.search(r"\b(?:chez|sur|@)\s+([A-Z][\w.\- ]{1,30})", title)
            merchant = m.group(1).strip() if m else None

        published = None
        for k in ("pubdate", "published", "updated", "date"):
            if f.get(k):
                try:
                    published = parsedate_to_datetime(f[k])
                except Exception:
                    try:
                        published = datetime.fromisoformat(f[k].replace("Z", "+00:00"))
                    except Exception:
                        pass
                break

        out.append(Obs(
            key="rss:" + norm_key(title, merchant or ""),
            title=title, price=price, url=link, source=feed.get("name", "RSS"),
            merchant=merchant, category=feed.get("category"),
            claimed_ref_price=parse_ref_price(text), published=published, text=text,
        ))
    return out


def fetch_rss(cfg: dict, db: DB) -> list[Obs]:
    out = []
    for feed in cfg.get("rss", []):
        try:
            obs = parse_rss(http_get(feed["url"]), feed)
            out += obs
            db.log(feed.get("name", feed["url"]), "ok", len(obs))
        except Exception as e:
            db.log(feed.get("name", feed["url"]), "erreur", 0, f"{type(e).__name__}: {e}")
    return out


def extract_jsonld_offers(page_html: str) -> list[dict]:
    """Retourne les objets Product trouvés dans les blocs JSON-LD."""
    products = []
    for block in re.findall(r'<script[^>]+application/ld\+json[^>]*>(.*?)</script>', page_html, re.S | re.I):
        try:
            data = json.loads(html.unescape(block.strip()))
        except Exception:
            continue
        stack = [data]
        while stack:
            d = stack.pop()
            if isinstance(d, list):
                stack += d
            elif isinstance(d, dict):
                t = d.get("@type")
                if t == "Product" or (isinstance(t, list) and "Product" in t):
                    products.append(d)
                stack += [v for v in d.values() if isinstance(v, (dict, list))]
    return products


def product_to_obs(p: dict, page: dict) -> Obs | None:
    offers = p.get("offers") or {}
    if isinstance(offers, list):
        offers = offers[0] if offers else {}
    if offers.get("@type") == "AggregateOffer":
        price = offers.get("lowPrice") or offers.get("price")
    else:
        price = offers.get("price")
    try:
        price = float(str(price).replace(",", "."))
    except (TypeError, ValueError):
        return None
    if offers.get("priceCurrency", "EUR") != "EUR":
        return None
    avail = str(offers.get("availability", ""))
    in_stock = None if not avail else ("InStock" in avail or "LimitedAvailability" in avail)
    seller = offers.get("seller", {})
    seller = seller.get("name") if isinstance(seller, dict) else None
    ref = p.get("gtin13") or p.get("gtin") or p.get("sku") or p.get("mpn")
    title = p.get("name") or page.get("label") or page["url"]
    return Obs(
        key="page:" + page["url"], title=title, price=price, url=page["url"], source="Page produit",
        merchant=page.get("merchant") or urllib.parse.urlparse(page["url"]).netloc.replace("www.", ""),
        seller=seller, category=page.get("category"), reference=ref, in_stock=in_stock, text=title,
    )


GIFT_RE = re.compile(r"carte[- ]cadeau|gift ?card|e-carte|bon d'achat|geschenkkarte|gutschein|cadeaux? offerts?|programme de fid", re.I)
# Variantes comparables entre elles : tailles et couleurs uniquement (pas modèles, lots, versions…)
SIZE_COLOR_RE = re.compile(r"taille|size|pointure|gr(ö|o)(ß|ss)e|talla|couleur|colou?r|farbe|coloris|teinte|width|largeur|length|longueur|^eu$|^us$|^uk$", re.I)
PACK_RE = re.compile(r"pack|lot|quantit|bundle|set", re.I)
DIM_RE = re.compile(r"\d+\s?[x×]\s?\d+")  # dimensions (literie, tapis…) : tailles non comparables entre elles
# Options de service vendues comme des « produits » (assurance, garantie, protection d'envoi…) : jamais des offres
SERVICE_RE = re.compile(r"worry[- ]?free|achat sans souci|warranty|extension de garantie|garantie (?:\d|étendue)|"
                        r"assurance|insurance|protection plan|shipping protection|package protection|care ?plan|"
                        r"\bseel\b|abonnement|subscription|forfait 4g|service (?:de réparation|client)", re.I)
PRICE_IN_TITLE_RE = re.compile(r"(?:EUR|€|USD|\$)\s?\d")  # variantes nommées par un montant = paliers de prix


def shopify_product_obs(p: dict, shop: dict, sibling_spread: float = 0.10) -> list[Obs]:
    """Une observation par variante disponible (taille, couleur…) d'un article de boutique."""
    if GIFT_RE.search(f"{p.get('title', '')} {p.get('product_type', '')}"):
        return []
    if SERVICE_RE.search(f"{p.get('title', '')} {p.get('product_type', '')}"):
        return []
    if any(PRICE_IN_TITLE_RE.search(str(v.get("title") or "")) for v in (p.get("variants") or [])):
        return []
    dom = shop["domain"]
    name = shop.get("name", dom)
    variants = p.get("variants") or []

    def num(x):
        try:
            return float(x)
        except (TypeError, ValueError):
            return None

    prices = [num(v.get("price")) for v in variants]
    opt_names = [str(o.get("name", "")).strip() for o in (p.get("options") or []) if isinstance(o, dict)]
    comparable = bool(opt_names) and all(SIZE_COLOR_RE.search(n) and not PACK_RE.search(n) for n in opt_names)
    if any(DIM_RE.search(str(v.get("title") or "")) for v in variants):
        comparable = False
    out = []
    for i, v in enumerate(variants):
        price = prices[i]
        if not price or price <= 0 or v.get("available") is False:
            continue
        # Comparaison avec les autres variantes, seulement si elles ont toutes à peu près le même prix
        # (tailles/couleurs) — pas pour des lots de quantités ou des configurations différentes.
        others = [x for j, x in enumerate(prices) if j != i and x and x > 0]
        sib = None
        if comparable and len(others) >= 2:
            med = statistics.median(others)
            spread = statistics.median([abs(x - med) for x in others]) / med if med else 1
            if spread <= sibling_spread:
                sib = med
        cmp = num(v.get("compare_at_price"))
        vt = v.get("title") or ""
        title = p.get("title", "") + (f" — {vt}" if vt and vt != "Default Title" else "")
        out.append(Obs(
            key=f"shop:{dom}:{v.get('id')}", title=title, price=price,
            url=f"https://{dom}/products/{p.get('handle')}?variant={v.get('id')}",
            source=f"Boutique {name}", merchant=name, category=shop.get("category"),
            reference=f"SKU {v['sku']}" if v.get("sku") else None,
            claimed_ref_price=cmp if cmp and cmp > price else None, in_stock=True,
            sibling_ref=sib, text=f"{title} {p.get('product_type', '')}",
        ))
    return out


def fetch_shopify(cfg: dict, db: DB) -> list[Obs]:
    """Catalogues publics des boutiques (/products.json) : relevé direct des prix chez le marchand."""
    sc = cfg.get("shopify", {})
    if not sc.get("enabled", True):
        return []
    max_pages = int(sc.get("max_pages", 8))

    def grab(shop: dict):
        """Télécharge le catalogue d'une boutique (exécuté en parallèle, sans toucher à la base)."""
        prods: list = []
        try:
            for page in range(1, max_pages + 1):
                data = json.loads(http_get(f"https://{shop['domain']}/products.json?limit=250&page={page}", timeout=30))
                batch = data.get("products") or []
                prods += batch
                if len(batch) < 250:
                    break
                time.sleep(1)  # politesse : une page par seconde et par boutique
            return shop, prods, None
        except Exception as e:
            return shop, prods, f"{type(e).__name__}: {e}"

    out: list[Obs] = []
    with ThreadPoolExecutor(max_workers=int(sc.get("workers", 8))) as pool:
        for shop, prods, err in pool.map(grab, sc.get("shops", [])):
            for p in prods:
                out += shopify_product_obs(p, shop, sc.get("sibling_spread", 0.10))
            db.log(f"boutique {shop['domain']}", "erreur" if err else "ok", len(prods), err or "")
    return out


def fetch_woocommerce(cfg: dict, db: DB) -> list[Obs]:
    """Boutiques WooCommerce : API publique « Store API » (/wp-json/wc/store/v1/products)."""
    wc = cfg.get("woocommerce", {})
    out: list[Obs] = []
    for shop in wc.get("shops", []):
        dom, n = shop["domain"], 0
        name = shop.get("name", dom)
        try:
            for page in range(1, int(wc.get("max_pages", 5)) + 1):
                items = json.loads(http_get(f"https://{dom}/wp-json/wc/store/v1/products?per_page=100&page={page}", timeout=30))
                if not isinstance(items, list):
                    break
                for it in items:
                    pr = it.get("prices") or {}
                    if pr.get("currency_code", "EUR") != "EUR" or it.get("is_in_stock") is False:
                        continue
                    unit = 10 ** int(pr.get("currency_minor_unit", 2))
                    try:
                        price = int(pr.get("price")) / unit
                        regular = int(pr.get("regular_price") or 0) / unit
                    except (TypeError, ValueError):
                        continue
                    title = html.unescape(it.get("name") or "")
                    if price <= 0 or GIFT_RE.search(title) or SERVICE_RE.search(title):
                        continue
                    out.append(Obs(
                        key=f"woo:{dom}:{it.get('id')}", title=title, price=price,
                        url=it.get("permalink") or f"https://{dom}/", source=f"Boutique {name}", merchant=name,
                        category=shop.get("category"), reference=f"SKU {it['sku']}" if it.get("sku") else None,
                        claimed_ref_price=regular if regular > price else None, in_stock=True, text=title,
                    ))
                n += len(items)
                if len(items) < 100:
                    break
                time.sleep(1)
            db.log(f"boutique {dom}", "ok", n)
        except Exception as e:
            db.log(f"boutique {dom}", "erreur", n, f"{type(e).__name__}: {e}")
    return out


TG_POST_RE = re.compile(r'data-post="([^"]+)"(.*?)(?=data-post="|\Z)', re.S)
TG_TEXT_RE = re.compile(r'<div class="tgme_widget_message_text[^"]*"[^>]*>(.*?)</div>', re.S)
TG_TIME_RE = re.compile(r'<time[^>]+datetime="([^"]+)"')


def parse_telegram(page_html: str, ch: dict) -> list[Obs]:
    """Messages de l'aperçu public d'une chaîne (https://t.me/s/<nom>)."""
    out = []
    for post, body in TG_POST_RE.findall(page_html):
        m = TG_TEXT_RE.search(body)
        if not m:
            continue
        text = strip_html(m.group(1).replace("<br/>", " \n ").replace("<br>", " \n "))
        prices = parse_prices(text)
        if not prices:
            continue
        t = TG_TIME_RE.search(body)
        try:
            published = datetime.fromisoformat(t.group(1)) if t else None
        except ValueError:
            published = None
        if ch.get("error_feed"):
            text += " [erreur de prix]"
        title = text.split("\n")[0].strip()[:200] or text[:200]
        out.append(Obs(
            key="tg:" + post, title=title, price=prices[0], url=f"https://t.me/{post}",
            source=f"Telegram {ch.get('name', ch['channel'])}", category=ch.get("category"),
            claimed_ref_price=parse_ref_price(text), published=published, text=text,
        ))
    return out


def fetch_telegram(cfg: dict, db: DB) -> list[Obs]:
    out = []
    for ch in cfg.get("telegram", []):
        try:
            obs = parse_telegram(http_get(f"https://t.me/s/{ch['channel']}"), ch)
            out += obs
            db.log(f"telegram {ch['channel']}", "ok", len(obs))
        except Exception as e:
            db.log(f"telegram {ch['channel']}", "erreur", 0, f"{type(e).__name__}: {e}")
    return out


def fetch_pages(cfg: dict, db: DB) -> list[Obs]:
    out = []
    for page in cfg.get("pages", []):
        try:
            prods = extract_jsonld_offers(http_get(page["url"]))
            o = next((x for x in (product_to_obs(p, page) for p in prods) if x), None)
            if o:
                out.append(o)
                db.log(page["url"], "ok", 1)
            else:
                db.log(page["url"], "sans_donnees", 0, "Aucun prix schema.org trouvé (page JS ou blocage)")
        except urllib.error.HTTPError as e:
            db.log(page["url"], "erreur", 0, f"HTTP {e.code} (souvent anti-bot : ne pas contourner)")
        except Exception as e:
            db.log(page["url"], "erreur", 0, f"{type(e).__name__}: {e}")
        time.sleep(1.5)  # politesse
    return out


def _keepa_price(arr, idx_order=(18, 0, 1)) -> float | None:
    """Keepa stocke les prix en centimes ; -1/-2 = pas de donnée / rupture."""
    if not arr:
        return None
    for i in idx_order:
        if i < len(arr) and arr[i] is not None and arr[i] > 0:
            return arr[i] / 100
    return None


def fetch_keepa_products(cfg: dict, db: DB, key: str) -> list[Obs]:
    out = []
    by_domain: dict[int, list[dict]] = {}
    for w in cfg.get("keepa", {}).get("watch", []):
        by_domain.setdefault(int(w.get("domain", 4)), []).append(w)
    for dom, items in by_domain.items():
        for i in range(0, len(items), 100):
            chunk = items[i:i + 100]
            asins = ",".join(w["asin"] for w in chunk)
            url = f"https://api.keepa.com/product?key={key}&domain={dom}&asin={asins}&stats=90&history=0"
            try:
                data = json.loads(http_get(url, timeout=40))
                for p in data.get("products") or []:
                    st = p.get("stats") or {}
                    cur = _keepa_price(st.get("current"))
                    mins = st.get("min") or []
                    hist_min = None
                    for idx in (18, 0, 1):
                        if idx < len(mins) and mins[idx] and mins[idx][1] > 0:
                            hist_min = mins[idx][1] / 100
                            break
                    label = next((w.get("label") for w in chunk if w["asin"] == p.get("asin")), None)
                    domain_name = KEEPA_DOMAINS.get(dom, f"amazon (domaine {dom})")
                    in_stock = cur is not None
                    out.append(Obs(
                        key=f"keepa:{dom}:{p.get('asin')}", title=p.get("title") or label or p.get("asin"),
                        price=cur or 0.0, url=f"https://www.{domain_name}/dp/{p.get('asin')}",
                        source="Keepa (suivi)", merchant=domain_name, reference=f"ASIN {p.get('asin')}",
                        category=next((w.get("category") for w in chunk if w["asin"] == p.get("asin")), None),
                        in_stock=in_stock,
                        keepa={"avg30": _keepa_price(st.get("avg30")), "avg90": _keepa_price(st.get("avg90")),
                               "min": hist_min},
                        text=p.get("title") or "",
                    ))
                db.log(f"keepa/product d{dom}", "ok", len(data.get("products") or []),
                       f"tokens restants: {data.get('tokensLeft')}")
            except Exception as e:
                db.log(f"keepa/product d{dom}", "erreur", 0, f"{type(e).__name__}: {e}")
    return [o for o in out if o.price > 0]


def fetch_keepa_deals(cfg: dict, db: DB, key: str) -> list[Obs]:
    """Recherche de chutes de prix récentes via l'endpoint /deal de Keepa.
    Champs de réponse documentés par Keepa ; à valider avec votre clé (voir README)."""
    kc = cfg.get("keepa", {})
    out = []
    for dom in kc.get("deal_domains", [4]):
        for ptype in kc.get("deal_price_types", [0, 1]):
            sel = {
                "page": 0, "domainId": dom, "priceTypes": [ptype],
                "deltaPercentRange": [int(kc.get("deal_min_drop_pct", 50)), 100],
                "currentRange": [int(kc.get("deal_min_price_eur", 30)) * 100, 2147483647],
                "isRangeEnabled": True, "isFilterEnabled": True, "dateRange": 0, "sortType": 4,
                "excludeCategories": kc.get("deal_exclude_categories", []),
            }
            url = f"https://api.keepa.com/deal?key={key}&selection={urllib.parse.quote(json.dumps(sel))}"
            try:
                data = json.loads(http_get(url, timeout=40))
                deals = (data.get("deals") or {}).get("dr") or []
                for d in deals:
                    cur_arr = d.get("current") or []
                    cur = cur_arr[ptype] / 100 if ptype < len(cur_arr) and cur_arr[ptype] > 0 else None
                    avg = d.get("avg") or []  # [jour, semaine, mois, 90 jours][type]
                    def a(r):
                        try:
                            v = avg[r][ptype]
                            return v / 100 if v and v > 0 else None
                        except (IndexError, TypeError):
                            return None
                    if not cur:
                        continue
                    asin = d.get("asin")
                    dn = KEEPA_DOMAINS.get(dom, f"amazon (domaine {dom})")
                    out.append(Obs(
                        key=f"keepa:{dom}:{asin}", title=d.get("title") or asin, price=cur,
                        url=f"https://www.{dn}/dp/{asin}", source="Keepa (deals)", merchant=dn,
                        seller="Amazon" if ptype == 0 else "Vendeur tiers (neuf)",
                        reference=f"ASIN {asin}", in_stock=True,
                        keepa={"avg30": a(2), "avg90": a(3), "min": None}, text=d.get("title") or "",
                    ))
                db.log(f"keepa/deal d{dom} t{ptype}", "ok", len(deals), f"tokens restants: {data.get('tokensLeft')}")
            except Exception as e:
                db.log(f"keepa/deal d{dom} t{ptype}", "erreur", 0, f"{type(e).__name__}: {e}")
    return out


# --------------------------------------------------------------------------- analyse

def robust_stats(values: list[float]) -> tuple[float | None, float | None]:
    if len(values) < 3:
        return (statistics.median(values) if values else None), None
    med = statistics.median(values)
    mad = statistics.median([abs(v - med) for v in values])
    return med, mad


def analyse(db: DB, o: Obs, cfg: dict) -> Verdict:
    g = cfg.get("general", {})
    trusted = [m.lower() for m in g.get("trusted_merchants", [])]
    hist = db.history(o.key, 90)
    h90 = [p for _, p, _ in hist]
    h30 = [p for t, p, _ in hist if t >= now_utc() - timedelta(days=30)]
    med90, mad90 = robust_stats(h90)
    med30, _ = robust_stats(h30)
    local_min = db.all_time_min(o.key)
    hist_min = min(x for x in (local_min, o.keepa.get("min")) if x) if (local_min or o.keepa.get("min")) else None

    # Références indépendantes (le prix barré du vendeur n'en fait pas partie)
    refs: list[tuple[str, float]] = []
    if o.keepa.get("avg90"):
        refs.append(("moyenne Keepa 90 j", o.keepa["avg90"]))
    elif o.keepa.get("avg30"):
        refs.append(("moyenne Keepa 30 j", o.keepa["avg30"]))
    prev = db.last_price(o.key)
    if prev and prev[0] > 0 and now_utc() - prev[2] >= timedelta(hours=g.get("stable_hours", 48)):
        refs.append((f"prix précédent, inchangé depuis {(now_utc() - prev[2]).days} j", prev[0]))
    if o.sibling_ref:
        refs.append(("médiane des autres tailles/couleurs du même article", o.sibling_ref))
    if med90 and len(h90) >= 5:
        refs.append((f"médiane locale 90 j ({len(h90)} relevés)", med90))
    elif med30 and len(h30) >= 3:
        refs.append((f"médiane locale 30 j ({len(h30)} relevés)", med30))

    reasons: list[str] = []
    verified = bool(refs)
    if refs:
        ref_price = statistics.median([v for _, v in refs])
        ref_label = " + ".join(l for l, _ in refs)
    elif o.claimed_ref_price:
        ref_price = o.claimed_ref_price
        ref_label = "prix barré annoncé (NON vérifié)"
    else:
        ref_price, ref_label = None, "aucune référence disponible"

    price = o.final_price
    drop = (1 - price / ref_price) if ref_price and ref_price > price else (0.0 if ref_price else None)
    savings = (ref_price - price) if ref_price and ref_price > price else None

    decimal = False
    if ref_price and ref_price >= 20:
        for f in (10, 100):
            if abs(price * f - ref_price) / ref_price <= 0.12:
                decimal = True
                reasons.append(f"motif d'erreur décimale : prix x{f} ≈ référence")
    z = None
    if mad90 and mad90 > 0 and med90:
        z = (med90 - price) / (1.4826 * mad90)
        if z >= 4:
            reasons.append(f"écart robuste de {z:.1f} MAD sous la médiane 90 j")
    elif mad90 == 0 and med90 and price < med90 * 0.85 and len(h90) >= 5:
        z = 99.0
        reasons.append("prix stable depuis 90 j, rupture brutale")
    if hist_min and price < hist_min * 0.95:
        reasons.append(f"sous le minimum historique connu ({hist_min:.2f} €)")
    if hist and hist[-1][1] > 0 and price < hist[-1][1] * 0.7:
        reasons.append(f"chute de {100 * (1 - price / hist[-1][1]):.0f} % depuis le relevé précédent")
    kw = bool(ERROR_KEYWORDS.search(o.text))
    if kw:
        reasons.append("signalé comme possible erreur par la source")
    if drop:
        reasons.append(f"-{drop * 100:.0f} % vs {ref_label}")

    # Priorité
    pr = None
    d = drop or 0
    if verified:
        if (decimal and d >= 0.8) or d >= 0.7:
            pr = "P0"
        elif d >= 0.5 or ((z or 0) >= 6 and d >= 0.35):
            pr = "P1"
        elif d >= 0.35:
            pr = "P2"
        elif d >= g.get("min_drop_pct", 25) / 100 and (savings or 0) >= 50:
            pr = "P3"
    else:  # seulement le prix barré du vendeur : on plafonne
        if kw and (d >= 0.6 or decimal):
            pr = "P1"
        elif kw and d >= 0.4:
            pr = "P2"
        elif kw and ref_price is None and price >= g.get("min_price_flagged_eur", 20):
            pr = "P2"  # erreur signalée par la communauté, sans prix de référence : à vérifier
            reasons.append("aucun prix de référence : vérification manuelle nécessaire")
        elif decimal and d >= 0.85:
            pr = "P2"  # prix ≈ prix barré ÷ 10 ou ÷ 100 : motif typique d'erreur de saisie
        # Hors motif décimal, le seul prix barré du vendeur ne suffit jamais à déclencher une alerte.
    if pr and ref_price is not None and (savings or 0) < g.get("min_savings_eur", 15):
        pr = None
    max_age = g.get("max_age_hours", 72)
    if pr and o.published and now_utc() - o.published > timedelta(hours=max_age):
        pr = None
        reasons.append(f"offre publiée il y a plus de {max_age} h : probablement expirée")
    if EXCLUDE_KEYWORDS.search(o.text):
        pr = None
        reasons.append("exclu : prix mensuel / HT / reconditionné / accessoire probable")

    # Score /100 (seuls les critères évaluables sont comptés)
    score, unevaluated = 0.0, []
    if drop is not None:
        score += min(d / 0.8, 1) * 30 * (1 if verified else 0.5)
    else:
        unevaluated.append("écart au marché")
    if len(h90) >= 5 or o.keepa.get("min"):
        u = 0.0
        if z is not None:
            u = max(u, min(max(z, 0) / 8, 1))
        if hist_min and price < hist_min:
            u = max(u, 0.7)
        score += u * 20
    else:
        unevaluated.append("caractère inhabituel (historique insuffisant)")
    merch = f"{o.merchant or ''} {o.seller or ''}".lower()
    if o.key.startswith("shop:") or any(t in merch for t in trusted):
        score += 15 if not o.seller or any(t in o.seller.lower() for t in trusted) else 8
    elif o.merchant:
        score += 5
    else:
        unevaluated.append("fiabilité du marchand")
    if o.in_stock is True:
        score += 15
    elif o.in_stock is None:
        unevaluated.append("disponibilité")
    if savings:
        score += min(savings / 300, 1) * 10
    if o.published:
        age_min = (now_utc() - o.published).total_seconds() / 60
        score += 10 if age_min < 30 else 7 if age_min < 180 else 4 if age_min < 1440 else 1
    else:
        score += 10  # relevé direct, à l'instant

    if not verified:
        confidence = "faible"
    elif len(refs) >= 2 and (decimal or d >= 0.5):
        confidence = "très élevé"
    elif len(refs) >= 2 or (o.keepa.get("avg90") and len(h90) >= 1):
        confidence = "élevé"
    else:
        confidence = "moyen"

    cancel = "élevé" if (decimal or d >= 0.7) else "moyen" if d >= 0.45 else "faible"
    if o.seller and "tiers" in o.seller.lower() and d >= 0.45:
        cancel = "élevé"

    return Verdict(pr, round(score), unevaluated, confidence, ref_price, ref_label, drop, savings,
                   hist_min, reasons, cancel)


def should_alert(db: DB, o: Obs, v: Verdict, cfg: dict) -> bool:
    if not v.priority:
        return False
    last = db.last_alert(o.key)
    if not last:
        return True
    ts, last_price = datetime.fromisoformat(last[0]), last[1]
    if o.final_price <= last_price * (1 - cfg.get("general", {}).get("realert_extra_drop_pct", 5) / 100):
        return True  # baisse supplémentaire significative
    hist = db.history(o.key, 2)
    if o.in_stock and hist and hist[-1][2] == 0:
        return True  # retour en stock
    return now_utc() - ts > timedelta(days=cfg.get("general", {}).get("realert_after_days", 14))


# --------------------------------------------------------------------------- alertes

def fmt(x: float | None, suffix=" €") -> str:
    return f"{x:,.2f}{suffix}".replace(",", " ").replace(".", ",") if x is not None else "n/d"


def format_alert(o: Obs, v: Verdict) -> str:
    def e(s):
        return html.escape(str(s), quote=False)
    lines = [
        "<b>HORIZON SENTINEL — ALERTE</b>",
        f"<b>Priorité :</b> {v.priority}",
        f"<b>Produit :</b> {e(o.title[:200])}",
        f"<b>Référence exacte :</b> {e(o.reference or 'n/d')}",
        f"<b>Catégorie :</b> {e(o.category or 'n/d')}",
        f"<b>Marchand :</b> {e(o.merchant or 'n/d')}",
        f"<b>Vendeur :</b> {e(o.seller or 'n/d')}",
        f"<b>Prix actuel TTC :</b> {fmt(o.price)}",
        f"<b>Frais de livraison :</b> {fmt(o.shipping) if o.shipping is not None else 'n/d'}",
        f"<b>Prix final :</b> {fmt(o.final_price)}",
        f"<b>Prix habituel vérifié :</b> {fmt(v.reference_price)} ({e(v.reference_label)})",
        f"<b>Prix minimum historique :</b> {fmt(v.hist_min)}",
        f"<b>Économie :</b> {fmt(v.savings)} / {f'{v.drop * 100:.0f} %' if v.drop else 'n/d'}",
        "<b>Code promotionnel :</b> n/d",
        f"<b>Disponibilité :</b> {'en stock' if o.in_stock else 'rupture' if o.in_stock is False else 'n/d'}",
        f"<b>Score d'intérêt :</b> {v.score}/100"
        + (f" (non évalué : {', '.join(v.unevaluated)})" if v.unevaluated else ""),
        f"<b>Niveau de confiance :</b> {v.confidence}",
        f"<b>Explication :</b> {e('; '.join(v.reasons) or 'n/d')}",
        f"<b>Risque d'annulation :</b> {v.cancel_risk}",
        f"<b>Source :</b> {e(o.source)}",
        f"<b>Vérifié le :</b> {paris_str()} (heure de Paris)",
        f"<b>Lien :</b> {e(o.url)}",
        "<i>Erreur non certaine tant que l'intention du marchand n'est pas établie.</i>",
    ]
    return "\n".join(lines)


def send_telegram(text: str) -> bool:
    token, chat = os.environ.get("TELEGRAM_BOT_TOKEN"), os.environ.get("TELEGRAM_CHAT_ID")
    if not token or not chat:
        print("[telegram] TELEGRAM_BOT_TOKEN / TELEGRAM_CHAT_ID absents → affichage console\n" + text)
        return False
    for attempt in range(3):
        try:
            http_post_form(f"https://api.telegram.org/bot{token}/sendMessage", {
                "chat_id": chat, "text": text[:4000], "parse_mode": "HTML",
                "disable_web_page_preview": "true",
            })
            return True
        except urllib.error.HTTPError as e:
            if e.code == 429:
                time.sleep(5 * (attempt + 1))
                continue
            print(f"[telegram] HTTP {e.code}: {e.read()[:200]!r}", file=sys.stderr)
            return False
        except Exception as e:
            print(f"[telegram] {e}", file=sys.stderr)
            time.sleep(2)
    return False


# --------------------------------------------------------------------------- orchestration

def run(cfg: dict, db_path: str, dry_run: bool = False) -> int:
    db = DB(db_path)
    obs: list[Obs] = []
    obs += fetch_rss(cfg, db)
    obs += fetch_pages(cfg, db)
    obs += fetch_shopify(cfg, db)
    obs += fetch_woocommerce(cfg, db)
    obs += fetch_telegram(cfg, db)
    keepa_key = os.environ.get("KEEPA_API_KEY")
    if cfg.get("keepa", {}).get("enabled") and keepa_key:
        obs += fetch_keepa_products(cfg, db, keepa_key)
        if cfg["keepa"].get("deals_enabled", True):
            obs += fetch_keepa_deals(cfg, db, keepa_key)
    elif cfg.get("keepa", {}).get("enabled"):
        db.log("keepa", "desactive", 0, "KEEPA_API_KEY absente")

    # dédoublonnage dans le passage (même clé : on garde le prix le plus bas)
    best: dict[str, Obs] = {}
    for o in obs:
        if o.key not in best or o.final_price < best[o.key].final_price:
            best[o.key] = o

    verdicts = [(o, analyse(db, o, cfg)) for o in best.values()]  # analyse AVANT d'enregistrer le prix
    order = {"P0": 0, "P1": 1, "P2": 2, "P3": 3}
    to_send = sorted(((o, v) for o, v in verdicts if should_alert(db, o, v, cfg)),
                     key=lambda ov: (order[ov[1].priority], -ov[1].score))
    # Une seule alerte par article et par prix (plusieurs tailles au même prix = une alerte)
    seen_items: dict[tuple, int] = {}
    grouped = []
    for o, v in to_send:
        k = (o.url.split("?")[0], round(o.final_price, 2))
        if k in seen_items:
            db.save_alert(o, v)  # mémorisée sans être renvoyée
            continue
        seen_items[k] = 1
        grouped.append((o, v))
    to_send = grouped
    # Plafond par source : des soldes générales dans une boutique ne doivent pas noyer les alertes
    cap = cfg.get("general", {}).get("max_alerts_per_source", 3)
    per_src: dict[str, int] = {}
    kept, overflow = [], []
    for o, v in to_send:
        n = per_src.get(o.source, 0)
        p0_cap = cfg.get("general", {}).get("max_p0_per_source", 5)
        (kept if (v.priority == "P0" and n < p0_cap) or n < cap else overflow).append((o, v))
        per_src[o.source] = n + 1
    to_send = kept
    sent = 0
    for o, v in to_send:
        msg = format_alert(o, v)
        if dry_run:
            print(msg.replace("<b>", "").replace("</b>", "").replace("<i>", "").replace("</i>", ""), "\n")
            ok = True
        else:
            ok = send_telegram(msg)
        if ok:
            db.save_alert(o, v)
            sent += 1
    extra: dict[str, int] = {}
    for o, v in overflow:
        extra[o.source] = extra.get(o.source, 0) + 1
        db.save_alert(o, v)  # mémorisées pour ne pas être répétées au passage suivant
    for src, n in extra.items():
        msg = (f"<b>HORIZON SENTINEL — RÉSUMÉ</b>\n{n} autre(s) baisse(s) détectée(s) sur "
               f"« {html.escape(src, quote=False)} » (probablement des soldes générales). "
               f"Seules les {cap} plus fortes ont été envoyées.")
        if dry_run:
            print(re.sub(r"</?b>", "", msg), "\n")
        else:
            send_telegram(msg)
    for o in best.values():
        db.record(o)
    db.log("passage", "ok", len(best), f"{sent} alerte(s) sur {len(to_send)} candidate(s)")
    db.prune()
    db.commit()
    errs = db.c.execute(
        "SELECT source, detail FROM runlog WHERE status!='ok' AND ts>=?",
        ((now_utc() - timedelta(minutes=10)).isoformat(),)).fetchall()
    print(f"[{paris_str()}] {len(best)} offres relevées, {sent} alerte(s) envoyée(s), {len(errs)} source(s) en échec")
    for s, d in errs:
        print(f"  ! {s}: {d}")
    return 0


# --------------------------------------------------------------------------- auto-test hors ligne

def selftest() -> int:
    import tempfile
    cfg = {"general": {"min_savings_eur": 15, "min_drop_pct": 25,
                       "trusted_merchants": ["amazon", "fnac", "darty", "ldlc", "boulanger"]}}
    path = os.path.join(tempfile.mkdtemp(), "t.db")
    db = DB(path)
    ok = True

    def check(name, cond):
        nonlocal ok
        print(("  ✔ " if cond else "  ✘ ") + name)
        ok &= bool(cond)

    print("Analyse des prix :")
    assert parse_prices("Écran 1 499,00 € au lieu de 2.199 €") == [1499.0, 2199.0]
    check("lecture des formats de prix FR", parse_prices("149.99€ et 1.299,90 € et 89 euros") == [149.99, 1299.9, 89.0])
    check("prix barré annoncé", parse_ref_price("TV à 299€ au lieu de 999,99€") == 999.99)

    # Historique simulé : produit stable ~999 € sur 60 jours
    key = "keepa:4:B0TEST"
    for i in range(40):
        ts = (now_utc() - timedelta(days=60 - i * 1.5)).isoformat()
        db.c.execute("INSERT INTO prices VALUES (?,?,?,?,?,?,?,?)",
                     (key, ts, 999 + (i % 5) * 4 - 8, 1, "test", "TV OLED 55", "u", "amazon.fr"))
    base = dict(key=key, title="TV OLED 55 pouces", url="https://www.amazon.fr/dp/B0TEST",
                source="test", merchant="amazon.fr", seller="Amazon", in_stock=True,
                keepa={"avg90": 1005.0, "avg30": 999.0, "min": 949.0})

    v = analyse(db, Obs(price=99.90, **base), cfg)
    check(f"erreur décimale 999 → 99,90 = P0 (obtenu {v.priority}, score {v.score}, confiance {v.confidence})",
          v.priority == "P0" and v.confidence == "très élevé")
    v = analyse(db, Obs(price=449.0, **base), cfg)
    check(f"chute -55 % = P1 (obtenu {v.priority})", v.priority == "P1")
    v = analyse(db, Obs(price=939.0, **base), cfg)
    check(f"baisse ordinaire -7 % ignorée (obtenu {v.priority})", v.priority is None)

    print("Faux positifs :")
    o = Obs(key="rss:x", title="iPhone 17 Pro à 969€ au lieu de 1329€ chez Pixmania", price=969,
            url="u", source="test", merchant="Pixmania", claimed_ref_price=1329, text="iPhone 17 Pro 969€ au lieu de 1329€")
    v = analyse(db, o, cfg)
    check(f"prix barré vendeur seul (-27 %) → pas d'alerte (obtenu {v.priority}, confiance {v.confidence})",
          v.priority is None and v.confidence == "faible")
    o = Obs(key="rss:y", title="Forfait mobile 5G à 9,99€/mois au lieu de 29,99€", price=9.99, url="u",
            source="test", claimed_ref_price=29.99, text="Forfait mobile 5G 9,99€/mois au lieu de 29,99€ erreur de prix")
    check("prix mensuel / abonnement exclu", analyse(db, o, cfg).priority is None)
    o = Obs(key="rss:z", title="Vestes Lacoste à 60,90€ au lieu de 170€", price=60.9, url="u", source="test",
            merchant="BazarChic", claimed_ref_price=170, text="Vestes Lacoste à 60,90€ au lieu de 170€")
    check("promo -64 % sur prix barré vendeur seul → pas d'alerte", analyse(db, o, cfg).priority is None)
    o = Obs(key="rss:w", title="Chaussures de ski Salomon à 39€", price=39, url="u", source="test",
            text="Chaussures de ski Salomon à 39€ [erreur de prix]")
    v = analyse(db, o, cfg)
    check(f"erreur signalée sans référence → P2 confiance faible (obtenu {v.priority}/{v.confidence})",
          v.priority == "P2" and v.confidence == "faible")
    o.published = now_utc() - timedelta(days=10)
    check("erreur signalée il y a 10 jours → ignorée (probablement expirée)", analyse(db, o, cfg).priority is None)

    print("Sources :")
    recent = format_datetime(now_utc() - timedelta(hours=1))  # date relative : le test ne vieillit pas
    rss = f"""<?xml version="1.0"?><rss xmlns:pepper="http://www.pepper.com/rss"><channel>
      <item><title>Erreur de prix : Perceuse Makita DHP485 à 19,90€ au lieu de 199€ chez Brico</title>
      <link>https://example.com/deal/1</link><pubDate>{recent}</pubDate>
      <description>Probable bug</description><pepper:merchant name="Brico Dépôt" price="19.90"/></item>
      <item><title>Câble USB-C 2m</title><link>https://example.com/2</link></item>
    </channel></rss>"""
    items = parse_rss(rss, {"name": "Flux test", "category": "Outillage"})
    check(f"RSS : 1 offre exploitable lue (obtenu {len(items)})", len(items) == 1)
    flagged = parse_rss(rss.replace("Erreur de prix : ", ""), {"name": "f", "error_feed": True})
    check("flux d'erreurs : chaque offre est marquée comme signalée", bool(ERROR_KEYWORDS.search(flagged[0].text)))
    check("prix barré allemand (statt)", parse_ref_price("Monitor für 99€ statt 299€") == 299)
    big = parse_rss(rss.replace('price="19.90"', 'price="1 704,30€"'), {"name": "f"})
    check(f"prix RSS avec milliers « 1 704,30€ » (obtenu {big[0].price})", big[0].price == 1704.30)
    it = items[0]
    check(f"RSS : prix 19,90 €, marchand {it.merchant}, prix barré {it.claimed_ref_price}",
          it.price == 19.9 and it.merchant == "Brico Dépôt" and it.claimed_ref_price == 199)
    v = analyse(db, it, cfg)
    check(f"RSS : erreur décimale signalée sans historique = P1 confiance faible (obtenu {v.priority}/{v.confidence})",
          v.priority == "P1" and v.confidence == "faible")

    page = '''<html><script type="application/ld+json">{"@context":"https://schema.org","@type":"Product",
      "name":"Casque Shoei NXR2 M","gtin13":"4512048590000","offers":{"@type":"Offer","price":"54.90",
      "priceCurrency":"EUR","availability":"https://schema.org/InStock","seller":{"name":"iCasque"}}}</script></html>'''
    po = product_to_obs(extract_jsonld_offers(page)[0], {"url": "https://example.com/p", "category": "Moto"})
    check(f"page JSON-LD : {po.title} {po.price} €, EAN {po.reference}, en stock={po.in_stock}",
          po.price == 54.9 and po.in_stock and po.reference == "4512048590000")

    print("Boutiques en ligne :")
    prod = {"title": "Veste", "handle": "veste", "product_type": "Veste", "options": [{"name": "Taille"}], "variants": [
        {"id": 1, "title": "S", "price": "450.00", "available": True, "sku": "A1"},
        {"id": 2, "title": "M", "price": "450.00", "available": True},
        {"id": 3, "title": "L", "price": "45.00", "available": True},
        {"id": 4, "title": "XL", "price": "440.00", "available": False}]}
    vs = shopify_product_obs(prod, {"domain": "shop.test", "name": "Shop test", "category": "Mode"})
    check(f"boutique : seules les variantes disponibles sont relevées (obtenu {len(vs)})", len(vs) == 3)
    v = analyse(db, vs[2], cfg)
    check(f"taille L à 45 € quand les autres tailles sont à 450 € → P0 (obtenu {v.priority})", v.priority == "P0")
    check("tailles au prix normal → pas d'alerte", analyse(db, vs[0], cfg).priority is None)
    packs = {"title": "Câbles", "handle": "c", "options": [{"name": "Taille"}], "variants": [
        {"id": 5, "title": "x1", "price": "10.00", "available": True},
        {"id": 6, "title": "x3", "price": "25.00", "available": True},
        {"id": 7, "title": "x10", "price": "70.00", "available": True}]}
    check("lots de quantités différentes → pas de comparaison entre variantes",
          all(x.sibling_ref is None for x in shopify_product_obs(packs, {"domain": "s"})))
    models = {"title": "Robot", "handle": "r", "options": [{"name": "Modèle"}], "variants": [
        {"id": 9, "title": "S7", "price": "299.00"}, {"id": 10, "title": "S8", "price": "599.00"},
        {"id": 11, "title": "S8+", "price": "599.00"}]}
    check("modèles différents d'un même article → pas de comparaison entre variantes",
          all(x.sibling_ref is None for x in shopify_product_obs(models, {"domain": "s"})))
    beds = {"title": "Sommier", "handle": "b", "options": [{"name": "Couleur"}, {"name": "Taille"}], "variants": [
        {"id": 12, "title": "Gris / 90 x 200 cm", "price": "450.00"}, {"id": 13, "title": "Gris / 160 x 200 cm", "price": "750.00"},
        {"id": 14, "title": "Gris / 180 x 200 cm", "price": "750.00"}, {"id": 15, "title": "Gris / 140 x 190 cm", "price": "750.00"}]}
    check("dimensions de literie (90 x 200 vs 160 x 200) → pas de comparaison",
          all(x.sibling_ref is None for x in shopify_product_obs(beds, {"domain": "s"})))
    insur = {"title": "Worry-Free Purchase", "handle": "w", "options": [{"name": "Title"}], "variants": [
        {"id": 16, "title": "EUR7.99 / This purchase is backed", "price": "7.99"}]}
    check("assurances / options de service ignorées", shopify_product_obs(insur, {"domain": "s"}) == [])
    tiers = {"title": "Extension", "handle": "t", "variants": [{"id": 17, "title": "EUR 49 tier", "price": "49.00"}]}
    check("variantes nommées par un montant ignorées", shopify_product_obs(tiers, {"domain": "s"}) == [])
    polo = {"title": "Polo Route du Rhum", "handle": "p", "product_type": "Polo", "variants": [{"id": 18, "title": "M", "price": "89.00"}]}
    pant = {"title": "Men's Service Stripe Pants", "handle": "q", "product_type": "Pants", "variants": [{"id": 19, "title": "M", "price": "120.00"}]}
    check("vrais vêtements conservés (« Route du Rhum », « Service Stripe »)",
          len(shopify_product_obs(polo, {"domain": "s"})) == 1 and len(shopify_product_obs(pant, {"domain": "s"})) == 1)
    gift = {"title": "Carte cadeau", "handle": "g", "variants": [{"id": 8, "title": "25", "price": "25.00"}]}
    check("cartes cadeaux ignorées", shopify_product_obs(gift, {"domain": "s"}) == [])
    rob = dict(key="shop:s:99", title="Robot aspirateur", url="u", source="Boutique s", merchant="s", in_stock=True)
    db.record(Obs(price=499.0, **rob))
    db.c.execute("UPDATE last SET since=? WHERE key=?", ((now_utc() - timedelta(days=10)).isoformat(), rob["key"]))
    v = analyse(db, Obs(price=49.90, **rob), cfg)
    check(f"prix inchangé 10 j à 499 € puis 49,90 € → P0 (obtenu {v.priority})", v.priority == "P0")
    n0 = db.c.execute("SELECT COUNT(*) FROM prices WHERE key=?", (rob["key"],)).fetchone()[0]
    db.record(Obs(price=499.0, **rob))
    n1 = db.c.execute("SELECT COUNT(*) FROM prices WHERE key=?", (rob["key"],)).fetchone()[0]
    check("prix inchangé → pas de nouvelle ligne d'historique", n1 == n0)
    o = Obs(key="rss:d", title="Casque à 24,90€ au lieu de 249€", price=24.9, url="u", source="test",
            claimed_ref_price=249, text="Casque à 24,90€ au lieu de 249€")
    check("prix = prix barré ÷ 10 (motif décimal) → P2 même sans référence vérifiée",
          analyse(db, o, cfg).priority == "P2")

    print("WooCommerce et Telegram :")
    woo = [{"id": 5, "name": "Perceuse &amp; visseuse", "permalink": "https://w.test/p", "sku": "PV1", "is_in_stock": True,
            "prices": {"price": "2490", "regular_price": "24900", "currency_code": "EUR", "currency_minor_unit": 2}}]
    old_get = http_get
    globals()["http_get"] = lambda url, timeout=25, headers=None: json.dumps(woo if "page=1" in url else [])
    try:
        wo = fetch_woocommerce({"woocommerce": {"shops": [{"domain": "w.test", "name": "W"}]}}, db)
    finally:
        globals()["http_get"] = old_get
    check(f"WooCommerce : prix 24,90 €, barré 249 €, nom décodé (obtenu {wo[0].price if wo else None})",
          len(wo) == 1 and wo[0].price == 24.9 and wo[0].claimed_ref_price == 249 and wo[0].title == "Perceuse & visseuse")
    check("WooCommerce : motif décimal sur prix barré → P2", analyse(db, wo[0], cfg).priority == "P2")
    tg_html = (f'<div class="tgme_widget_message" data-post="chaine/42"><div class="tgme_widget_message_text js-message_text">'
               f'🔥 Écran OLED 27" à 89,99€ au lieu de 899,99€<br/>Lien</div>'
               f'<time datetime="{(now_utc() - timedelta(minutes=5)).isoformat()}"></time></div>')
    tg = parse_telegram(tg_html, {"channel": "chaine", "name": "Test"})
    check(f"Telegram : message lu (prix {tg[0].price if tg else None}, lien {tg[0].url if tg else None})",
          len(tg) == 1 and tg[0].price == 89.99 and tg[0].claimed_ref_price == 899.99 and tg[0].url == "https://t.me/chaine/42")

    print("Déduplication :")
    o = Obs(price=99.90, **base)
    v = analyse(db, o, cfg)
    check("1re détection → alerte", should_alert(db, o, v, cfg))
    db.save_alert(o, v)
    check("même offre au même prix → pas de doublon", not should_alert(db, o, v, cfg))
    o2 = Obs(price=79.90, **base)
    check("baisse supplémentaire de 20 % → nouvelle alerte", should_alert(db, o2, analyse(db, o2, cfg), cfg))

    print("\nExemple d'alerte Telegram :\n")
    print(re.sub(r"</?[bi]>", "", format_alert(o, v)))
    print("\nRÉSULTAT :", "tous les tests passent" if ok else "ÉCHEC")
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser(description="HORIZON SENTINEL")
    ap.add_argument("--config", default=os.path.join(HERE, "config.toml"))
    ap.add_argument("--db", default=os.environ.get("SENTINEL_DB", os.path.join(HERE, "data", "sentinel.db")))
    ap.add_argument("--dry-run", action="store_true", help="affiche les alertes au lieu de les envoyer")
    ap.add_argument("--selftest", action="store_true", help="teste la logique hors ligne")
    a = ap.parse_args()
    if a.selftest:
        sys.exit(selftest())
    with open(a.config, "rb") as f:
        cfg = tomllib.load(f)
    sys.exit(run(cfg, a.db, a.dry_run))


if __name__ == "__main__":
    main()
