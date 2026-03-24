#!/usr/bin/env python3
"""
Lead Scraper – OSM + Impressum (konfigurierbar, 100% kostenlos)
===================================================
Datenquellen:
  1. Overpass API (OpenStreetMap)  → Firmen, Telefon, Website, Kategorie
  2. Playwright (Chromium)         → Impressum-Scraping (Name, E-Mail)

Kein API-Key. Kein Account. Keine Kosten.
Output: CSV mit Leads (Close-CRM-kompatibel; Dateiname basiert auf Ort/Radius)
"""

import re
import unicodedata
import time
import csv
import argparse
import logging
import random
import asyncio
from dataclasses import dataclass, field
from typing import Optional
from urllib.parse import urljoin, urlparse

import httpx
from bs4 import BeautifulSoup
from playwright.async_api import async_playwright, TimeoutError as PWTimeout

# ── Logging ───────────────────────────────────────────────────────────────────
logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s  %(levelname)-8s %(message)s",
    datefmt="%H:%M:%S",
)
log = logging.getLogger(__name__)

# ── Konfiguration ─────────────────────────────────────────────────────────────
CITY            = "Wels"
COUNTRY         = "Austria"
RADIUS_KM       = 100
USE_RADIUS      = True  # True = Umkreis um Stadtzentrum; False = Stadt-Grenze
OUTPUT_FILE     = "leads_wels.csv"
OVERPASS_URL    = "https://overpass-api.de/api/interpreter"

# ── Nur Branchen, die realistisch eine Premium-Website kaufen ─────────────────
# Entfernt: Restaurants, Cafés, Bars, Supermärkte, Fastfood
# (Restaurants → Bestellnummer, Ketten → Corporate-Website)
OSM_CATEGORIES = {
    # shop=*  (lokale Fachgeschäfte – kein Food/Lebensmittel)
    "shop": [
        "clothes", "shoes", "florist", "hairdresser", "beauty",
        "optician", "jewelry", "hardware", "electronics", "furniture",
        "sports", "car", "car_repair", "bicycle", "pet", "cosmetics",
        "tattoo", "massage",
    ],
    # amenity=*  (nur beratungsintensive Dienstleister)
    "amenity": [
        "dentist", "doctors", "veterinary", "driving_school",
        "gym", "spa", "lawyers", "accountant",
    ],
    # office=*  (klassische B2B-Käufer)
    "office": [
        "company", "insurance", "real_estate", "lawyer",
        "accountant", "tax_advisor", "architect", "it",
        "travel_agent", "financial", "consulting", "engineer",
    ],
    # craft=*  (Handwerker – oft schlechte/keine Website)
    "craft": [
        "plumber", "electrician", "painter", "carpenter",
        "tailor", "photographer", "hvac", "roofer", "tiler",
        "gardener", "floorer", "window_construction",
    ],
}

# ── Ketten & Franchises herausfiltern ─────────────────────────────────────────
# Diese Firmen haben Corporate-Websites → kein Bedarf, kein Budget-Entscheider vor Ort
CHAIN_BLACKLIST = {
    # Lebensmittel / Retail-Ketten
    "spar", "interspar", "eurospar", "billa", "hofer", "lidl", "aldi",
    "penny", "merkur", "mpreis", "nah&frisch", "adeg",
    # Drogerie / Apotheken-Ketten
    "dm", "bipa", "müller", "rossmann",
    # Fashion-Ketten
    "h&m", "zara", "c&a", "primark", "reserved", "takko", "kik",
    "deichmann", "humanic", "shoe4you",
    # Elektronik
    "mediamarkt", "saturn", "hartlauer", "libro",
    # Fastfood / Café-Ketten (zur Sicherheit)
    "mcdonald", "mcdonalds", "burger king", "subway", "kfc",
    "starbucks", "costa coffee", "tchibo",
    # Banken (eigene IT-Abteilungen)
    "erste bank", "sparkasse", "raiffeisen", "volksbank", "bawag",
    "unicredit", "bank austria",
    # Sonstiges
    "ömv", "shell", "bp", "avanti", "ikea", "bauhaus", "obi",
    "hornbach", "baumax",

    # Möbel / große Möbelhäuser (häufige "Corporate"-Abwicklung)
    "xxlutz", "xxl lutz", "xxl-lutz", "möbel lutz", "moebel lutz",
    "porta", "kika", "moemax", "mömax", "sconto",
    "roller", "segmüller", "segmueller",
}

# User-Agents rotieren
USER_AGENTS = [
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36",
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 13_4) AppleWebKit/605.1.15 "
    "(KHTML, like Gecko) Version/17.3 Safari/605.1.15",
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36",
]

EMAIL_RE       = re.compile(r"[a-zA-Z0-9._%+\-]+@[a-zA-Z0-9.\-]+\.[a-zA-Z]{2,}", re.I)
PHONE_CLEAN_RE = re.compile(r"[^\d+]")
IMPRESSUM_KW   = ["impressum", "imprint", "kontakt", "contact", "about", "über-uns", "legal"]

def normalize_for_match(s: str) -> str:
    """
    Vereinheitlicht Text für Blacklist-Matches:
    - entfernt Akzente (Müller -> Muller)
    - macht alles lowercase
    - ersetzt Sonderzeichen durch Leerzeichen
    """
    s = (s or "").strip()
    s = unicodedata.normalize("NFKD", s)
    s = "".join(ch for ch in s if not unicodedata.combining(ch))
    s = s.lower()
    s = re.sub(r"[^a-z0-9]+", " ", s)
    return s.strip()

# Precompute normalized blacklist tokens once
CHAIN_BLACKLIST_NORM = {normalize_for_match(t) for t in CHAIN_BLACKLIST if t and len(t) >= 2}


# ── Datenmodell ───────────────────────────────────────────────────────────────
@dataclass
class Lead:
    company:      str = ""
    contact_name: str = ""
    phone:        str = ""
    website:      str = ""
    email:        str = ""
    category:     str = ""
    osm_id:       str = field(default="", repr=False)


# ── 1. Overpass API (OpenStreetMap) ───────────────────────────────────────────
def build_overpass_query(
    city: str,
    country: str,
    *,
    lat: float | None = None,
    lon: float | None = None,
    radius_km: float | None = None,
) -> str:
    """
    Baut eine Overpass-QL-Abfrage, die alle relevanten Firmen
    in der gewünschten Stadt holt (Grenze oder Umkreis).
    """
    radius_mode = (
        lat is not None
        and lon is not None
        and radius_km is not None
        and radius_km > 0
    )

    # Grenzpolygon-Modus: Bereich via Nominatim-Name (kein Bounding-Box-Berechnung nötig)
    if not radius_mode:
        area_filter = f'area[name="{city}"][boundary=administrative]->.searchArea;'
        radius_expr = ""
    else:
        area_filter = ""
        radius_m = int(radius_km * 1000)
        radius_expr = f"around:{radius_m},{lat},{lon}"

    union_parts = []
    for osm_key, values in OSM_CATEGORIES.items():
        for val in values:
            # node, way und relation abfragen
            for element in ("node", "way", "relation"):
                if radius_mode:
                    union_parts.append(
                        f'  {element}["{osm_key}"="{val}"]({radius_expr});'
                    )
                else:
                    union_parts.append(
                        f'  {element}["{osm_key}"="{val}"](area.searchArea);'
                    )

    query = (
        "[out:json][timeout:90];\n"
        f"{area_filter}\n"
        "(\n"
        + "\n".join(union_parts)
        + "\n);\n"
        # Wir brauchen keine Koordinaten; rauschen reduzieren = schneller & weniger Timeout-Risiko.
        "out tags;"
    )
    return query


def build_overpass_query_for_pairs(
    city: str,
    country: str,
    pairs: list[tuple[str, str]],
    *,
    lat: float | None = None,
    lon: float | None = None,
    radius_km: float | None = None,
) -> str:
    """Baut eine Overpass-Query für eine Teilmenge von (key, value)-Filtern."""
    radius_mode = (
        lat is not None
        and lon is not None
        and radius_km is not None
        and radius_km > 0
    )

    if not radius_mode:
        area_filter = f'area[name="{city}"][boundary=administrative]->.searchArea;'
        selector = "(area.searchArea)"
    else:
        area_filter = ""
        radius_m = int(radius_km * 1000)
        selector = f"(around:{radius_m},{lat},{lon})"

    union_parts = []
    for osm_key, val in pairs:
        for element in ("node", "way", "relation"):
            union_parts.append(f'  {element}["{osm_key}"="{val}"]{selector};')

    return (
        "[out:json][timeout:90];\n"
        f"{area_filter}\n"
        "(\n"
        + "\n".join(union_parts)
        + "\n);\n"
        "out tags;"
    )


def geocode_city_center(city: str, country: str) -> tuple[float | None, float | None]:
    """Liefert (lat, lon) für den Stadtkern via Nominatim."""
    q = f"{city}, {country}"
    try:
        r = httpx.get(
            "https://nominatim.openstreetmap.org/search",
            params={"q": q, "format": "json", "limit": 1},
            headers={"User-Agent": "LeadScraper/1.0 (private research)"},
            timeout=20,
        )
        r.raise_for_status()
        results = r.json()
        if not results:
            return None, None
        return float(results[0]["lat"]), float(results[0]["lon"])
    except Exception as exc:
        log.warning(f"Geocoding fehlgeschlagen ({q}): {exc}")
        return None, None


def _fetch_overpass_with_retries(query: str, *, max_attempts: int = 3) -> list[dict]:
    endpoints = [
        (OVERPASS_URL, True),
        ("https://overpass.kumi.systems/api/interpreter", False),
    ]
    last_exc: Exception | None = None

    for attempt in range(1, max_attempts + 1):
        backoff_s = (2 ** (attempt - 1)) + random.uniform(0.0, 1.0)
        for endpoint, is_primary in endpoints:
            try:
                r = httpx.post(
                    endpoint,
                    data={"data": query},
                    timeout=120,
                    headers={"User-Agent": "LeadScraper/1.0 (private research)"},
                )
                r.raise_for_status()
                data = r.json()
                elements = data.get("elements", [])
                if elements:
                    return elements
                tag = "primär" if is_primary else "backup"
                log.warning(f"Overpass {tag} lieferte 0 Elemente (Versuch {attempt}/{max_attempts}), probiere weiter ...")
                time.sleep(backoff_s)
            except (httpx.TimeoutException, httpx.RequestError, httpx.HTTPStatusError, ValueError) as exc:
                last_exc = exc
                tag = "primär" if is_primary else "backup"
                log.warning(f"Overpass {tag} fehlgeschlagen (Versuch {attempt}/{max_attempts}): {exc}")
                time.sleep(backoff_s)

    if last_exc:
        log.error(f"Overpass insgesamt fehlgeschlagen: {last_exc}")
    return []


def fetch_osm_data(city: str, country: str) -> list[dict]:
    """Sendet die Overpass-Abfrage und gibt die Roh-Elemente zurück."""
    lat, lon = None, None
    radius_km = None

    if USE_RADIUS:
        lat, lon = geocode_city_center(city, country)
        if lat is not None and lon is not None:
            radius_km = RADIUS_KM

    query = build_overpass_query(
        city,
        country,
        lat=lat,
        lon=lon,
        radius_km=radius_km,
    )
    log.info("📡 Sende Overpass-Anfrage (kann 10–30 Sek. dauern) ...")
    elements = _fetch_overpass_with_retries(query, max_attempts=3)
    if elements:
        log.info(f"   → {len(elements)} OSM-Elemente erhalten")
        return elements

    # Fallback: Query in kleine Chunks aufteilen (stabiler bei überlasteten Overpass-Instanzen).
    log.warning("Große Sammelabfrage fehlgeschlagen -> starte Chunk-Fallback pro Kategorie ...")
    all_pairs: list[tuple[str, str]] = [
        (k, v) for k, values in OSM_CATEGORIES.items() for v in values
    ]

    chunk_size = 4
    merged: list[dict] = []
    seen_keys: set[tuple[str, int]] = set()
    for idx in range(0, len(all_pairs), chunk_size):
        chunk = all_pairs[idx:idx + chunk_size]
        chunk_query = build_overpass_query_for_pairs(
            city,
            country,
            chunk,
            lat=lat,
            lon=lon,
            radius_km=radius_km,
        )
        chunk_elements = _fetch_overpass_with_retries(chunk_query, max_attempts=2)
        if not chunk_elements:
            continue

        for el in chunk_elements:
            t = el.get("type")
            i = int(el.get("id", -1))
            if i < 0:
                continue
            key = (str(t), i)
            if key in seen_keys:
                continue
            seen_keys.add(key)
            merged.append(el)

        log.info(f"   ↳ Chunk {idx // chunk_size + 1}: +{len(chunk_elements)} Roh-Elemente")
        time.sleep(0.8)

    if merged:
        log.info(f"   → {len(merged)} OSM-Elemente aus Chunk-Fallback erhalten")
        return merged

    # Letzter Rettungsanker: wenn Radius-Modus scheitert, auf Stadtgrenze zurückfallen.
    if radius_km is not None:
        log.warning("Radius-Abfrage fehlgeschlagen -> Fallback auf Stadtgrenze (mode=city) ...")
        city_query = build_overpass_query(city, country, lat=None, lon=None, radius_km=None)
        city_elements = _fetch_overpass_with_retries(city_query, max_attempts=2)
        if city_elements:
            log.info(f"   → {len(city_elements)} OSM-Elemente im Stadt-Fallback erhalten")
            return city_elements

    log.error("Overpass insgesamt fehlgeschlagen, gebe leere Liste zurück.")
    return []


def clean_phone(raw: str) -> str:
    """Normalisiert auf +43XXXXXXXXX."""
    digits = PHONE_CLEAN_RE.sub("", raw)
    if digits.startswith("0") and not digits.startswith("00"):
        digits = "+43" + digits[1:]
    elif digits.startswith("0043"):
        digits = "+43" + digits[4:]
    return digits


def osm_elements_to_leads(elements: list[dict]) -> list[Lead]:
    """Konvertiert OSM-Elemente in Lead-Objekte."""
    leads = []
    for el in elements:
        tags = el.get("tags", {})

        name = tags.get("name", "").strip()
        if not name:
            continue  # Unnamed POIs überspringen

        # Ketten/Franchises herausfiltern (robust gegen Schreibvarianten)
        name_norm = normalize_for_match(name)
        if any(chain in name_norm for chain in CHAIN_BLACKLIST_NORM):
            continue

        # Telefon aus verschiedenen möglichen Tags
        raw_phone = (
            tags.get("phone") or
            tags.get("contact:phone") or
            tags.get("telephone") or ""
        ).strip()
        phone = clean_phone(raw_phone) if raw_phone else ""

        # Website
        website = (
            tags.get("website") or
            tags.get("contact:website") or
            tags.get("url") or ""
        ).strip()
        if website and not website.startswith("http"):
            website = "https://" + website

        # E-Mail direkt aus OSM (oft vorhanden)
        email = (
            tags.get("email") or
            tags.get("contact:email") or ""
        ).strip()

        # Kategorie ermitteln
        category = ""
        for key in ("shop", "amenity", "office", "craft"):
            if key in tags:
                category = f"{key}={tags[key]}".replace("_", " ").title()
                break

        lead = Lead(
            company  = name,
            phone    = phone,
            website  = website,
            email    = email,
            category = category,
            osm_id   = str(el.get("id", "")),
        )
        leads.append(lead)

    return leads


# ── 2. Impressum-Scraper (Playwright, async) ──────────────────────────────────
def find_impressum_url(html: str, base_url: str) -> Optional[str]:
    soup = BeautifulSoup(html, "lxml")
    for a in soup.find_all("a", href=True):
        href = a["href"].lower()
        text = a.get_text(strip=True).lower()
        for kw in IMPRESSUM_KW:
            if kw in href or kw in text:
                full = urljoin(base_url, a["href"])
                if urlparse(full).netloc == urlparse(base_url).netloc:
                    return full
    return None


def extract_contact_info(html: str) -> tuple[str, str]:
    soup  = BeautifulSoup(html, "lxml")
    text  = soup.get_text(separator="\n")
    lines = [l.strip() for l in text.splitlines() if l.strip()]

    # E-Mail
    email  = ""
    emails = EMAIL_RE.findall(text)
    if emails:
        real  = [e for e in emails if not re.match(r"(info|office|kontakt|noreply|no-reply)@", e, re.I)]
        email = real[0] if real else emails[0]

    # Inhabername
    name_triggers = [
        "inhaber", "geschäftsführer", "geschäftsführerin",
        "ceo", "eigentümer", "betreiber", "managing director",
    ]
    contact_name = ""
    for i, line in enumerate(lines):
        ll = line.lower()
        for trigger in name_triggers:
            if trigger in ll:
                if ":" in line:
                    part = line.split(":", 1)[1].strip()
                    if 3 < len(part) < 60:
                        contact_name = part
                elif i + 1 < len(lines):
                    candidate = lines[i + 1]
                    if 3 < len(candidate) < 60:
                        contact_name = candidate
                break
        if contact_name:
            break

    return contact_name, email


async def enrich_lead(lead: Lead, browser) -> None:
    """Besucht Website → Impressum → extrahiert Name + E-Mail."""
    if not lead.website:
        return

    context = await browser.new_context(
        user_agent=random.choice(USER_AGENTS),
        locale="de-AT",
        extra_http_headers={"Accept-Language": "de-AT,de;q=0.9"},
    )
    page = await context.new_page()

    try:
        await page.goto(lead.website, wait_until="domcontentloaded", timeout=18_000)
        html = await page.content()

        # Impressum-Seite suchen
        imp_url = find_impressum_url(html, lead.website)
        if imp_url and imp_url != lead.website:
            await page.goto(imp_url, wait_until="domcontentloaded", timeout=12_000)
            html = await page.content()

        name, email = extract_contact_info(html)
        if name  and not lead.contact_name:
            lead.contact_name = name
        if email and not lead.email:
            lead.email = email

        status = f"name={name or '–':20}  email={email or '–'}"
        log.info(f"  ✓ {lead.company[:35]:<35}  {status}")

    except PWTimeout:
        log.warning(f"  ⏱ Timeout:  {lead.website}")
    except Exception as exc:
        log.warning(f"  ✗ Fehler:   {lead.website}  →  {exc}")
    finally:
        await context.close()
        await asyncio.sleep(random.uniform(1.0, 2.5))


async def enrich_all(leads: list[Lead]) -> None:
    async with async_playwright() as pw:
        browser = await pw.chromium.launch(headless=True)
        tasks   = [enrich_lead(l, browser) for l in leads if l.website]
        # Jeweils 3 parallel – höflich & schnell
        for i in range(0, len(tasks), 3):
            await asyncio.gather(*tasks[i:i+3])
        await browser.close()


# ── 3. Deduplizierung ─────────────────────────────────────────────────────────
def deduplicate(leads: list[Lead]) -> list[Lead]:
    seen_phones: set[str] = set()
    seen_fingerprints: set[str] = set()
    unique: list[Lead] = []
    for lead in leads:
        key_phone = (lead.phone or "").strip()
        key_name = normalize_for_match(lead.company)
        key_site = (lead.website or "").strip().lower()

        # Primär deduplizieren wir über Telefon.
        if key_phone:
            if key_phone in seen_phones:
                continue
            seen_phones.add(key_phone)
            unique.append(lead)
            continue

        # Wenn kein Telefon vorhanden ist: Name + Website (falls vorhanden) als Fingerprint.
        fp = f"name_site::{key_name}::{key_site}" if key_site else f"name::{key_name}"
        if fp in seen_fingerprints:
            continue
        seen_fingerprints.add(fp)
        unique.append(lead)
    return unique


# ── 4. CSV-Export (Close-CRM-Format) ─────────────────────────────────────────
FIELDS = ["Company", "Contact Name", "Phone", "Website", "Email", "Category"]

def save_csv(leads: list[Lead], filename: str) -> None:
    with open(filename, "w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=FIELDS)
        writer.writeheader()
        for l in leads:
            writer.writerow({
                "Company":      l.company,
                "Contact Name": l.contact_name,
                "Phone":        l.phone,
                "Website":      l.website,
                "Email":        l.email,
                "Category":     l.category,
            })
    log.info(f"💾 {filename}  →  {len(leads)} Einträge")


# ── Main ──────────────────────────────────────────────────────────────────────
def main():
    out_file = OUTPUT_FILE
    if USE_RADIUS:
        stem = OUTPUT_FILE[:-4] if OUTPUT_FILE.lower().endswith(".csv") else OUTPUT_FILE
        out_file = f"{stem}_{RADIUS_KM}km.csv"

    # Phase 1: OSM-Daten holen
    elements = fetch_osm_data(CITY, COUNTRY)
    leads    = osm_elements_to_leads(elements)
    log.info(f"📦 Vor Deduplizierung: {len(leads)}")
    leads = deduplicate(leads)
    log.info(f"📦 Nach Deduplizierung: {len(leads)}")

    # Phase 2: Websites scrapen
    with_website = [l for l in leads if l.website]
    log.info(f"\n🌐 Scrape {len(with_website)} Websites ...")
    asyncio.run(enrich_all(with_website))

    # Phase 3: Aufteilen & speichern
    complete   = [l for l in leads if l.phone]
    incomplete = [l for l in leads if not l.phone]

    log.info(f"\n✅ Mit Telefon:    {len(complete)}")
    log.info(f"⚠️  Ohne Telefon:   {len(incomplete)}")

    save_csv(complete,   out_file)
    save_csv(incomplete, out_file.replace(".csv", "_incomplete.csv"))
    log.info("\n🎉 Fertig!")


def _slugify_city(city: str) -> str:
    s = (city or "").lower().strip()
    s = re.sub(r"[^a-z0-9]+", "_", s)
    s = s.strip("_")
    s = re.sub(r"_+", "_", s)
    return s or "city"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Lead Scraper (OSM + Impressum-Scrape)")
    parser.add_argument("--city", default=CITY, help="z.B. Wels")
    parser.add_argument("--country", default=COUNTRY, help="z.B. Austria")
    parser.add_argument("--mode", choices=["radius", "city"], default="radius", help="radius=Umkreis, city=Stadtgrenze")
    parser.add_argument("--radius-km", type=float, default=RADIUS_KM, help="nur relevant bei --mode radius")
    args = parser.parse_args()

    CITY = args.city
    COUNTRY = args.country
    USE_RADIUS = (args.mode == "radius")
    RADIUS_KM = float(args.radius_km)
    OUTPUT_FILE = f"leads_{_slugify_city(CITY)}.csv"

    main()
