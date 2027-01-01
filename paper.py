import datetime as dt, json, os, re, smtplib, ssl, sys, time, urllib.robotparser
from email.message import EmailMessage
from html import escape
from pathlib import Path
from urllib.parse import urljoin, urlparse
from zoneinfo import ZoneInfo
import feedparser, lxml.html, requests, trafilatura, yaml
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.units import inch
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import SimpleDocTemplate, Paragraph, PageBreak, Flowable, Spacer
from reportlab.lib.utils import ImageReader

ROOT = Path(__file__).parent
CFG = yaml.safe_load((ROOT / "settings.yaml").read_text())
STATE = ROOT / "state.json"
UA = {"User-Agent": "MorningPaper/1.0 (personal reader)"}
words = lambda t: len(t.split())

def fetch(url, tries=3):
    robots = urllib.robotparser.RobotFileParser()
    root = "{0.scheme}://{0.netloc}".format(urlparse(url))
    try:
        r = requests.get(root + "/robots.txt", headers=UA, timeout=20)
        robots.parse(r.text.splitlines() if r.ok else [])
    except requests.RequestException:
        robots.parse([])
    if not robots.can_fetch(UA["User-Agent"], url):
        raise RuntimeError("blocked by robots.txt: " + url)
    for n in range(tries):
        try:
            r = requests.get(url, headers=UA, timeout=30)
            r.raise_for_status()
            return r
        except requests.RequestException:
            if n == tries - 1: raise
            time.sleep(10 * (n + 1))

# ---------- books ----------
def split_book(text, size):
    text = text.replace("\r", "")
    text = re.sub(r"\[\d+\]", "", text)
    paras = [" ".join(p.split()) for p in re.split(r"\n\s*\n", text)]
    paras = [p for p in paras if p and not re.fullmatch(r"[_\W\d]+", p)]
    parts, cur, n = [], [], 0
    for p in paras:
        if cur and n + words(p) / 2 > size:
            parts.append(cur); cur, n = [], 0
        cur.append(p); n += words(p)
    if cur: parts.append(cur)
    return parts

def portions(book):
    path = ROOT / "books" / (book["id"] + ".json")
    if not path.exists():
        r = fetch(book["url"]); r.encoding = "utf-8"
        parts = split_book(r.text, CFG["book_portion_words"])
        if len(parts) < 20:
            raise RuntimeError(f"{book['title']}: download looks wrong ({len(parts)} portions)")
        path.parent.mkdir(exist_ok=True)
        path.write_text(json.dumps(parts, ensure_ascii=False, indent=1))
    return json.loads(path.read_text())

def book_item(section, state):
    pos = state["books"].setdefault(section["title"], {"book": 0, "part": 0})
    if pos["book"] >= len(section["books"]):
        raise RuntimeError("all books finished; add another in settings.yaml")
    book = section["books"][pos["book"]]
    parts = portions(book)
    i = pos["part"]
    pos["part"] += 1
    if pos["part"] >= len(parts):
        pos.update(book=pos["book"] + 1, part=0)
    return {"title": book["title"], "by": f"{book['author']} · portion {i+1} of {len(parts)}",
            "paras": parts[i], "url": book["url"]}

# ---------- proverb and painting ----------
def proverb_item(today):
    key = os.environ.get("ESV_API_KEY", "").strip()
    if not key:
        raise RuntimeError("ESV_API_KEY secret is missing")
    params = {"q": f"Proverbs {today.day}", "include-headings": "false", "include-footnotes": "false",
              "include-passage-references": "false", "include-short-copyright": "false",
              "include-verse-numbers": "true", "include-first-verse-numbers": "true"}
    for n in range(3):
        try:
            r = requests.get("https://api.esv.org/v3/passage/text/", params=params,
                             headers={"Authorization": "Token " + key}, timeout=30)
            r.raise_for_status()
            break
        except requests.RequestException:
            if n == 2: raise
            time.sleep(10)
    text = "".join(r.json()["passages"])
    verses = [re.sub(r"^\[(\d+)\]", r"\1 ", " ".join(v.split()))
              for v in re.split(r"(?=\[\d+\])", text) if v.strip()]
    if not verses:
        raise RuntimeError("ESV returned no text")
    return {"title": f"Proverbs {today.day}", "paras": verses,
            "by": "Scripture quotations are from the ESV® Bible (The Holy Bible, English Standard Version®), "
                  "© 2001 by Crossway, a publishing ministry of Good News Publishers. Used by permission. All rights reserved.",
            "url": f"https://www.esv.org/Proverbs+{today.day}/"}

def painting(today):
    """Return (image path, caption) for today's painting, or None."""
    listing = ROOT / "paintings.txt"
    if not listing.exists(): return None
    titles = [t.strip() for t in listing.read_text(encoding="utf-8").splitlines()
              if t.strip() and not t.startswith("#")]
    agent = {"User-Agent": "MorningPaper/1.0 (https://github.com/coatsnathan-spec/morning-paper)"}
    for step in range(min(5, len(titles))):
        title = titles[(today.toordinal() + step * 11) % len(titles)]
        try:
            q = {"action": "query", "format": "json", "redirects": 1, "titles": title,
                 "prop": "pageimages|description", "pithumbsize": 960, "pilicense": "free"}
            r = requests.get("https://en.wikipedia.org/w/api.php", params=q, headers=agent, timeout=30)
            r.raise_for_status()
            info = next(iter(r.json()["query"]["pages"].values()))
            img = requests.get(info["thumbnail"]["source"], headers=agent, timeout=30)
            img.raise_for_status()
            path = Path("/tmp/painting.jpg"); path.write_bytes(img.content)
            name = re.sub(r" \([^)]*\)$", "", info["title"])
            return path, ", ".join(filter(None, [name, info.get("description")]))
        except Exception as e:
            print(f"painting failed ({title}): {e!r}")
    return None

# ---------- resolutions ----------
def parse_resolutions(page):
    found = {}
    for el in lxml.html.fromstring(page).iter("p", "li"):
        if el.tag == "p" and any(a.tag == "li" for a in el.iterancestors()):
            continue
        text = " ".join(el.text_content().split())
        m = re.match(r"(\d{1,2})\s*[.\-]\s*(?=[A-Z])", text)
        if m:
            n, text = int(m.group(1)), text[m.end():]
        elif el.tag == "li" and el.getparent().tag == "ol":
            siblings = el.getparent().findall("li")
            n = int(el.get("value") or int(el.getparent().get("start", 1)) + siblings.index(el))
            if "Resolved" not in text and "benevolence" not in text: continue
        else:
            continue
        if 1 <= n <= 70: found.setdefault(n, text)
    return found

def resolution_item(section, today):
    url = section["url"]
    path = ROOT / "books" / "edwards-resolutions.json"
    if not path.exists():
        found = parse_resolutions(fetch(url).content)
        if len(found) != 70:
            raise RuntimeError(f"expected 70 resolutions, found {len(found)}; "
                               f"missing {sorted(set(range(1, 71)) - set(found))}")
        path.parent.mkdir(exist_ok=True)
        path.write_text(json.dumps([found[n] for n in range(1, 71)], ensure_ascii=False, indent=1))
    all_ = json.loads(path.read_text())
    n = (today.timetuple().tm_yday - 1) % len(all_)  # January 1 is Resolution 1
    return {"title": f"Resolution {n + 1}", "by": "Jonathan Edwards", "paras": [all_[n]],
            "url": url, "front": False}

# ---------- articles ----------
def is_transcript(url, title, text):
    """True for podcast or video transcripts and episode pages."""
    if re.search(r"podcast|transcript|\bepisode\b", f"{url} {title}", re.I):
        return True
    opening = text[:1500]
    if re.search(r"welcome (back )?to .{0,60}podcast|\b(in|on) (this|today.s) episode|"
                 r"\b(episode|podcast|audio) transcript\b|listen to (this|the) (episode|podcast)", opening, re.I):
        return True
    # many "Name:" lines suggest a recorded conversation
    speakers = re.findall(r"(?m)^\W*(?:Speaker \d|Host|Guest|[A-Z][a-z]+(?: [A-Z][a-z]+)?)\W*:\s", text)
    return len(speakers) >= 8

SKIP = re.compile(r"/(tag|category|author|page|topic|topic-index|series|series-index|about|donate|store|podcast|events?)(/|$)")

def links(src):
    feed_url = src.get("feed")
    page = None
    if not feed_url:
        page = fetch(src["url"]).text
        m = re.search(r'<link[^>]+application/(?:rss|atom)\+xml[^>]*>', page)
        h = m and re.search(r'href=["\']([^"\']+)', m.group())
        feed_url = h and urljoin(src["url"], h.group(1))
    if feed_url:
        try:
            found = [e.link for e in feedparser.parse(fetch(feed_url).content).entries if "link" in e]
            if found: return found
        except Exception as e:
            print(f"  feed failed for {src['name']}: {e}")
    page = page or fetch(src["url"]).text
    host = urlparse(src["url"]).netloc
    out = []
    for h in re.findall(r'<a[^>]+href=["\']([^"\'#?]+)', page):
        u = urljoin(src["url"], h)
        slug = u.rstrip("/").split("/")[-1]
        if urlparse(u).netloc == host and not SKIP.search(u) and slug.count("-") >= 3 and u not in out:
            out.append(u)
    return out

def article_item(section, state, cap):
    srcs = section["sources"]
    turn = state["turn"].get(section["title"], 0)
    for step in range(len(srcs)):
        src = srcs[(turn + step) % len(srcs)]
        state["turn"][section["title"]] = (turn + step + 1) % len(srcs)
        try:
            new = [u for u in links(src) if u not in state["seen"]][:8]
            found = []
            for u in new:
                try:
                    data = trafilatura.bare_extraction(fetch(u, 2).text, url=u, with_metadata=True, include_formatting=True)
                except Exception as e:
                    print(f"  skipped {u}: {e}"); continue
                if data and not isinstance(data, dict): data = data.as_dict()
                text = (data or {}).get("text") or ""
                # short pages are usually teasers, videos or paywalls
                if words(text) < 400 or re.search(r"(subscribe|log ?in) to (continue|keep) reading", text, re.I):
                    continue
                if is_transcript(u, data.get("title"), text):
                    print(f"  skipped transcript: {u}"); continue
                found.append({"title": data.get("title") or u, "url": u,
                              "by": " · ".join(filter(None, [data.get("author"), src["name"]])),
                              "paras": [p for p in text.split("\n") if p.strip()]})
                if words(text) <= cap: break
        except Exception as e:
            print(f"SOURCE DOWN {src['name']}: {e}")
            continue  # try the next source
        if found:
            best = min(found, key=lambda a: words(" ".join(a["paras"])))
            state["seen"].append(best["url"])
            return best
        print(f"nothing new and readable at {src['name']}")
    return None

# ---------- front page ----------
PSALM_VERSES = [int(n) for n in """6 12 8 8 12 10 17 9 20 18 7 8 6 7 5 11 15 50 14 9 13 31 6 10 22 12 14 9 11 12
24 11 22 22 28 12 40 22 13 17 13 11 5 26 17 11 9 14 20 23 19 9 6 7 23 13 11 11 17 12 8 12 11 10 13 20 7 35 36 5
24 20 28 23 10 12 20 72 13 19 16 8 18 12 13 17 7 18 52 17 16 15 5 23 11 13 12 9 9 5 8 28 22 35 45 48 43 13 31 7
10 10 9 8 18 19 2 29 176 7 8 9 4 8 5 6 5 6 8 8 3 18 3 3 21 26 9 8 24 13 10 7 12 15 21 10 20 14 9 6""".split()]

def psalm_of_the_day(today):
    """A scattered but non-repeating walk through every verse of Psalms."""
    n = today.toordinal() * 1009 % sum(PSALM_VERSES)
    for chapter, count in enumerate(PSALM_VERSES, 1):
        if n < count: break
        n -= count
    ref = f"Psalm {chapter}:{n + 1}"
    try:
        params = {"q": ref, "include-headings": "false", "include-footnotes": "false",
                  "include-passage-references": "false", "include-short-copyright": "false",
                  "include-verse-numbers": "false", "include-first-verse-numbers": "false"}
        r = requests.get("https://api.esv.org/v3/passage/text/", params=params, timeout=30,
                         headers={"Authorization": "Token " + os.environ["ESV_API_KEY"].strip()})
        r.raise_for_status()
        return " ".join("".join(r.json()["passages"]).split()), ref
    except Exception as e:
        print(f"psalm failed: {e!r}")
        return None

def font(name, file, fallback):
    """Download a free Google font once per run; fall back if that fails."""
    path = Path("/tmp") / (name + ".ttf")
    try:
        if not path.exists():
            r = requests.get("https://raw.githubusercontent.com/google/fonts/main/ofl/" + file, timeout=30)
            r.raise_for_status()
            path.write_bytes(r.content)
        pdfmetrics.registerFont(TTFont(name, path))
        return name
    except Exception as e:
        print(f"font {name} unavailable: {e!r}")
        return fallback

class FrontPage(Flowable):
    def __init__(self, items, missing, today, total):
        super().__init__()
        self.items, self.missing, self.today, self.total = items, missing, today, total

    def wrap(self, w, h):
        self.width, self.height = w, h - 2
        return self.width, self.height

    def draw(self):
        c, W, y = self.canv, self.width, self.height
        today = self.today
        black = font("Masthead", "unifrakturmaguntia/UnifrakturMaguntia-Book.ttf", "Times-Bold")
        headline = font("Headline", "dmserifdisplay/DMSerifDisplay-Regular.ttf", "Times-Bold")
        text = font("Garamond", "ebgaramond/EBGaramond%5Bwght%5D.ttf", "Times-Roman")
        italic = font("GaramondItalic", "ebgaramond/EBGaramond-Italic%5Bwght%5D.ttf", "Times-Italic")

        def rule(at, thick=0.8):
            c.setLineWidth(thick); c.line(0, at, W, at)

        def block(words_, face, size, x, top, width):
            style = ParagraphStyle("f", fontName=face, fontSize=size, leading=size * 1.15, alignment=1)
            p = Paragraph(escape(words_), style)
            _, h = p.wrap(width, 1000)
            p.drawOn(c, x, top - h)
            return top - h

        y -= 12
        c.setFont(text, 12)
        c.drawString(0, y, f"Edition No. {today.timetuple().tm_yday}")
        c.drawRightString(W, y, f"{self.total} minutes")
        size = 60
        while pdfmetrics.stringWidth(CFG["name"], black, size) > W: size -= 1
        y -= size + 8
        c.setFont(black, size); c.drawCentredString(W / 2, y, CFG["name"])
        y -= 20; rule(y, 2.5); rule(y - 4)
        y -= 23; c.setFont(text, 13)
        c.drawCentredString(W / 2, y, f"{today:%A, %B} {today.day}, {today.year}")
        y -= 10; rule(y)

        art, caption = painting(today) or (ROOT / "cover.jpg", "")
        box = 226
        if art.exists():
            try:
                img = ImageReader(str(art))
                iw, ih = img.getSize()
                k = min(W / iw, box / ih)
                c.drawImage(img, (W - iw * k) / 2, y - 8 - box + (box - ih * k) / 2, iw * k, ih * k)
            except Exception as e:
                print(f"cover art skipped: {e!r}")
        y -= box + 14
        if caption:
            y = block(caption, italic, 8.5, 0, y, W) - 4

        verse = psalm_of_the_day(today)
        rule(y); y -= 6
        if verse:
            words_, ref = verse
            size = 14 if len(words_) < 180 else 11.5
            y = block(f"{words_}  {ref} (ESV)", italic, size, 20, y, W - 40) - 6
            rule(y)

        def story(i, x, top, width, big):
            section, it = self.items[i]
            c.setFont(text, 9.5)
            label = section.upper()
            y_ = top - 14
            if pdfmetrics.stringWidth(label, text, 9.5) <= width:
                c.drawCentredString(x + width / 2, y_, label); y_ -= 5
            else:
                y_ = block(label, text, 9.5, x, top - 4, width) - 3
            size = 25 if big else 15
            if len(it["title"]) > 60: size -= 2
            y_ = block(it["title"], headline, size, x, y_, width)
            by = "" if it["title"].startswith("Proverbs ") else it["by"].split(" · ")[-1]
            if by: y_ = block(by, italic, 10.5, x, y_ - 3, width)
            c.linkRect("", f"s{i}", (x, y_, x + width, top), relative=1)
            return y_

        shown = [i for i, (_, it) in enumerate(self.items) if it.get("front", True)]
        if shown:
            y = story(shown[0], 0, y, W, True) - 8
            rule(y)
            rest = shown[1:]
            if rest:
                cw = W / len(rest)
                bottom = min([story(i, k * cw + 8, y, cw - 16, False) for k, i in enumerate(rest)]) - 8
                for k in range(1, len(rest)):
                    c.setLineWidth(0.8); c.line(k * cw, y - 6, k * cw, bottom)
                y = bottom
        for i, (_, it) in enumerate(self.items):  # resolution sits at the very bottom
            if not it.get("front", True):
                rule(y)
                y = story(i, 0, y, W, False) - 8
        if self.missing:
            y = block("Unavailable today: " + ", ".join(self.missing), italic, 10, 0, y - 4, W) - 4
        rule(y, 2.5); rule(y - 4)

# ---------- pdf ----------
def clean(p):
    """Return (plain text, is_heading) for a paragraph with formatting marks."""
    p = p.strip()
    bold_line = re.fullmatch(r"\*\*[^*]+\*\*", p) and words(p) <= 15
    is_head = bool(re.match(r"#{1,6} ", p) or bold_line)
    p = re.sub(r"^#{1,6} +", "", p)
    p = re.sub(r"\*\*(.+?)\*\*", r"\1", p)
    p = re.sub(r"(?<![\w*])\*(?!\s)([^*]+?)(?<!\s)\*(?![\w*])", r"\1", p)
    return p, is_head

def fonts():
    d = Path("/usr/share/fonts/truetype/dejavu")
    try:
        pdfmetrics.registerFont(TTFont("Body", d / "DejaVuSerif.ttf"))
        pdfmetrics.registerFont(TTFont("Bold", d / "DejaVuSerif-Bold.ttf"))
        return "Body", "Bold"
    except Exception:
        return "Times-Roman", "Times-Bold"

def build(items, missing, path, today):
    body_f, bold_f = fonts()
    body = ParagraphStyle("b", fontName=body_f, fontSize=12, leading=18, spaceAfter=9)
    head = ParagraphStyle("h", parent=body, fontName=bold_f, fontSize=17, leading=22)
    cover = ParagraphStyle("c", parent=head, fontSize=28, leading=36, alignment=1)
    subhead = ParagraphStyle("s", parent=body, fontName=bold_f, keepWithNext=1, spaceBefore=6)
    center = ParagraphStyle("m", parent=body, alignment=1)
    minutes = lambda it: max(1, round(words(" ".join(it["paras"])) / CFG["words_per_minute"]))

    class Doc(SimpleDocTemplate):
        def afterFlowable(self, f):
            if hasattr(f, "key"):
                self.canv.bookmarkPage(f.key)
                self.canv.addOutlineEntry(f.label, f.key, 0)

    def marked(text, style, key, label):
        p = Paragraph(text, style); p.key, p.label = key, label; return p

    story = [FrontPage(items, missing, today, sum(minutes(it) for _, it in items)), PageBreak(),
             marked("Today’s Reading", head, "front", "Today’s Reading")]
    for i, (section, it) in enumerate(items):
        link = f'<a href="{escape(it["url"])}" color="#1a4f8b">{escape(it["url"])}</a>'
        story.append(Paragraph(f'<a href="#s{i}" color="#000000">{escape(section)}: {escape(it["title"])}</a> ({link}) · {minutes(it)} min', body))
    story.append(Paragraph(f"Total: {sum(minutes(it) for _, it in items)} minutes", body))
    for m in missing:
        story.append(Paragraph(f"Unavailable today: {escape(m)}", body))
    for i, (section, it) in enumerate(items):
        story += [PageBreak(), marked(escape(it["title"]), head, f"s{i}", f"{section}: {it['title']}"),
                  Paragraph(escape(it["by"]), body)]
        for p in it["paras"]:
            text, is_head = clean(p)
            if text:
                story.append(Paragraph(escape(text), subhead if is_head else body))
        story.append(Paragraph(f'<a href="{escape(it["url"])}" color="#1a4f8b">Source</a> · <a href="#front" color="#1a4f8b">Back to front page</a>', body))
    Doc(str(path), pagesize=(8.5*inch, 11*inch), leftMargin=72, rightMargin=72,
        topMargin=72, bottomMargin=72, title=CFG["name"]).build(story)

def send(path, today):
    addr = os.environ.get("GMAIL_ADDRESS", "").strip()
    pw = "".join(os.environ.get("GMAIL_APP_PASSWORD", "").split())  # drops spaces and line breaks
    if "@" not in addr:
        sys.exit("GMAIL_ADDRESS secret is missing or is not an email address.")
    if len(pw) != 16 or not (pw.isascii() and pw.isalpha()):
        sys.exit(f"GMAIL_APP_PASSWORD should be 16 letters; got {len(pw)} characters. "
                 "Create a new app password and save the secret again.")
    msg = EmailMessage()
    msg["From"] = msg["To"] = addr
    msg["Subject"] = f"{CFG['name']}: {today:%a %b %d}"
    msg.set_content("Today's paper is attached.")
    msg.add_attachment(path.read_bytes(), maintype="application", subtype="pdf", filename=path.name)
    print(f"PDF size: {path.stat().st_size // 1024} KB")
    for attempt, port in enumerate((465, 587, 465, 587)):
        smtp = None
        try:
            if port == 465:
                smtp = smtplib.SMTP_SSL("smtp.gmail.com", port, timeout=60)
            else:
                smtp = smtplib.SMTP("smtp.gmail.com", port, timeout=60)
                smtp.starttls(context=ssl.create_default_context())
            smtp.login(addr, pw)
            break
        except smtplib.SMTPAuthenticationError:
            sys.exit("Gmail rejected the sign-in. Check the address and make a new app password.")
        except (smtplib.SMTPException, OSError) as e:
            print(f"Sign-in on port {port} failed: {e}")
            if smtp: smtp.close()
            if attempt == 3: raise
            time.sleep(20)
    with smtp:
        smtp.send_message(msg)  # not retried, to avoid sending twice

def main():
    today = dt.datetime.now(ZoneInfo(CFG["timezone"])).date()
    state = {"books": {}, "turn": {}, "seen": []}
    if STATE.exists(): state.update(json.loads(STATE.read_text()))
    done, missing, used = {}, [], 0
    order = sorted(CFG["sections"], key=lambda s: s["type"] == "article")  # books first
    left = sum(s["type"] == "article" for s in order)
    for s in order:
        before = json.loads(json.dumps(state["books"]))
        try:
            if s["type"] == "resolution":
                item = resolution_item(s, today)
            elif s["type"] == "proverb":
                item = proverb_item(today)
            elif s["type"] == "book":
                item = book_item(s, state)
            else:
                cap = (CFG["total_minutes"] * CFG["words_per_minute"] - used) / left
                left -= 1
                item = article_item(s, state, cap)
        except Exception as e:
            print(f"SECTION FAILED {s['title']}: {e}")
            state["books"], item = before, None
        if item:
            done[s["title"]] = item; used += words(" ".join(item["paras"]))
        else:
            missing.append(s["title"])
    if not done: sys.exit("Nothing to send.")
    items = [(s["title"], done[s["title"]]) for s in CFG["sections"] if s["title"] in done]
    out = ROOT / f"morning-paper-{today}.pdf"
    build(items, missing, out, today)
    send(out, today)
    if os.environ.get("SAVE_PLACE", "true") == "true":
        STATE.write_text(json.dumps(state, indent=1))
    print("Sent.", "Missing:", missing or "none")

if __name__ == "__main__":
    main()
