"""What a family page of `site/results/` links to: the counts of the family and the other pages
of the site about it.  Read by `build_results.py` only.

Nothing is counted afresh.  The counts are the ledger's (`progressdata.family_records`, as the
progress page and the bars of the results pages read them) and the entry ledger of
`verify/survey/00-coverage.md` (the report behind the progress page's sentence on the survey
entries).  A link is returned only when its target is on disk: the pages of the other builders are
read as built (`reports.html`, `false-results.html`, `statements/`, `assumptions/`, `explainers/`,
`graph/`), so `build_results.py` runs after them (it is a late builder of `build_all.py`).
"""
from __future__ import annotations

import glob
import html
import json
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
GITHUB = "https://github.com/drdebmath/mm-lean/tree/main/"

#: An explainer that names no Lean file of a family's folder and no report: its family, by hand.
EXPLAINER_FAMILY = {"refutation-ooshita-theorem-7": "exploration-luminous"}

ENTRY_ROW = re.compile(r"\| (?:result|lower bound|optimality|open question) ")
DEFS_CELL = re.compile(r"\s*`(?:obligation|open)_\w+`")


def _read(path):
    try:
        with open(path, encoding="utf-8") as f:
            return f.read()
    except OSError:
        return ""


def camel(fam):
    return "".join(p.capitalize() for p in fam.split("-"))


def entry_counts():
    """family -> (survey entries, entries with a Lean definition), from the entry ledger of the
    coverage report: one row per survey entry, under a heading `### <family>/<variant>`."""
    text = _read(os.path.join(ROOT, "verify", "survey", "00-coverage.md"))
    out, fam = {}, None
    for line in text.partition("## Entry ledger")[2].splitlines():
        m = re.match(r"### ([\w-]+)/", line)
        if m:
            fam = m.group(1)
        elif line.startswith("## "):
            fam = None
        elif fam and ENTRY_ROW.match(line):
            cells = line.rstrip().rstrip("|").rsplit(" | ", 3)
            n, d = out.get(fam, (0, 0))
            out[fam] = (n + 1, d + (1 if len(cells) == 4 and DEFS_CELL.match(cells[1]) else 0))
    return out


def report_groups():
    """family -> number of reports in its group of `reports.html` (the internal group is left out)."""
    page = _read(os.path.join(HERE, "reports.html"))
    return {m.group(1): int(m.group(2)) for m in re.finditer(
        r'<section class="rgroup" id="g-([\w-]+)"><header class="ghead"><h2>[^<]*<span class="gcount">(\d+)</span>',
        page)}


def _report_family(slug):
    """The group of `reports.html` that lists the report `slug`."""
    page = _read(os.path.join(HERE, "reports.html"))
    at = page.find(f'href="report-{slug}.html"', page.find('class="rgroup"'))
    if at < 0:
        return None
    ids = re.findall(r'<section class="rgroup" id="g-([\w-]+)"', page[:at])
    return ids[-1] if ids else None


def explainers(families):
    """family -> [(slug, title)] for the published explainers.  The family of an explainer is that
    of the Lean files it shows (`MobilityMatters/Survey/<Family>/`, `Variants/<Family>/`), else
    that of the reports it links to, else `EXPLAINER_FAMILY`."""
    by_camel = {camel(f): f for f in families}
    try:
        published = json.loads(_read(os.path.join(HERE, "explainers_published.json")) or "[]")
    except ValueError:
        published = []
    out = {}
    for slug in published:
        src = _read(os.path.join(HERE, "explainers_src", f"{slug}.md"))
        if not src or not os.path.isfile(os.path.join(HERE, "explainers", f"{slug}.html")):
            continue
        title = next((l[2:].strip() for l in src.splitlines() if l.startswith("# ")), slug)
        votes = {}
        for name in re.findall(r"MobilityMatters[/.](?:Survey|Variants)[/.](\w+)", src):
            if name in by_camel:
                votes[by_camel[name]] = votes.get(by_camel[name], 0) + 1
        fam = max(votes, key=votes.get) if votes else None
        if fam is None:
            for rep in re.findall(r"report-([\w-]+?)(?:-review)?\.html", src):
                fam = _report_family(rep)
                if fam in families:
                    break
                fam = None
        fam = fam or EXPLAINER_FAMILY.get(slug)
        if fam in families:
            out.setdefault(fam, []).append((slug, title))
    return out


def _rows(page, sid):
    """The rows of the tables of the section `sid` of a built page, as lists of plain cells."""
    m = re.search(r'<section id="' + sid + r'">(.*?)</section>', page, re.S)
    rows = []
    for tr in re.findall(r"<tr>(.*?)</tr>", m.group(1) if m else "", re.S):
        cells = re.findall(r"<td>(.*?)</td>", tr, re.S)
        if cells:
            rows.append([html.unescape(re.sub(r"<[^>]+>", "", c)).strip() for c in cells])
    return rows


def refutations(expl):
    """family -> [(anchor of `false-results.html`, count, singular, plural)], for the sections
    of that page that name the family."""
    page = _read(os.path.join(HERE, "false-results.html"))
    if not page:
        return {}
    out = {}

    def add(fam, sid, one, many):
        got = out.setdefault(fam, {})
        n = got.get(sid, (0,))[0] + 1
        got[sid] = (n, one, many)

    for r in _rows(page, "refuted"):
        add(r[0], "refuted", "row refuted in Lean", "rows refuted in Lean")
    for r in _rows(page, "records"):
        add(re.split(r"[\s(]", r[0], 1)[0], "records", "survey record that disagrees with its paper",
            "survey records that disagree with their papers")
    for r in _rows(page, "model"):
        if len(r) > 1:
            add(r[1], "model", "row false only in the formal model", "rows false only in the formal model")
    try:
        errors = json.loads(_read(os.path.join(HERE, "false_results.json")) or "{}").get("paper_errors", [])
    except ValueError:
        errors = []
    of_explainer = {f"explainers/{slug}.html": fam for fam, items in expl.items() for slug, _ in items}
    if 'id="papers"' in page:
        for e in errors:
            fam = of_explainer.get(e.get("explainer", ""))
            if fam:
                add(fam, "papers", "error found in a paper", "errors found in the papers")
    order = ["refuted", "papers", "records", "model"]
    return {fam: [(sid,) + got[sid] for sid in order if sid in got] for fam, got in out.items()}


def statement_counts():
    """family -> (variants, entries, stated, proved) as `statements/index.html` shows them; used
    only to report a disagreement, never shown."""
    page = _read(os.path.join(HERE, "statements", "index.html"))
    head = re.findall(r"<th[^>]*>(.*?)</th>", page)
    out = {}
    for fam, cells in re.findall(r'<tr><td><a href="([\w-]+)\.html">.*?</a></td>((?:<td class="n">\d+</td>)+)</tr>', page):
        nums = dict(zip(head[1:], map(int, re.findall(r"\d+", cells.replace('class="n"', "")))))
        out[fam] = (nums.get("Variants"), nums.get("Entries"), nums.get("Stated in Lean"), nums.get("Proved"))
    return out


def collect(families, models):
    """family -> the data of its panel.  `families` are the survey ids; `models` maps a family to
    its model class id.  Every link is relative to `site/` (or absolute)."""
    entries = entry_counts()
    groups = report_groups()
    expl = explainers(set(families))
    refs = refutations(expl)
    out = {}
    for fam in families:
        c = camel(fam)
        d = {"entries": entries.get(fam), "links": {}}
        links = d["links"]
        if os.path.isfile(os.path.join(HERE, "statements", f"{fam}.html")):
            links["statements"] = f"statements/{fam}.html"
        index = _read(os.path.join(HERE, "assumptions", "index.html"))
        if f'id="m-{models[fam]}"' in index:
            own = len(glob.glob(os.path.join(HERE, "assumptions", "a", f"{fam}--*.html")))
            links["assumptions"] = (f"assumptions/index.html#m-{models[fam]}",
                                    own if own and 'id="problem-axes"' in index else 0)
        if groups.get(fam):
            links["reports"] = (f"reports.html#g-{fam}", groups[fam])
        if expl.get(fam):
            links["explainers"] = [(f"explainers/{s}.html", t) for s, t in expl[fam]]
        if refs.get(fam):
            links["refutations"] = [(f"false-results.html#{sid}", n, one if n == 1 else many)
                                    for sid, n, one, many in refs[fam]]
        if os.path.isfile(os.path.join(HERE, "graph", "index.html")) and \
                os.path.isfile(os.path.join(HERE, "graph", "results", f"survey-{c.lower()}.bin")):
            links["graph"] = f"graph/index.html#results/survey-{c.lower()}"
        src = [(label, rel) for label, rel in (("proofs", f"MobilityMatters/Survey/{c}"),
                                               ("statements", f"MobilityMatters/Formalization/Claims/{c}"))
               if os.path.isdir(os.path.join(ROOT, rel))]
        if src:
            links["source"] = [(label, GITHUB + rel) for label, rel in src]
        out[fam] = d
    return out
