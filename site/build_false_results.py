#!/usr/bin/env python3
"""Build site/false-results.html: the results that turned out to be false.

Five lists (user request, 21 Nov 2026):

1. Survey rows refuted in Lean: tracker rows of `verify/survey/` whose status is NEGATION PROVED
   (the class "refuted" of build_progress.py, the ledger's "refuted" count), read the same way as
   the progress page (an exact generated identifier of the family, one row per identifier).
2. Errors found in the papers: curated in `site/false_results.json` ("paper_errors").
3. Survey records that disagree with their papers: the table "Discrepancies between the survey and
   the papers" of `verify/survey/NEW-RESULTS.md`.
4. Generated rows that are false only in the formal model: tracker rows, not proved and not
   refuted, whose current status (the text before any "Before:") says FALSE or REFUTED and does
   not say the refutation was withdrawn. These are about the generated statement or the model,
   not about the source.
5. Our own claims withdrawn: curated in `site/false_results.json` ("own_withdrawn").

    python3 site/build_false_results.py
"""
import datetime
import json
import os
import re

import progressdata as P
import layout
import refutations

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OUT = os.path.join(HERE, "false-results.html")
DATA = os.path.join(HERE, "false_results.json")
esc = P.esc

FALSEY = re.compile(r"\bFALSE\b|\bREFUTED\b|\bDISPROVED\b")
# not a current, proved falsity: withdrawn or historical, hypothetical ("a row shown false ... before
# #362 moves to NOT STATED"), only argued, or explicitly open
NOT_CURRENT = re.compile(r"NO LONGER|WITHDRAWN|WAS FALSE|TRUE AS RESTATED|SHOWN FALSE IN THE MODEL BEFORE|"
                         r"ARGUED FALSE|NEITHER PROVED NOR REFUTED")
SHAPE = re.compile(r"SHAPE REASON|BY THE SHAPE|MODEL-SHAPE|FALSE AS GENERATED")
ID_RE = re.compile(r"`((?:Claims\.[\w.]+\.)?(?:obligation|open|lb|optimal)_\w+)`")
STARTS = tuple(w for w, _ in P.STATUS_WORDS) + ("REFUTED", "FALSE")


def tracker_rows():
    """(family, file, identifier, class, status cell, statement cell) for every tracker row with a
    status; a later row of the same identifier replaces an earlier one (as on the progress page)."""
    P.WEAK = P.weakened_obligations()
    bare = P.bare_complexity_questions()
    rows = {}
    for fam, *_ in P.tracker():
        ids = P.claim_ids(fam)
        for path in P.family_files(fam):
            for line in P.read(path).splitlines():
                if not line.startswith("|") or "---" in line:
                    continue
                raw = [c.strip() for c in line.strip().strip("|").split("|")]
                up = [c.upper().strip("*_` ") for c in raw]
                si = next((i for i, c in enumerate(up) if c.startswith(STARTS)), None)
                if si is None:
                    continue
                name = next((n.split(".")[-1] for n in ID_RE.findall(line) if n.split(".")[-1] in ids), None)
                if name is None:
                    continue
                cls = P.book(name, up[si], bare, weak=name in P.WEAK) if up[si].startswith(
                    tuple(w for w, _ in P.STATUS_WORDS)) else "stated"
                # the statement: the longest other cell that is prose, not an identifier or a number
                prose = [c for i, c in enumerate(raw) if i != si and not ID_RE.fullmatch(c)
                         and not re.fullmatch(r"[\d\s`*]*", c) and len(c) > 25]
                stmt = max(prose, key=len) if prose else ""
                rows[(fam, name)] = (fam, os.path.basename(path), name, cls, raw[si], stmt)
    return list(rows.values())


def current(status):
    """The current part of a status cell: the text before any "Before:" or "Earlier:" history."""
    return re.split(r"\b(?:Before|Earlier):", status, flags=re.I)[0].upper()


def report_link(path):
    """A link to the site page of a report or Lean file when there is one, else the path."""
    if not path:
        return ""
    stem = os.path.splitext(os.path.basename(path))[0]
    for page in (f"report-{stem}.html", f"lean-{stem}.html"):
        if os.path.exists(os.path.join(HERE, page)):
            return f'<a href="{page}"><code>{esc(path)}</code></a>'
    return f"<code>{esc(path)}</code>"


def details(text, n=260):
    short = P.short(text, n)
    if short == " ".join(text.split()):
        return P.md_inline(text)
    return (f'<details><summary>{P.md_inline(short)}</summary>'
            f'<div class="fr-full">{P.md_inline(text)}</div></details>')


def table(head, rows):
    return ('<div class="pg-table"><table><thead><tr>' + "".join(f"<th>{h}</th>" for h in head)
            + "</tr></thead><tbody>" + "".join("<tr>" + "".join(f"<td>{c}</td>" for c in r) + "</tr>"
                                                for r in rows) + "</tbody></table></div>")


def discrepancies():
    """Rows of the table "Discrepancies between the survey and the papers" of NEW-RESULTS.md."""
    text = P.read(os.path.join(ROOT, "verify/survey/NEW-RESULTS.md"))
    m = re.search(r"^## Discrepancies between the survey and the papers.*?\n(.*?)(?=^## |\Z)", text, re.M | re.S)
    out, started = [], False
    for line in (m.group(1) if m else "").splitlines():
        if not line.startswith("|"):
            if started:
                break                                   # the table ends at its first non-table line
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if not started:
            started, width = True, len(cells)           # the header row
            continue
        if len(cells) != width:
            break                                       # the next table follows without a blank line
        if "---" not in line:
            out.append(cells[:4])
    return out


def build():
    data = json.load(open(DATA, encoding="utf-8"))
    rows = tracker_rows()
    refuted = sorted((r for r in rows if r[3] == "refuted"), key=lambda r: (r[0], r[2]))
    claims = [r for r in refuted if not r[2].startswith("open_")]
    answered = [r for r in refuted if r[2].startswith("open_")]
    model_only = []
    for r in rows:
        cur = current(r[4])
        if r[3] in ("proved", "refuted", "vacuous") or not FALSEY.search(cur) or NOT_CURRENT.search(cur):
            continue
        kind = "the generated statement" if SHAPE.search(cur) else "the model differs from the source"
        model_only.append(r + (kind,))
    model_only.sort(key=lambda r: (r[6], r[0], r[2]))
    disc = discrepancies()
    papers, own = data["paper_errors"], data["own_withdrawn"]

    def ref_rows(rs):
        return [(esc(f), f"<code>{esc(n)}</code>", details(s) if s else "", details(st, 320)) for f, _, n, _, st, s in rs]

    body = [
        '<nav class="crumbs"><a href="index.html">Home</a><span>/</span><span>Results found false</span></nav>',
        '<header><div class="eyebrow">Mobility Matters · results found false</div>',
        '<h1>Results that turned out to be false</h1>',
        '<p class="lede">Claims of the survey and of its papers that formalising them showed to be false, '
        'kept apart from statements that are false only because of how the formal model or the generated '
        'statement reads them, and from our own claims that were later withdrawn.</p></header>',
        '<div class="stats">'
        f'<a class="stat" href="#refuted"><b>{len(claims)}</b><span>survey rows refuted in Lean</span></a>'
        f'<a class="stat" href="#papers"><b>{len(papers)}</b><span>errors found in the papers</span></a>'
        f'<a class="stat" href="#records"><b>{len(disc)}</b><span>survey records that disagree with their papers</span></a>'
        f'<a class="stat" href="#model"><b>{len(model_only)}</b><span>rows false only in the formal model</span></a>'
        f'<a class="stat" href="#withdrawn"><b>{len(own)}</b><span>own claims withdrawn</span></a></div>',
        refutations.section("", heading="Refutations, explained", more=False),
        '<section id="refuted"><h2>Survey rows refuted in Lean</h2>',
        '<p>Tracker rows with the status <code>NEGATION PROVED</code>: a theorem of the library proves the negation '
        'of the exact generated obligation (the ledger\'s "refuted" count on the home page). A status is a tracker '
        'label: the audit of 24 October 2026 withdrew six earlier labels (see the last section), so each row names '
        'the Lean theorem that carries it.</p>',
        table(("family", "obligation", "statement", "status and Lean theorem"), ref_rows(claims)),
        '<p>The two grid rows of [Bramas2023Chirality] are explained with a worked example in '
        '<a href="explainers/grid-two-colours-theorem3.html">Two robots, two colours</a>.</p>',
    ]
    if answered:
        body += ['<h3>Open questions answered by a negation</h3>',
                 '<p>The negation of a generated open question answers it; these are not errors of the survey.</p>',
                 table(("family", "question", "statement", "status and Lean theorem"), ref_rows(answered))]
    body += [
        '</section><section id="papers"><h2>Errors found in the papers</h2>',
        '<p>Statements of the source papers (or conjectures stated there) found false while formalising them, '
        'with the evidence. Only findings checked against the paper are listed.</p>',
        table(("source", "claim", "finding", "evidence", "Lean", "report"),
              [(esc(e["source"]), esc(e["claim"]), esc(e["finding"]), esc(e["evidence"]),
                report_link(e.get("lean")), report_link(e.get("report"))
                + (f' · <a href="{esc(e["explainer"])}">explainer</a>' if e.get("explainer") else "")) for e in papers]),
        '</section><section id="records"><h2>Survey records that disagree with their papers</h2>',
        '<p>From <code>verify/survey/NEW-RESULTS.md</code>: the survey records a result that its paper does not '
        'state, or states with other conditions.</p>',
        table(("family", "survey record", "the paper says", "found by"), [tuple(P.md_inline(c) for c in r) for r in disc]),
        '</section><section id="model"><h2>Generated rows false only in the formal model</h2>',
        '<p>These rows are false as generated, but the fault is in the generated statement (its shape, for example '
        'a measure the model cannot express) or in a model that differs from the source; they say nothing against '
        'the source. Rows proved on a sub-family are included when the generated row itself is false.</p>',
        table(("why", "family", "obligation", "status"),
              [(esc(k), esc(f), f"<code>{esc(n)}</code>", details(st, 320)) for f, _, n, _, st, _, k in model_only]),
        '</section><section id="withdrawn"><h2>Our own claims withdrawn</h2>',
        '<p>Claims made on this site or in its reports that turned out to be false.</p>',
        table(("claim", "what happened", "record"),
              [(esc(e["claim"]), esc(e["finding"]), report_link(e.get("report"))) for e in own]),
        '</section>',
        '<p class="muted">Built ' + datetime.datetime.now().strftime("%d %B %Y, %H:%M")
        + ' from <code>verify/survey/</code> and <code>site/false_results.json</code>. Re-run '
          '<code>site/build_false_results.py</code> to refresh.</p>',
    ]
    out = layout.page("Results found false", "\n".join(body), head_extra=CSS, active="refutations")
    with open(OUT, "w", encoding="utf-8") as f:
        f.write(out)
    print("wrote", OUT, f"({len(claims)} refuted, {len(answered)} answered, {len(papers)} paper errors, "
                        f"{len(disc)} discrepancies, {len(model_only)} model-only, {len(own)} withdrawn)")


CSS = """<style>
.pg-table{max-width:100%;overflow-x:auto;-webkit-overflow-scrolling:touch;border:1px solid var(--line);border-radius:var(--radius);background:var(--bg-elev);margin-bottom:1.4rem}
.pg-table table{margin:0;border:0;min-width:100%}
main .pg-table table{display:table;overflow:visible}
.pg-table td{vertical-align:top;font-size:.92em;line-height:1.45}
main code{overflow-wrap:anywhere}
.fr-full{margin-top:.4em}
details summary{cursor:pointer}
section{margin:2em 0}
</style>"""


if __name__ == "__main__":
    P.freeze()                      # each tracker and the claims are parsed once
    build()
