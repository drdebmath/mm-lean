#!/usr/bin/env python3
"""Build site/verification.html from the verification reports in Lean/verify.

Each group of the repository's code was reviewed by an agent; the main session re-ran the cited
checks before accepting the review.  Every file in `verify/` is a verification report; this
script renders each one with the site's Markdown converter (`md.py`) and puts them on one page,
behind an index table that links to the section of each file.

More reports may be added to `verify/` at any time: re-running the script picks them up.

    python3 Lean/site/build_verification.py
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
VERIFY = os.path.join(ROOT, "verify")
OUT = os.path.join(HERE, "verification.html")

if HERE not in sys.path:
    sys.path.insert(0, HERE)

try:
    import md
    import layout
    from sitelib import mdi
except ImportError as exc:                                  # pragma: no cover
    sys.exit("build_verification.py: cannot import the site modules "
             f"({exc}); is site/md.py and site/layout.py present?")

INTRO = ("Each group of the repository's code was reviewed by an agent; the main session "
         "re-ran the cited checks before accepting the review.")


# ---------------------------------------------------------------- helpers


def slug(text):
    """A short, unique HTML id for a piece of text."""
    return re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")


def first_heading(text):
    """The first `#` heading of the text, or None."""
    for line in text.split("\n"):
        m = re.match(r"^#\s+(.*\S)\s*$", line)
        if m:
            return m.group(1)
    return None


def reports():
    """The verification reports, in file-name order: (name, path)."""
    if not os.path.isdir(VERIFY):
        return []
    names = sorted(n for n in os.listdir(VERIFY) if n.endswith(".md"))
    return [(n, os.path.join(VERIFY, n)) for n in names]


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


STAR = "\x01"


def protect(text):
    """Hide the stars inside inline code spans from the inline renderer.

    The shared converter (`md.py`, via `build_assumptions.mdi`) applies the italic rule before
    the code rule, so a code span that contains a star — `*.py`, say — comes out as
    `<code><i>.py</code>`, with the italic tag closing outside the code span.  The stars of
    the inline code spans are replaced by a placeholder here and restored in the rendered
    HTML, which leaves the code spans intact.  Fenced blocks are left alone.
    """
    out = []
    fence = False
    for line in text.split("\n"):
        if line.lstrip().startswith("```"):
            fence = not fence
            out.append(line)
            continue
        if fence:
            out.append(line)
            continue
        out.append(re.sub(r"`([^`]+)`",
                          lambda m: "`" + m.group(1).replace("*", STAR) + "`",
                          line))
    return "\n".join(out)


def qualify(html, prefix):
    """Make the ids of the inner sections unique across the whole page."""
    return re.sub(r'<section id="([^"]+)"',
                  lambda m: '<section id="%s-%s"' % (prefix, m.group(1)),
                  html)


# ---------------------------------------------------------------- the page

#: The groups of the reports, in the order the page shows them: (key, title, what is checked and
#: how, a test on the file name).
GROUPS = [
    ("search", "The computer searches",
     "An agent read every script of <code>search/</code> that a report cites, re-ran it on small "
     "inputs, and compared its model and its numbers with the report and the paper.",
     lambda n: re.match(r"0\d-search-", n)),
    ("fidelity", "Fidelity of the Lean theorems",
     "An agent compared a Lean file with the report it formalises: the model, each step of the "
     "proof, and the final statement, looking for weakened or vacuous hypotheses.",
     lambda n: n.startswith("F")),
    ("rows", "Survey rows proved in Lean",
     "One note per proved survey row (or group of rows): which row, over which model (the generated "
     "one or a hand-written one), and how it is counted in the ledger.",
     lambda n: re.match(r"(disk|line|grid|rays)-", n)),
    ("papers", "The papers of the survey",
     "Which papers are formalised, and an audit of those formalisations against the PDFs.",
     lambda n: n.startswith("papers")),
    ("bookkeeping", "Bookkeeping and audits",
     "Generated inventories that keep the survey data, the generated obligations, the trackers and "
     "the site in step; they record evidence and certify nothing.",
     lambda n: n in ("contract-inventory.md", "statement-catalogue.md", "work-registry.md",
                     "linked-source-drift.md", "obligation-ownership-links.md", "blockers.md")),
    ("worklists", "Work lists",
     "Rankings and work lists used to choose what to prove next.",
     lambda n: n in ("ranking.md", "ranking-notes.md", "variants.md")),
    ("other", "Other reports", "", lambda n: True),
]

#: The verdict of the reports whose verdict is spread over a long section, in one line.
VERDICTS = {
    "01-search-ring.md": "OK: every number checked reproduces; one latent bug in an unused script "
                         "(<code>search/certs.py</code>), minor robustness notes.",
    "02-search-torus.md": "No bug; every recorded output reproduced. One modelling caveat on the "
                          "computer-assisted Theorem N; the search-free proof is unaffected.",
    "03-search-grid.md": "No bug; the two simulators match the model of Nagahama–Ooshita–Inoue and "
                         "every number re-run reproduced. Five minor code issues, four report fixes.",
    "04-search-dispersion-trees.md": "OK for every script; one section of a report has no code in the "
                                     "repository to re-run.",
    "F1-exploration-known-n-fidelity.md": "OK: compiles with no <code>sorry</code>, faithful to the "
                                          "report and the papers; minor cosmetic issues only.",
    "papers-audit.md": "Each paper file read in full against its PDF; many are OVERSTATED or in the "
                       "WRONG MODEL. The verdict per file is in its summary table.",
    "papers.md": "One row per paper of the survey: what is formalised, and where.",
    "blockers.md": "What blocks progress now, one item per blocker (also read by the Progress page).",
    "linked-source-drift.md": "Freshness check of the records linked to an owning proof: which links "
                              "have drifted from their source record.",
    "ranking.md": "The generated obligations ranked by ease, with the clusters one theorem could "
                  "discharge at once.",
    "variants.md": "The work list by variant: for each problem in each model, what the paper gives and "
                   "what the library has.",
}

#: Blocks longer than this many lines (code) or rows (tables) are folded.
FOLD_LINES = 15


def one_line(text):
    """A one-line summary of a report without a hand-written verdict: the first sentence of the
    first paragraph after the title (or of its Status / Result section)."""
    paras = re.split(r"\n\s*\n", text)
    pick = None
    for k, p in enumerate(paras):
        p = p.strip()
        if re.match(r"##\s+(Status|Result)", p):
            rest = re.sub(r"\A##[^\n]*\n?", "", p).strip()
            pick = rest or (paras[k + 1].strip() if k + 1 < len(paras) else "")
            break
    if pick is None:
        for p in paras:
            p = p.strip()
            if not p or p.startswith(("#", "|", "```", "<!--")) or p.lower().startswith(("read-only", "scope: read-only")):
                continue
            pick = p
            break
    if not pick:
        return ""
    pick = re.sub(r"\A##[^\n]*\n", "", pick)
    pick = pick.split("\n|")[0]
    t = " ".join(pick.split())
    t = re.sub(r"^[-*]\s+", "", t)
    m = re.search(r"^(.{40,}?[.])(\s|$)", t)
    t = m.group(1) if m else t
    if len(t) > 220:
        t = t[:220].rsplit(" ", 1)[0] + " …"
    return mdi(t.rstrip(":"))


def fold(html):
    """Fold the long code blocks and tables of a report into <details>."""
    def code(m):
        n = m.group(0).count("\n") + 1
        if n <= FOLD_LINES:
            return m.group(0)
        return (f"<details class=\"vf\"><summary>Show the listing ({n} lines)</summary>"
                f"{m.group(0)}</details>")

    def table(m):
        n = m.group(0).count("<tr>") - 1
        if n <= FOLD_LINES:
            return m.group(0)
        return (f"<details class=\"vf\"><summary>Show the table ({n} rows)</summary>"
                f"{m.group(0)}</details>")
    html = re.sub(r"<pre>.*?</pre>", code, html, flags=re.S)
    html = re.sub(r"<div class=\"table-wrap\"><table>.*?</table></div>", table, html, flags=re.S)
    return html


CSS = """<style>
.vr-summary{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(260px,100%),1fr));gap:0 28px;margin:8px 0 24px}
.vr-summary>div{border-top:1px solid var(--line);padding:12px 0}
.vr-summary h3{font-size:1rem;margin:0 0 4px}
.vr-summary p{font-size:.9rem;color:var(--fg-soft);margin:0}
.vr-tools{display:flex;flex-wrap:wrap;gap:8px;margin:0 0 12px}
.vr-group{margin-top:36px}
.vr-group>header{border-top:1px solid var(--line);padding-top:10px;margin-bottom:8px}
.vr-group>header h2{margin:0}
.vr-group>header p{margin:4px 0 0;color:var(--muted);font-size:.92rem;max-width:80ch}
details.vr{border-bottom:1px solid var(--line);margin:0}
details.vr>summary{list-style:none;display:grid;grid-template-columns:minmax(0,1fr) auto;gap:4px 16px;padding:12px 0;font-weight:400}
details.vr>summary::-webkit-details-marker{display:none}
details.vr>summary::before{content:"+";grid-row:1/3;position:absolute;margin-left:-20px;font:600 1rem/1.4 var(--mono);color:var(--accent)}
details.vr[open]>summary::before{content:"−"}
details.vr>summary{position:relative;margin-left:20px}
.vr-title{font-weight:600}
.vr-meta{font:500 .75rem/1.6 var(--mono);color:var(--muted);white-space:nowrap}
.vr-verdict{grid-column:1/-1;font-size:.9rem;color:var(--fg-soft)}
details.vr>.prose{padding:0 0 24px 20px}
details.vf{margin:.6rem 0 1rem}
details.vf>summary{font:500 .85rem/1.4 var(--sans);color:var(--accent)}
@media (max-width:600px){details.vr>summary{grid-template-columns:minmax(0,1fr)}.vr-meta{white-space:normal}details.vr>.prose{padding-left:0}}
@media print{details.vr>.prose,details.vf>*{display:block}}
</style>"""

JS = """<script>
(function(){
function openTo(id){var el=id&&document.getElementById(id);if(!el)return;
for(var d=el;d;d=d.parentElement){if(d.tagName==='DETAILS')d.open=true;}
el.scrollIntoView();}
function fromHash(){try{openTo(decodeURIComponent(location.hash.slice(1)));}catch(e){}}
window.addEventListener('hashchange',fromHash);
if(location.hash)window.addEventListener('load',fromHash);
document.querySelectorAll('[data-fold]').forEach(function(b){b.addEventListener('click',function(){
var open=b.getAttribute('data-fold')==='open';
document.querySelectorAll('details.vr').forEach(function(d){d.open=open;});});});
window.addEventListener('beforeprint',function(){document.querySelectorAll('details').forEach(function(d){d.open=true;});});
})();
</script>"""


def build():
    body = []
    groups = {k: [] for k, *_ in GROUPS}
    total_words = 0
    for name, path in reports():
        text = read(path)
        title, html = md.convert(protect(text))
        html = html.replace(STAR, "*")
        if not title:
            title = first_heading(text) or os.path.splitext(name)[0]
        sid = "v-" + slug(os.path.splitext(name)[0])
        words = len(text.split())
        total_words += words
        verdict = VERDICTS.get(name) or one_line(text)
        key = next(k for k, _, _, test in GROUPS if test(name))
        groups[key].append(
            f"<details class=\"vr\" id=\"{sid}\"><summary>"
            f"<span class=\"vr-title\">{mdi(title)}</span>"
            f"<span class=\"vr-meta\">verify/{name} · {words:,} words</span>"
            + (f"<span class=\"vr-verdict\">{verdict}</span>" if verdict else "")
            + f"</summary><div class=\"prose\">{fold(qualify(html, sid))}</div></details>")

    n = sum(len(v) for v in groups.values())
    body.append("<h1>Verification</h1>")
    body.append(f"<p class=\"lede\">{INTRO}</p>")
    if not n:
        body.append("<p class=\"muted\">No verification report yet.</p>")
        return layout.page("Verification", "\n".join(body), active="verification", head_extra=CSS)
    body.append("<section id=\"summary\"><div class=\"vr-summary\">"
                "<div><h3>What is checked</h3><p>The scripts behind the computer checks of the reports, "
                "the fidelity of Lean theorems to the reports they formalise, each survey row proved in "
                "Lean, the formalisations of the survey's papers, and the bookkeeping that ties the "
                "survey data to the generated obligations.</p></div>"
                "<div><h3>How</h3><p>Each report was written by a reviewing agent working read-only, with "
                "small re-runs; the main session re-ran the cited checks before accepting it. Lean "
                "itself checks every proof: the library builds with no <code>sorry</code>.</p></div>"
                "<div><h3>The verdicts</h3><p>No bug that changes a published result was found in the "
                "searches; the Lean theorem reviewed for fidelity is faithful. The audit of the paper "
                "formalisations found many of them overstated or in the wrong model; the verdict of "
                "each report is under its title below.</p></div></div></section>")
    body.append(f"<section id=\"reports\"><header><h2>Contents</h2></header>"
                f"<p class=\"muted\">{n} reports, {total_words:,} words in all, in {sum(1 for v in groups.values() if v)} "
                "groups. Each report is folded: open it to read it in full; long listings and tables "
                "inside it are folded again.</p>"
                "<nav class=\"toc\" aria-label=\"Groups\">"
                + "".join(f"<a href=\"#g-{k}\">{t} ({len(groups[k])})</a>" for k, t, *_ in GROUPS if groups[k])
                + "</nav><div class=\"vr-tools\"><button type=\"button\" class=\"btn\" data-fold=\"open\">"
                "Open every report</button><button type=\"button\" class=\"btn\" data-fold=\"close\">"
                "Close every report</button></div></section>")
    for k, t, what, _ in GROUPS:
        if not groups[k]:
            continue
        body.append(f"<section class=\"vr-group\" id=\"g-{k}\"><header><h2>{t}</h2>"
                    + (f"<p>{what}</p>" if what else "") + "</header>"
                    + "".join(groups[k]) + "</section>")
    body.append(JS)
    return layout.page("Verification", "\n".join(body), active="verification", head_extra=CSS)


def main():
    page = build()
    with open(OUT, "w", encoding="utf-8") as f:
        f.write(page)
    n = len(reports())
    print("wrote", os.path.relpath(OUT, HERE), f"({n} report{'s' if n != 1 else ''})")


if __name__ == "__main__":
    main()
