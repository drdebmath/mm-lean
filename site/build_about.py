"""The two "about" pages: how to cite the library (``cite.html``) and who made it
(``acknowledgements.html``).

The citation is read from ``CITATION.cff`` at the root of the repository, so the file, the
website and the BibTeX entry agree.  The contributors are counted from the accepted hub tasks in
``results_src/accepted.json``.
"""
from __future__ import annotations

import collections
import html
import json
import re
from pathlib import Path

import layout

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

SURVEY = {
    "authors": ["Debasish Pattanayak"],
    "title": "Mobility Matters: A Living Survey of Open Problems on Autonomous Agents, Robots and Particles",
    "year": "2026",
    "url": "https://debasishpattanayak.com/mobility-matters/",
}
CC_BY = "https://creativecommons.org/licenses/by/4.0/"
MIT = "https://opensource.org/license/mit"

#: Hub user names as they are shown (first names; the hub records no more).
DISPLAY = {"deepak": "Deepak", "harsh": "Harsh", "tirthankar": "Tirthankar", "shiva": "Shiva",
           "niketan": "Niketan", "jay": "Jay", "samarth": "Samarth", "aryavrat": "Aryavrat"}
AUTHOR_HANDLE = "debasish"


def cff() -> dict:
    """The few fields of ``CITATION.cff`` the site uses (top level only, no YAML parser)."""
    text = (ROOT / "CITATION.cff").read_text()
    top = text.split("\nreferences:")[0]
    get = lambda k: (re.search(rf'^{k}:\s*"?(.*?)"?\s*$', top, re.M) or [None, ""])[1]
    fam = re.findall(r"family-names:\s*(.+)", top)
    giv = re.findall(r"given-names:\s*(.+)", top)
    return {"title": get("title"), "version": get("version"), "year": get("date-released")[:4],
            "url": get("url"), "repo": get("repository-code"), "license": get("license"),
            "authors": [f"{g.strip()} {f.strip()}" for g, f in zip(giv, fam)]}


def cite_text(c: dict) -> str:
    return (f"{', '.join(c['authors'])}. {c['title']}. "
            f"{'Version ' + c['version'] + ', ' if c.get('version') else ''}{c['year']}. {c['url']}")


def bibtex(c: dict, key: str, kind: str = "software") -> str:
    lines = [f"@{kind}{{{key},", f"  author = {{{' and '.join(c['authors'])}}},",
             f"  title  = {{{c['title']}}},", f"  year   = {{{c['year']}}},"]
    if c.get("version"):
        lines.append(f"  version = {{{c['version']}}},")
    lines.append(f"  url    = {{{c['url']}}},")
    if c.get("repo"):
        lines.append(f"  note   = {{Source: {c['repo']}}},")
    return "\n".join(lines) + "\n}"


CSS = """<style>
.about .citebox{margin:18px 0 26px;padding:16px 18px;border:1px solid var(--line);background:var(--bg-elev);border-radius:var(--radius)}
.about .citebox p.citetext{margin:0 0 12px}
.about .citebox pre{margin:0 0 10px;white-space:pre-wrap;overflow-wrap:anywhere}
.about .citebox button{font:inherit;font-size:.86rem;padding:4px 12px;border:1px solid var(--line-strong);background:transparent;color:inherit;border-radius:var(--radius-sm);cursor:pointer}
.about .eyebrow{margin:0 0 6px}
.about table{border-collapse:collapse;margin:10px 0 18px}
.about th,.about td{text-align:left;padding:6px 14px 6px 0;border-bottom:1px solid var(--line);vertical-align:top}
.about td.num{text-align:right;font-variant-numeric:tabular-nums}
</style>
<script>document.addEventListener('click',function(e){var b=e.target.closest&&e.target.closest('[data-copy]');if(!b)return;var t=document.getElementById(b.getAttribute('data-copy'));if(t&&navigator.clipboard)navigator.clipboard.writeText(t.textContent).then(function(){b.textContent='Copied';});});</script>"""


def citebox(c: dict, key: str, kind: str, ident: str) -> str:
    return (f'<div class="citebox"><p class="eyebrow">Cite this as</p>'
            f'<p class="citetext">{html.escape(cite_text(c))}</p>'
            f'<p class="eyebrow">BibTeX</p><pre id="{ident}">{html.escape(bibtex(c, key, kind))}</pre>'
            f'<button type="button" data-copy="{ident}">Copy BibTeX</button></div>')


def cite_page() -> str:
    c = cff()
    s = dict(SURVEY, version="", repo="")
    body = f"""<nav class="crumbs"><a href="index.html">Home</a><span>/</span><span>Cite</span></nav>
<header><div class="eyebrow">Mobility Matters · about</div><h1>How to cite</h1>
<p class="lede">Cite the library as a whole when you use its Lean statements, proofs or reports.
For a result of the survey, cite the paper the survey gives for it; for the survey itself, cite
<em>Mobility Matters</em>.</p></header>
<div class="prose about">
<h2>This library</h2>
{citebox(c, "Pattanayak2026MMLean", "software", "bib-lean")}
<p>The same entry is in <a href="{c['repo']}/blob/main/CITATION.cff"><code>CITATION.cff</code></a>,
which GitHub shows as "Cite this repository". The version is the date of the snapshot; to cite a
fixed state, add the commit hash.</p>
<h2>The survey it formalises</h2>
{citebox(s, "Pattanayak2026MobilityMatters", "misc", "bib-survey")}
<h2 id="licence">Licence</h2>
<ul>
<li><b>Code</b> (the Lean files, the scripts and the site's Python builders):
<a href="{MIT}">MIT licence</a>, see <a href="{c['repo']}/blob/main/LICENSE"><code>LICENSE</code></a>.</li>
<li><b>Text</b> (the research reports, referee reports, explainers and the text of this site):
<a href="{CC_BY}">CC BY 4.0</a>, see
<a href="{c['repo']}/blob/main/LICENSE-CONTENT.md"><code>LICENSE-CONTENT.md</code></a>. You may share
and adapt it with credit.</li>
<li>Definitions and statements taken from the survey are under the survey's own CC BY 4.0
licence; quotations from papers remain their authors' and are used for scholarly commentary.</li>
</ul>
<p>Who did the work is on the <a href="acknowledgements.html">acknowledgements page</a>.</p>
</div>"""
    return layout.page("How to cite", body, head_extra=CSS)


def contributors() -> list[tuple[str, str, int, list[str]]]:
    try:
        rows = json.loads((HERE / "results_src" / "accepted.json").read_text())
    except (OSError, ValueError):
        rows = []
    count = collections.Counter()
    fams = collections.defaultdict(collections.Counter)
    for r in rows:
        who = (r.get("contributor") or "").strip()
        if not who or who == AUTHOR_HANDLE:
            continue
        count[who] += 1
        if r.get("family"):
            fams[who][r["family"]] += 1
    full = contributor_names()
    return [(full.get(w, {}).get("name") or DISPLAY.get(w, w.capitalize()),
             full.get(w, {}).get("affiliation", ""), n, [f for f, _ in fams[w].most_common(4)])
            for w, n in count.most_common()]


def contributor_names() -> dict:
    """`site/contributors.json`, if present: hub handle -> {"name": ..., "affiliation": ...}.
    Without it a contributor is shown by the name registered on the hub."""
    try:
        return json.loads((HERE / "contributors.json").read_text())
    except (OSError, ValueError):
        return {}


def acknowledgements_page() -> str:
    c = cff()
    people = contributors()
    total = sum(n for _, _, n, _ in people)
    with_aff = any(aff for _, aff, _, _ in people)
    rows = "".join(
        f'<tr><td>{html.escape(name)}</td>'
        + (f'<td>{html.escape(aff) or "—"}</td>' if with_aff else "")
        + f'<td class="num">{n}</td>'
        f'<td>{", ".join(f"<code>{html.escape(f)}</code>" for f in fam) or "—"}</td></tr>'
        for name, aff, n, fam in people)
    aff_head = "<th>Affiliation</th>" if with_aff else ""
    names_note = ("" if contributor_names() else " Names are as registered on the hub.")
    body = f"""<nav class="crumbs"><a href="index.html">Home</a><span>/</span><span>Acknowledgements</span></nav>
<header><div class="eyebrow">Mobility Matters · about</div><h1>Acknowledgements</h1>
<p class="lede">The people and tools behind the library: its author, the people who
contributed AI tokens to it, the authors of the papers it formalises, and the Lean and
Mathlib projects it is built on.</p></header>
<div class="prose about">
<h2>Author</h2>
<p>{html.escape(", ".join(c["authors"]))} designed the formalisation, set and accepted the tasks,
and wrote the survey <a href="{SURVEY["url"]}"><em>Mobility Matters</em></a> that it formalises.</p>
<h2>Token contributors</h2>
<p>These people contributed tokens: each ran their own AI agent on tasks from the group's
task hub. {total} of those tasks were accepted: each was built by Lean and accepted by the
author before it entered the library.{names_note}</p>
<table><thead><tr><th>Token contributor</th>{aff_head}<th>Accepted tasks run with their tokens</th><th>Main problem families</th></tr></thead>
<tbody>{rows}</tbody></table>
<h2>AI use</h2>
<p>Most of the Lean code and many of the reports were written by AI agents under the author's
direction: Claude (Anthropic) and Codex (OpenAI), and, through opencode, other models. A result
counts as <em>proved</em> only when the Lean kernel checks it, and each research report has a
separate referee report.</p>
<h2>The papers</h2>
<p>The library states the results of the papers the survey cites, and some of their own models.
Credit for every result belongs to the authors of the paper it is cited from; the
<a href="false-results.html">refutations</a> concern statements as printed, not the value of
the papers.</p>
<h2>Software</h2>
<p>Built on <a href="https://lean-lang.org/">Lean 4</a> and
<a href="https://github.com/leanprover-community/mathlib4">Mathlib</a>; the site uses
<a href="https://katex.org/">KaTeX</a> for formulas.</p>
<p>To cite the library, see <a href="cite.html">How to cite</a>.</p>
</div>"""
    return layout.page("Acknowledgements", body, head_extra=CSS)


def main() -> None:
    (HERE / "cite.html").write_text(cite_page())
    (HERE / "acknowledgements.html").write_text(acknowledgements_page())
    print("cite.html, acknowledgements.html")


if __name__ == "__main__":
    main()
