#!/usr/bin/env python3
"""Build library.html: the design of the Lean library and the plan that makes it compact.

It renders, from the repository, the redesign audit (docs/library-redesign.md), the compaction
queue (scratch/compaction-queue.md, when present), the proposals that wait for a decision
(docs/proposal-*.md) and the instructions of the formalisation session (OPENCODE.md).

    python3 Lean/site/build_library.py
"""
import glob
import os
import re

import layout
import md
from sitelib import LEAN, esc, mdi

HERE = os.path.dirname(os.path.abspath(__file__))

SOURCES = [
    ("design", "The design and the migration plan", "docs/library-redesign.md"),
    ("queue", "Where the migration stands", "scratch/compaction-queue.md"),
    ("brief", "The instructions of the formalisation session", "OPENCODE.md"),
]


#: Code blocks longer than this many lines, and tables with more rows, are folded.
FOLD_LINES = 15


def fold(html):
    """Fold the long code listings and tables into <details>."""
    def code(m):
        n = m.group(0).count("\n") + 1
        return m.group(0) if n <= FOLD_LINES else (
            f"<details class=\"lf\"><summary>Show the listing ({n} lines)</summary>{m.group(0)}</details>")

    def table(m):
        n = m.group(0).count("<tr>") - 1
        return m.group(0) if n <= FOLD_LINES else (
            f"<details class=\"lf\"><summary>Show the table ({n} rows)</summary>{m.group(0)}</details>")
    html = re.sub(r"<pre>.*?</pre>", code, html, flags=re.S)
    return re.sub(r"<div class=\"table-wrap\"><table>.*?</table></div>", table, html, flags=re.S)


def subsections(html, key):
    """The `##` sections of a source as folded <details>, with ids unique across the page:
    (html, [(id, title)])."""
    toc = []

    def one(m):
        sid = f"{key}-{m.group(1)}"
        toc.append((sid, m.group(2)))
        return f"<details class=\"ls\" id=\"{sid}\"><summary><h3>{m.group(2)}</h3></summary><div class=\"prose\">"
    html = re.sub(r'<section id="([^"]+)"><header><h2>(.*?)</h2></header><div class="prose">', one, html)
    html = html.replace("</div></section>", "</div></details>")
    return html, toc


def section(key, heading, rel):
    """One source as a section of the page: (html, [(id, title)] of its folded sub-sections)."""
    path = os.path.join(LEAN, rel)
    if not os.path.isfile(path):
        return "", []
    with open(path, encoding="utf-8") as f:
        text = f.read()
    text = re.sub(r"\A#[^\n]*\n", "", text)          # the page supplies the heading
    _, body = md.convert(text)
    body, toc = subsections(fold(body), key)
    words = len(text.split())
    return (f"<section id=\"{key}\" class=\"lsrc\"><header><div class=\"eyebrow\">{esc(rel)} · {words:,} words</div>"
            f"<h2>{mdi(heading)}</h2></header><div class=\"prose\">{body}</div></section>"), toc


CSS = """<style>
.lb-toc{display:grid;grid-template-columns:repeat(auto-fill,minmax(min(320px,100%),1fr));gap:0 28px;margin:12px 0 8px}
.lb-toc>div{border-top:1px solid var(--line);padding:10px 0}
.lb-toc b a{text-decoration:none}
.lb-toc ul{list-style:none;margin:6px 0 0;padding:0;font-size:.88rem}
.lb-toc li{margin:2px 0}
.lsrc{margin-top:40px}
details.ls{border-bottom:1px solid var(--line);margin:0}
details.ls>summary{padding:10px 0;font-weight:400}
details.ls>summary h3{display:inline;font-size:1.05rem;margin:0}
details.ls>.prose{padding:0 0 18px}
details.lf{margin:.6rem 0 1rem}
details.lf>summary{font:500 .85rem/1.4 var(--sans);color:var(--accent)}
.lb-tools{display:flex;flex-wrap:wrap;gap:8px;margin:8px 0 0}
</style>"""

JS = """<script>
(function(){
function openTo(id){var el=id&&document.getElementById(id);if(!el)return;
for(var d=el;d;d=d.parentElement){if(d.tagName==='DETAILS')d.open=true;}el.scrollIntoView();}
function fromHash(){try{openTo(decodeURIComponent(location.hash.slice(1)));}catch(e){}}
window.addEventListener('hashchange',fromHash);if(location.hash)window.addEventListener('load',fromHash);
document.querySelectorAll('[data-fold]').forEach(function(b){b.addEventListener('click',function(){
var open=b.getAttribute('data-fold')==='open';document.querySelectorAll('details.ls').forEach(function(d){d.open=open;});});});
window.addEventListener('beforeprint',function(){document.querySelectorAll('details').forEach(function(d){d.open=true;});});
})();
</script>"""


def main():
    entries = [(k, h, r) for k, h, r in SOURCES]
    for path in sorted(glob.glob(os.path.join(LEAN, "docs", "proposal-*.md"))):
        rel = os.path.relpath(path, LEAN)
        key = os.path.basename(path)[:-3]
        with open(path, encoding="utf-8") as f:
            first = f.readline().lstrip("# ").strip()
        entries.append((key, "Waiting for a decision: " + first, rel))
    parts, toc = [], []
    for k, h, r in entries:
        html, sub = section(k, h, r)
        if html:
            parts.append(html)
            toc.append((k, h, sub))
    nav = "".join(
        f"<div><b><a href=\"#{k}\">{mdi(h)}</a></b>"
        + (("<ul>" + "".join(f"<li><a href=\"#{sid}\">{t}</a></li>" for sid, t in sub) + "</ul>") if sub else "")
        + "</div>" for k, h, sub in toc)
    body = ["<nav class=\"crumbs\"><a href=\"index.html\">Home</a><span>/</span>"
            "<span>Library</span></nav>",
            "<header><div class=\"eyebrow\">Mobility Matters · the Lean library</div>",
            "<h1>The library, and how it is being made compact</h1>",
            "<p class=\"lede\">Every assumption of the survey is to be defined once, in a common "
            "base, and every variant is a combination of those definitions. This page shows the "
            "audit of what is defined more than once, the target layout, the migration plan and "
            "where it stands, and the proposals that change meaning and wait for a decision.</p>",
            "<section id=\"contents\"><h2>Contents</h2>"
            "<p class=\"muted\">Each part below is folded: open it to read it, or open them all. Long "
            "listings and tables are folded again.</p>"
            f"<nav class=\"lb-toc\" aria-label=\"Contents\">{nav}</nav>"
            "<div class=\"lb-tools\"><button type=\"button\" class=\"btn\" data-fold=\"open\">Open every part"
            "</button><button type=\"button\" class=\"btn\" data-fold=\"close\">Close every part</button></div>"
            "</section></header>",
            *parts,
            "<p class=\"muted\"><a href=\"index.html\">← Home</a> · "
            "<a href=\"progress.html\">Progress</a></p>", JS]
    out = os.path.join(HERE, "library.html")
    with open(out, "w", encoding="utf-8") as f:
        f.write(layout.page("Library", "\n".join(body), active="library", head_extra=CSS))
    print("wrote", os.path.relpath(out, HERE))


if __name__ == "__main__":
    main()
