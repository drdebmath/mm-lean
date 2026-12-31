#!/usr/bin/env python3
"""Build the pages of the Lean formalisations: one page per file, and an index of them.

Every top-level file of `MobilityMatters/Theorems` that `MobilityMatters.lean` imports gets a page `lean-<File>.html` with

* the module docstring (the first `/-! ... -/` block) rendered as Markdown,
* every `theorem`, `def` and `structure` that carries a docstring `/-- ... -/`, with the
  docstring rendered as Markdown and the statement highlighted as Lean code,
* a link to the report the file formalises, when a docstring mentions `proof/<slug>.md`
  and the report `report-<slug>.html` exists,
* a link to the line of the source file the declaration is on, in the header of the
  declaration itself.

The page starts with the section "Report and Lean, side by side": the main result of the file
(its last theorem) and every theorem whose docstring names a numbered statement of the report,
each as a row of two columns, the report's statement on the left and the Lean statement on the
right.  The pairs are found by `leanpairs.py`; where the docstring names no statement of the
report, the left column is the docstring, labelled "Lean docstring", and nothing is matched by
guessing.  Then one panel of syntax explanations for the whole page ("How to read the Lean on
this page"), instead of repeating the same panel under every declaration.

The index `lean.html` has one row per formalisation: the file, the report, the main
theorem (the last theorem of the file) and the number of theorems.  New files are picked
up automatically: the list of files is read from the directory every time.

Output: site/lean.html and site/lean-<File>.html.

    cd site && python3 build_lean.py
"""
import glob
import hashlib
import html
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(HERE)

sys.path.insert(0, HERE)

import md  # noqa: E402
from sitelib import highlight, mdi  # noqa: E402
# the parsing of the Lean files is in leanindex.py since 24 Nov 2026; re-exported here
from leanindex import (THEOREMS, KINDS, BADGES, DECL_RE, NAME_RE, REPORT_RE, comments,  # noqa: E402,F401
                       statement, Decl, Module, GITHUB, DECLS_TSV, NS_RE, repo_path, github_url,
                       module_name, namespace_at, library_decls, full_name, graph_url,
                       report_title, imported, FORMALIZATION_PAGES, modules)
from lean_syntax import CSS as SYNTAX_CSS, notes  # noqa: E402
import leanpairs  # noqa: E402

# The bits of CSS that the pages of this builder need on top of the shared stylesheet:
# the badges and the line link in a declaration header, and the title of a callout.
PAGE_CSS = """
h3 .badge{font-family:var(--sans)}
a.gh code{color:var(--accent)}
h3 .decl-meta{font-family:var(--sans);font-size:.78rem;font-weight:400;letter-spacing:0}
.callout>.callout-title{font:var(--label);color:var(--muted)}
.callout pre.lean{margin:0}
.callout ul{margin:0}
/* ---- Report and Lean, side by side (side_by_side) ---- */
.rl{margin:26px 0 30px}
.rl>h2{margin:0 0 6px}
.rl-intro{margin:0 0 14px;font-size:.92rem;color:var(--fg-soft);max-width:var(--prose)}
.rl-row{border:1px solid var(--line);background:var(--bg-elev);margin:0 0 14px;min-width:0;max-width:100%;border-radius:var(--radius)}
.rl-cols{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1fr);min-width:0;max-width:100%}
.rl-cols>div{padding:12px 16px;min-width:0}
.rl-cols>div+div{border-left:1px solid var(--line)}
@media (max-width:860px){.rl-cols{grid-template-columns:minmax(0,1fr)}
  .rl-cols>div+div{border-left:0;border-top:1px solid var(--line)}}
.rl-lab{font:var(--label);color:var(--muted);margin:0 0 6px;display:flex;gap:4px 10px;flex-wrap:wrap;align-items:baseline;overflow-wrap:anywhere}
.rl-lab .k{color:var(--accent)}
.rl-lab a{text-transform:none;letter-spacing:0;font-weight:400;font-size:.78rem}
.rl-lab code{text-transform:none;letter-spacing:0;font-size:.8rem}
.rl-text{font-size:.94rem;line-height:1.55;overflow-wrap:anywhere;max-width:100%}
.rl-text>:first-child{margin-top:0}
.rl-text>:last-child{margin-bottom:0}
.rl-text p,.rl-text li{font-size:inherit}
.rl-text blockquote{margin:0;padding:0;border:0;background:none;color:inherit;font-style:normal}
.rl-text+.rl-lab{margin-top:14px;padding-top:12px;border-top:1px dashed var(--line)}
.rl-text .math,.rl-text mjx-container[display="true"]{overflow-x:auto;overflow-y:hidden;max-width:100%}
.rl-text mjx-container{max-width:100%}
.rl-text .table-wrap{max-width:100%;overflow-x:auto}
.rl-text table{font-size:.82rem}
.rl-cols pre.lean{margin:0;padding:10px 12px;font-size:12px;line-height:1.5;white-space:pre-wrap;overflow-wrap:anywhere;max-width:100%}
.rl-cols pre.lean code{white-space:inherit}
.rl-note{margin:8px 0 0;font-size:.84rem;color:var(--muted);overflow-wrap:anywhere}
.rl-more{margin:6px 0 0}
.rl-more summary{cursor:pointer;font-size:.8rem;color:var(--accent)}
.rl-more .rl-text{margin-top:6px;font-size:.88rem}
.rl-foot{display:flex;flex-wrap:wrap;gap:6px 14px;align-items:center;padding:8px 16px;border-top:1px solid var(--line);font-size:.84rem;background:var(--bg);overflow-wrap:anywhere;min-width:0}
.rl-foot>*{min-width:0}
.rl-foot .st{font:var(--label);padding:2px 8px;border-radius:var(--radius-sm);border:1px solid currentColor}
.rl-foot .st-whole{color:var(--tight)}
.rl-foot .st-part{color:var(--near)}
.rl-foot .st-doc,.rl-foot .st-main{color:var(--muted)}
.rl-foot .why{color:var(--muted)}
"""


def report_link(slug, title, href=None):
    """The link to a report by its title; a title with maths in it is typeset by KaTeX."""
    return f'<a href="{esc(href or f"report-{slug}.html")}">{mdi(title)}</a>'


# ---------------------------------------------------------------- the pages

def esc(s):
    return html.escape(str(s), quote=False)


LIST_RE = re.compile(r"^(\s*)([-*+]|\d+[.)])\s+")


def prepare(text):
    """The Markdown, with the lists separated from the paragraphs above them.

    `md` reads a block of consecutive lines as one paragraph, so a list that follows a
    paragraph without a blank line in between would be swallowed by it.
    """
    out, prev = [], ""
    for line in text.split("\n"):
        if out and line.strip() and LIST_RE.match(line) and not LIST_RE.match(prev) and prev.strip():
            out.append("")
        out.append(line)
        prev = line
    return "\n".join(out)


def anchor(s):
    return re.sub(r"[^a-z0-9]+", "-", s.lower()).strip("-")


def md_html(text):
    """The Markdown as HTML (without its own title)."""
    _, out = md.convert(prepare(text))
    return out


def first_paragraph(text):
    """The first paragraph of a Markdown text."""
    for chunk in re.split(r"\n\s*\n", text.strip()):
        if chunk.strip():
            return chunk.strip()
    return ""


def link_reports(out, text):
    """The mentions of `proof/<slug>.md` in the HTML become links to the report."""
    for slug in REPORT_RE.findall(text):
        slug = slug.rstrip(".")
        if os.path.exists(os.path.join(HERE, f"report-{slug}.html")):
            out = out.replace(f"<code>proof/{slug}.md</code>",
                              f'<a href="report-{slug}.html"><code>proof/{slug}.md</code></a>')
    return out


def entry_ref(module, decl):
    """The place of a declaration on the page of its module: its entry (`#decl-…`) when it has
    one, that is when it carries a docstring, and its line in the source page otherwise."""
    if decl in module.shown_decls:
        return f"lean-{module.stem}.html#{decl.anchor}"
    return f"lean-source-{module.stem}.html#L{decl.line}"


def source_link(module, line):
    """The link to a line of the source file."""
    return (f'<a href="lean-source-{esc(module.stem)}.html#L{line}">'
            f"line {line}</a>")


def name_link(module, decl):
    """The name of a declaration, linked to its line on GitHub."""
    return (f'<a class="gh" href="{esc(module.github(decl))}" title="{esc(module.repo)}, line '
            f'{decl.line}, on GitHub"><code>{esc(decl.name)}</code></a>')


def graph_link(module, decl, label="graph"):
    """The link to a declaration on the dependency graph, or "" when its full name is unknown."""
    full = module.full_name(decl)
    if not full:
        return ""
    return (f'<a href="{esc(graph_url(full))}" title="{esc(full)} on the dependency graph">'
            f"{label}</a>")


def decl_meta(module, decl, entry=False):
    """The links after a declaration's name: its entry, its line in the source page, the graph."""
    bits = []
    if entry:
        bits.append(f'<a href="{esc(entry_ref(module, decl))}">entry</a>')
    bits.append(source_link(module, decl.line))
    g = graph_link(module, decl)
    if g:
        bits.append(g)
    return " · ".join(bits)


# ---------------------------------------------------------------- the syntax panel

# The notes of `lean_syntax`, one topic each: the notes that talk about the same piece
# of syntax are merged, so that the panel of a page has one entry per topic.
NOTE_TOPICS = (
    (r"^Why is there a space between a function", "application"),
    (r"^What does \.1 or \.2 mean", "projection"),
    (r"^What does the dot in", "dot-notation"),
    (r"^Why do some names contain dots", "names"),
    (r"^What does the colon in", "colon"),
    (r"^Why three kinds of brackets", "brackets"),
    (r"^What does <code>[^<]*''", "image"),
    (r"^What does <code>fun ", "lambda"),
    (r"^What does <code>[^<]*(?:[≤≥]|<|&lt;|&gt;|>)", "bounded-quantifier"),
    (r"^What does <code>[^<]*[∀∃]", "quantifier"),
    (r"^What does <code>a &lt;", "tactic-sequence"),
    (r"^What does <code>rcases", "rcases"),
    (r"^What does <code>fin_cases", "fin-cases"),
    (r"^What does <code>simp ", "simp"),
    (r"^What are the angle brackets", "angle-brackets"),
    (r"^What are <code>macro", "macro"),
    (r"^Why <code>:=", "definition"),
    (r"^What is the dot <code>", "placeholder"),
    (r"^What does <code>↑", "conversion"),
    (r"^Why the <code>@", "at-sign"),
    (r"^What do lines starting with <code>#", "commands"),
    (r"^What is <code>Type\*", "type-star"),
    (r"^What is <code>\.\{u_1\}", "universe"),
    (r"^What is <code>\?_", "hole"),
    (r"^What is <code>!\[", "list-literal"),
    (r"^What is <code>Finset\.univ", "finset-univ"),
    (r"^What is <code>\{0\}", "finset-literal"),
    (r"^What does a lone <code>_", "underscore"),
)

CODE_SPAN_RE = re.compile(r"<code>.*?</code>")


def note_topic(title):
    """The topic of a note about the syntax, so that the same topic is one note."""
    for pattern, topic in NOTE_TOPICS:
        if re.match(pattern, title):
            return topic
    return CODE_SPAN_RE.sub("…", title)


def syntax_panel(module):
    """The one panel of syntax explanations of the page.

    Every declaration of the file used to carry its own panel, which repeated the same
    explanations again and again; the panel is now the union of the notes of the page,
    one entry per topic.
    """
    topics = {}
    for decl in module.shown_decls:
        for title, body in notes(decl.code):
            topics.setdefault(note_topic(title), (title, body))
    if not topics:
        return ""
    inner = "".join(f"<div><b>{title}</b>{body}</div>" for title, body in topics.values())
    return ('<details class="why"><summary><span class="q" aria-hidden="true">?</span>'
            "How to read the Lean on this page</summary>"
            f'<div class="whybox">{inner}</div></details>')


# ---------------------------------------------------------------- the declarations

def decl_html(decl, module):
    """The section of the page for one declaration."""
    cls, label = BADGES.get(decl.kind, ("", decl.kind))
    badge = f'<span class="badge {cls}">{esc(label)}</span>' if cls else \
        f'<span class="badge">{esc(label)}</span>'
    bits = [f'<section id="{decl.anchor}" class="decl">',
            "<header><h3>",
            badge,
            f" {name_link(module, decl)}",
            f' <span class="decl-meta muted">· {decl_meta(module, decl)}</span>',
            "</h3></header>"]
    if decl.doc:
        bits.append(f'<div class="prose">{link_reports(md_html(decl.doc), decl.doc)}</div>')
    bits.append(f'<pre class="lean"><code>{highlight(decl.code)}</code></pre>')
    links = []
    for slug, title in module.slugs(decl.doc):
        links.append(report_link(slug, title))
    if links:
        bits.append(f'<p class="muted">{" · ".join(links)}</p>')
    bits.append("</section>")
    return "".join(bits)


# ---------------------------------------------------------------- report and Lean, side by side

# The docstrings carry a few notes of the project's task queue; they are not shown in this section.
PROCESS_RE = (
    (re.compile(r"\s*\([^()]*\b[Hh]ub\s+task[^()]*\)"), ""),
    (re.compile(r"\bby\s+[Hh]ub\s+task\s+\d+\b"), "by a later review"),
    (re.compile(r",?\s*\b[Hh]ub\s+task\s+\d+(?:,\s+from\s+#\d+)?"), ""),
    (re.compile(r"\s*\(#\d+[^)]*\)"), ""),
)


def public(text):
    """A docstring without the references to the task queue."""
    for rx, by in PROCESS_RE:
        text = rx.sub(by, text)
    return text


WHOLE_TAIL_RE = re.compile(
    r"^(?:\s*\([^()]*\))?(?:\s+of\s+(?:the report|`proof/[A-Za-z0-9._-]+\.md`|the [a-z-]+ report))?"
    r"(?:\s*\([^()]*\))?\s*[.:]?$")


def names_whole(decl):
    """True when the heading of the docstring is the report's statement and nothing else
    ("**Theorem A.**", "**Theorem B of the report (the dichotomy).**"); False when it qualifies
    it ("Lemma 1, interior case", "The window (Lemma 6)", "Theorem A, in the form proved here")."""
    bold, _ = leanpairs._lead(decl.doc)
    m = leanpairs.LEAD_START_RE.match(bold)
    return bool(m) and len(leanpairs._keys_of(m)) == 1 and bool(WHOLE_TAIL_RE.match(bold[m.end():]))


WHY = (
    (r"^no docstring$", "The theorem has no docstring."),
    (r"^the docstring names no numbered statement$",
     "Not paired: the docstring names no numbered statement of a report."),
    (r"^the file names no report$", "Not paired: the file names no report."),
    (r"^(.*) is in more than one report of the file$",
     r"Not paired: \1 is stated in more than one report of the file."),
    (r"^(.*) was not found in the report$",
     r"Not paired: \1 is not a separately numbered statement of the report."),
)


def why_text(why):
    for pattern, text in WHY:
        if re.match(pattern, why):
            return re.sub(pattern, text, why)
    return "Not paired."


def statement_html(st):
    """The left column of a pair: one statement of a report, as the report has it."""
    title = f" ({st.title})" if st.title else ""
    exists = os.path.exists(os.path.join(HERE, f"report-{st.slug}.html"))
    href = st.href() if exists else ""
    if exists and st.section:
        # the report pages have an anchor per `##` section; without it, the top of the page
        page = open(os.path.join(HERE, f"report-{st.slug}.html"), encoding="utf-8").read()
        if f'id="{st.section}"' not in page:
            href = f"report-{st.slug}.html"
    where = (report_link(st.slug, report_title(st.slug), href) if href
             else f"<span>{esc(st.slug)}</span>")
    out = [f'<p class="rl-lab"><span class="k">Report · {esc(st.name)}</span>'
           f"<span>{mdi(title.strip())}</span>{where}</p>" if title else
           f'<p class="rl-lab"><span class="k">Report · {esc(st.name)}</span>{where}</p>',
           f'<div class="rl-text">{md_html(st.text)}</div>']
    if st.truncated:
        more = f'<a href="{esc(href)}">in the report</a>' if href else "in the report"
        out.append(f'<p class="rl-note">The statement continues {more}.</p>')
    return "".join(out)


def pair_row(module, pairing, main=False):
    """One row of the section: the report's statement (or the docstring) and the Lean statement."""
    decl = pairing.decl
    doc = public(decl.doc)
    first = first_paragraph(doc)
    foot = []
    if pairing.paired:
        left = "".join(statement_html(st) for st in pairing.statements)
        heading = public(leanpairs.docstring_heading(decl.doc))
        said = (f'<p class="rl-note">The docstring calls it: {mdi(heading)}</p>' if heading else "")
        rest = doc[len(first):].strip() if doc.startswith(first) else doc
        body = first if len(first) > len(heading) + 12 else (first_paragraph(rest) or first)
        said += ('<details class="rl-more"><summary>What the docstring says</summary>'
                 f'<div class="rl-text">{link_reports(md_html(body), body)}</div></details>')
        if names_whole(decl) and len(pairing.statements) == 1:
            foot.append('<span class="st st-whole">Named by the docstring</span>')
        else:
            foot.append('<span class="st st-part">A part or a variant, by the docstring</span>')
    else:
        if first and len(first) < 160:             # a heading alone: the paragraph after it too
            more = first_paragraph(doc[doc.find(first) + len(first):])
            first = (first + "\n\n" + more) if more else first
        text = (f'<div class="rl-text">{link_reports(md_html(first), first)}</div>' if first
                else '<p class="rl-note">This theorem has no docstring.</p>')
        left = f'<p class="rl-lab"><span class="k">Lean docstring</span></p>{text}'
        said = ""
        foot.append('<span class="st st-doc">Docstring only</span>')
    if main:
        foot.append('<span class="st st-main">Main result</span>')
    links = []
    if decl in module.shown_decls:
        links.append(f'<a href="#{decl.anchor}">entry</a>')
    links.append(decl_meta(module, decl))
    links.append(f'<a href="{esc(module.github(decl))}">GitHub</a>')
    foot.append(f'<span>{" · ".join(links)}</span>')
    if not pairing.paired:
        foot.append(f'<span class="why">{esc(why_text(pairing.why))}</span>')
    return (f'<article class="rl-row" id="pair-{decl.anchor[5:]}"><div class="rl-cols">'
            f"<div>{left}</div>"
            f'<div><p class="rl-lab"><span class="k">Lean</span>{name_link(module, decl)}</p>'
            f'<pre class="lean"><code>{highlight(decl.code)}</code></pre>{said}</div>'
            f'</div><div class="rl-foot">{"".join(foot)}</div></article>')


def side_by_side_rows(module):
    """The rows of the section: (pairing, is the main result).  The main result of the file comes
    first, paired or not; then every other theorem that is paired with a statement of a report."""
    main = module.main_theorem
    if main is None:
        return []
    all_pairs = leanpairs.pairs(module)
    rows = [(p, True) for p in all_pairs if p.decl is main]
    rows += [(p, False) for p in all_pairs if p.paired and p.decl is not main]
    return rows


def side_by_side(module):
    """The section "Report and Lean, side by side" of the page of a file; "" without theorems."""
    rows = side_by_side_rows(module)
    if not rows:
        return ""
    paired = sum(1 for p, _ in rows if p.paired)
    if paired:
        intro = ("On the left, a statement of the report in the report's own words; on the right, "
                 "the Lean statement that the kernel checked (the signature, without the proof). "
                 "A theorem is paired with a statement of the report only when its docstring names "
                 "that statement by its number; nothing is matched by resemblance. The Lean theorem "
                 "may be the whole statement, one case of it, or a variant: the line under the Lean "
                 "statement gives the docstring's own words. A row labelled <i>Lean docstring</i> "
                 "has no such pairing, and shows the docstring instead.")
    else:
        intro = ("The main result of the file: on the right, the Lean statement that the kernel "
                 "checked (the signature, without the proof); on the left, its docstring. No "
                 "docstring of this file names a numbered statement of a report, so no statement "
                 "of a report is set next to the Lean: nothing is matched by resemblance.")
    return ('<section class="rl" id="side-by-side"><h2>Report and Lean, side by side</h2>'
            f'<p class="rl-intro">{intro}</p>'
            + "".join(pair_row(module, p, main) for p, main in rows) + "</section>")


def module_page(module):
    """The page of one Lean file."""
    title = module.title
    body = [f'<h1>{mdi(title)}</h1>',
            '<p class="lede">The Lean file '
            f'<a href="lean-source-{esc(module.stem)}.html"><code>{esc(module.file)}</code></a> '
            f'(<a href="{esc(module.github())}">on GitHub</a>), '
            'with its module docstring and every documented theorem, definition and structure. '
            'The statements are the ones Lean checks; the links point to the report the file '
            'formalises and to the line of the source the declaration is on.</p>']
    reports = module.reports()
    if reports:
        body.append('<p class="muted">Report: ' +
                    " · ".join(report_link(slug, t) for slug, t in reports) +
                    '</p>')
    body.append(f'<p class="muted"><a href="lean.html">All formalisations</a></p>')

    # the report next to the Lean (the main result of the file first), and the syntax of the Lean
    # on the page; the callout of `main_result` is the first row of the section since 25 Nov 2026
    body.append(side_by_side(module))
    body.append(syntax_panel(module))

    # the module docstring
    doc = module.module_doc
    if doc:
        _, html_doc = md.convert(prepare(doc))
        html_doc = re.sub(r"\A<h1>.*?</h1>", "", html_doc, count=1, flags=re.S)
        body.append(f'<div class="prose">{link_reports(html_doc, doc)}</div>')

    # the declarations, in the order of the file, with the section headers of the file
    seen = {t.lower() for _, t in md.sections(module.module_doc)}
    items = []
    for s, e, b in module.sections:
        head = b.strip()
        if head.startswith("## ") and head[3:].strip().lower() in seen:
            continue                                    # the module docstring has it
        items.append((s, "section", b))
    for d in module.decls:
        if d.kind in KINDS and d.doc:
            items.append((d.start, "decl", d))
    items.sort(key=lambda it: it[0])
    for _, what, payload in items:
        if what == "decl":
            body.append(decl_html(payload, module))
        else:
            head = payload.strip()
            if head.startswith("## "):
                # the heading of a `/-! ## ... -/` block: the Markdown in it is rendered
                body.append(f'<h2 id="{anchor(head[3:])}">{mdi(head[3:].strip())}</h2>')
            else:
                body.append(f'<div class="prose">{md_html(head)}</div>')

    return module.plain_title, "<div>" + "".join(body) + "</div>"


# The families of the index, in the order they are shown: (key, label, test on the file name).
FAMILIES = (
    ("ring", "Ring", lambda stem: stem.startswith(("Ring", "Crash"))),
    ("grid", "Grid", lambda stem: stem.startswith("Grid") and "Dispersion" not in stem),
    ("torus", "Torus", lambda stem: stem.startswith("Torus")),
    ("dispersion", "Dispersion", lambda stem: "Dispersion" in stem),
    ("exploration", "Graph exploration", lambda stem: stem.startswith(("Exploration", "Trees"))),
    ("mutual-visibility", "Mutual visibility", lambda stem: stem.startswith("MutualVisibility")),
    ("rendezvous", "Rendezvous", lambda stem: stem.startswith("Rendezvous")),
    ("survey", "Survey obligations", lambda stem: stem.startswith(("Obligations", "Proved"))),
)


def family_of(module):
    """The family of the index a file belongs to (from its file name)."""
    for key, label, test in FAMILIES:
        if test(module.stem):
            return key, label
    return "other", "Other files"


def first_sentence(text):
    """The first sentence of a Markdown paragraph (the whole paragraph if it has one sentence)."""
    text = " ".join(text.split())
    m = re.match(r"(.+?[.!?])(?=\s+[A-Z(*`$])", text)
    return m.group(1) if m and len(m.group(1)) >= 40 else text


INDEX_CSS = """
.lf-tools{padding:4px 0 10px;border-bottom:1px solid var(--line)}
.lf-tools .chips{width:100%}
.lf-group{margin:30px 0 0}
.lf-group>h2{display:flex;align-items:baseline;gap:10px;margin:0 0 4px}
.lf-group>h2 .n{font:400 .85rem var(--sans);color:var(--muted)}
.lf-problem{margin:14px 0 0}
.lf-problem>h3{font:var(--label);color:var(--muted);margin:0 0 6px}
.lf-problem>h3 a{color:inherit}
.lf-list{list-style:none;margin:0;padding:0;border-top:1px solid var(--line)}
.lf-entry{padding:10px 0;border-bottom:1px solid var(--line);display:grid;grid-template-columns:minmax(0,1fr);gap:3px}
.lf-entry .lf-head{display:flex;flex-wrap:wrap;align-items:baseline;gap:2px 10px}
.lf-entry .lf-head code{font-size:.92rem;overflow-wrap:anywhere}
.lf-entry a code,.lf-supporting a code{color:var(--accent)}
.lf-entry .lf-links{font-size:.8rem;color:var(--muted)}
.lf-entry .lf-stmt{margin:0;color:var(--fg-soft);font-size:.94rem;overflow-wrap:anywhere}
.lf-entry .lf-meta{margin:0;font-size:.82rem;color:var(--muted);overflow-wrap:anywhere}
.lf-entry details{font-size:.82rem;margin-top:2px}
.lf-entry details summary{cursor:pointer;color:var(--muted)}
.lf-entry details ul{list-style:none;margin:6px 0 0;padding:0;display:flex;flex-wrap:wrap;gap:4px 14px}
.lf-entry details code{font-size:.8rem}
.lf-empty{display:none;color:var(--muted)}
.lf-supporting code{overflow-wrap:anywhere}
"""

INDEX_JS = """<script>
(function(){
  var q=document.getElementById('lf-q'),chips=[].slice.call(document.querySelectorAll('.lf-tools .chip')),
      entries=[].slice.call(document.querySelectorAll('.lf-entry')),count=document.getElementById('lf-count'),
      empty=document.getElementById('lf-empty'),fam='';
  function apply(){
    var words=(q.value||'').toLowerCase().split(/\\s+/).filter(Boolean),n=0;
    entries.forEach(function(e){
      var t=e.getAttribute('data-text'),ok=(!fam||e.getAttribute('data-family')===fam)&&
        words.every(function(w){return t.indexOf(w)>=0;});
      e.hidden=!ok;if(ok)n++;
    });
    [].forEach.call(document.querySelectorAll('.lf-problem,.lf-group'),function(g){
      g.hidden=!g.querySelector('.lf-entry:not([hidden])');
    });
    count.textContent=n+' of '+entries.length+' files';
    empty.style.display=n?'none':'block';
  }
  chips.forEach(function(c){c.addEventListener('click',function(){
    var k=c.getAttribute('data-family');fam=(fam===k)?'':k;
    chips.forEach(function(d){d.setAttribute('aria-pressed',String(d.getAttribute('data-family')===fam||(!fam&&!d.getAttribute('data-family'))));});
    apply();
  });});
  q.addEventListener('input',apply);
  try{var h=decodeURIComponent(location.hash.slice(1));if(h.indexOf('q=')===0){q.value=h.slice(2);}}catch(e){}
  apply();
})();
</script>"""


def index_entry(m, family):
    """One file of the index: main theorem, statement, file, report, and its other theorems."""
    main = m.main_theorem
    reports = m.reports()
    if main is not None:
        head = (f'<span class="badge proved">Theorem</span> {name_link(m, main)}'
                f'<span class="lf-links">{decl_meta(m, main, entry=True)}</span>')
        stmt = first_sentence(first_paragraph(main.doc)) if main.doc else ""
    else:
        head = f'<span class="badge">File</span> <a href="lean-{esc(m.stem)}.html"><code>{esc(m.stem)}</code></a>'
        stmt = ""
    stmt = stmt or m.title
    meta = [f'<a href="lean-{esc(m.stem)}.html"><code>{esc(m.file)}</code></a>',
            f'<a href="{esc(m.github())}">GitHub</a>',
            f'{len(m.theorems)} theorem{"" if len(m.theorems) == 1 else "s"}']
    if reports:
        meta.append("formalises " + " · ".join(
            f'<a href="report-{slug}.html">{mdi(t)}</a>' for slug, t in reports))
    others = [d for d in m.theorems if d is not main]
    more = ""
    if others:
        more = (f'<details><summary>The other {len(others)} theorem{"" if len(others) == 1 else "s"}'
                '</summary><ul>' + "".join(f"<li>{name_link(m, d)}</li>" for d in others)
                + "</ul></details>")
    text = " ".join([m.file, m.title, family[1]] + [d.name for d in m.theorems]
                    + [t for _, t in reports] + [s for s, _ in reports] + [stmt]).lower()
    text = re.sub(r"[`*$\\\\]", "", text)
    return (f'<li class="lf-entry" data-family="{family[0]}" data-text="{html.escape(text)}">'
            f'<div class="lf-head">{head}</div>'
            f'<p class="lf-stmt">{mdi(stmt)}</p>'
            f'<p class="lf-meta">{" · ".join(meta)}</p>{more}</li>')


def index_page(modules):
    """The page `lean.html`, the index of the formalisations, grouped by family and problem."""
    body = ["<h1>The Lean formalisations</h1>",
            '<p class="lede">The mathematical results of the reports are not only written out in '
            'Markdown: several of them are formalised in Lean and checked by the kernel. Each entry '
            'is one file: its main theorem (linked to its line on GitHub, with its entry on the '
            "file's page and its place on the dependency graph), the first sentence of what it "
            'states, the file, and the report it formalises. The entries are grouped by family and, '
            'inside a family, by the report they formalise.</p>']
    n_paired = n_whole = n_files = n_docs = 0
    for m in modules:
        rows = side_by_side_rows(m)
        got = [p for p, _ in rows if p.paired]
        n_paired += len(got)
        n_whole += sum(1 for p in got if names_whole(p.decl) and len(p.statements) == 1)
        n_files += bool(got)
        n_docs += sum(1 for p, _ in rows if not p.paired)
    body.append('<p>The page of a file starts with the section <i>Report and Lean, side by side</i>: '
                "the statement of the report in the report's own words, next to the Lean statement "
                'that formalises it. A theorem is paired with a statement of a report only when its '
                f'docstring names that statement by its number: {n_paired} theorems in {n_files} '
                f'files are paired in this way ({n_whole} named as the statement itself, '
                f'{n_paired - n_whole} as a case, a step or a variant of it). Nothing is matched by '
                f'resemblance: where the main result of a file has no such pairing ({n_docs} files), '
                'the section shows the docstring of the theorem instead, labelled <i>Lean '
                'docstring</i>, and no statement of a report.</p>')

    groups = {}
    for m in modules:
        fam = family_of(m)
        reports = m.reports()
        problem = reports[0] if reports else ("", "Files without a report")
        groups.setdefault(fam, {}).setdefault(problem, []).append(m)
    order = [(k, l) for k, l, _ in FAMILIES] + [("other", "Other files")]
    fams = [f for f in order if f in groups]

    chips = ['<button type="button" class="chip" data-family="" aria-pressed="true">All '
             f'<span class="n">{len(modules)}</span></button>']
    for key, label in fams:
        n = sum(len(v) for v in groups[(key, label)].values())
        chips.append(f'<button type="button" class="chip" data-family="{key}" aria-pressed="false">'
                     f'{esc(label)} <span class="n">{n}</span></button>')
    body.append('<div class="filters lf-tools" role="search">'
                '<input type="search" id="lf-q" placeholder="Filter theorems, files, reports" '
                'aria-label="Filter the formalisations" autocomplete="off">'
                f'<span class="filter-count" id="lf-count" aria-live="polite">{len(modules)} files</span>'
                f'<div class="chips" role="group" aria-label="Family">{"".join(chips)}</div></div>')

    for key, label in fams:
        probs = groups[(key, label)]
        n = sum(len(v) for v in probs.values())
        body.append(f'<section class="lf-group" id="family-{key}"><h2>{esc(label)}'
                    f'<span class="n">{n} file{"" if n == 1 else "s"}</span></h2>')
        # the problems with a report first, the files without one last
        for (slug, title), mods in sorted(probs.items(), key=lambda kv: kv[0][0] == ""):
            head = (f'<a href="report-{slug}.html">{mdi(title)}</a>' if slug else esc(title))
            body.append(f'<div class="lf-problem"><h3>{head}</h3><ul class="lf-list">'
                        + "".join(index_entry(m, (key, label)) for m in mods) + "</ul></div>")
        body.append("</section>")
    body.append('<p class="lf-empty" id="lf-empty">No file matches the filter.</p>')

    others = [p for p in sorted(glob.glob(os.path.join(THEOREMS, "**", "*.lean"), recursive=True))
              if os.path.dirname(p) != THEOREMS]
    if others:
        body.append('<p class="muted lf-supporting">Supporting files, which have no page of their own: ' +
                    ", ".join(f'<a href="{esc(github_url(o))}"><code>{esc(os.path.basename(o))}</code></a>'
                              for o in others) + '.</p>')
    body.append(INDEX_JS)
    return "Lean", "".join(body)


def build(outdir=HERE):
    """Write the pages; returns the list of the files written."""
    import layout
    mods = modules()
    written = []
    head_extra = f"<style>{SYNTAX_CSS}{PAGE_CSS}</style>"
    library_decls([module_name(m.path) for m in mods])        # read decls.tsv once
    # A page is rendered again only when its Lean file, decls.tsv (read once, above) or a report
    # page it links to changed (pagecache.py).
    import pagecache
    cache = pagecache.PageCache("build_lean" if outdir == HERE else "build_lean-" + pagecache.sha(outdir)[:8],
                                shared=pagecache.files_digest([DECLS_TSV]))

    def module_html(m):
        title, body = module_page(m)
        return layout.page(title, body, head_extra=head_extra, active="lean")

    def source_html(m):
        relative = os.path.relpath(m.path, LEAN).replace(os.sep, "/")
        source = "\n".join(f'<span id="L{i}"><a href="#L{i}">{i:4}</a> {html.escape(line)}</span>'
                           for i, line in enumerate(m.text.splitlines(), 1))
        source_body = (f'<p><a href="lean-{esc(m.stem)}.html">Formalization</a> · '
                       f'<code>{esc(relative)}</code></p><pre class="lean">{source}</pre>')
        return layout.page("Source: " + m.file, source_body, head_extra=head_extra, active="lean")

    for m in mods:
        key = [os.path.relpath(m.path, LEAN), m.text]
        path = os.path.join(outdir, f"lean-{m.stem}.html")
        cache.page(path, ["module"] + key, lambda: module_html(m))
        written.append(os.path.basename(path))
        path = os.path.join(outdir, f"lean-source-{m.stem}.html")
        cache.page(path, ["source"] + key, lambda: source_html(m))
        written.append(os.path.basename(path))
    cache.save()
    title, body = index_page(mods)
    html_page = layout.page(title, body, head_extra=f"<style>{SYNTAX_CSS}{PAGE_CSS}{INDEX_CSS}</style>",
                            active="lean")
    path = os.path.join(outdir, "lean.html")
    with open(path, "w", encoding="utf-8") as f:
        f.write(html_page)
    written.append("lean.html")
    return written


def main():
    written = build()
    for name in written:
        print("wrote", os.path.join(HERE, name))


if __name__ == "__main__":
    main()
