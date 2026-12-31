"""The survey's atlas (models, problems, glossary, assumption index), the Lean sources of the
library, and the page chrome of the assumption pages.

Moved out of `build_assumptions.py` on 24 Nov 2026, so that `build_examples.py` and the others read
it without importing a builder.  Loading it reads the survey data (`../MobilityMatters/data`) and
every Lean file under `MobilityMatters/`.
"""
import glob
import html
import json
import os
import re
import sys

from sitelib import HERE, LEAN, ATLAS, SURVEY, HUB, md, mdi, esc, highlight, problem_link  # noqa: F401

sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(LEAN, "scripts"))

import assumption_index  # noqa: E402
import catalogue  # noqa: E402
import layout  # noqa: E402
from lean_syntax import CSS as SYNTAX_CSS, syntax_box  # noqa: E402,F401
from representatives import axes_of, level0  # noqa: E402,F401

MODEL_ORDER = ["mobile-agents-on-graphs", "mobile-robots-in-the-plane", "programmable-matter",
               "search-in-geometric-domains"]


# ---------------------------------------------------------------- Lean source

class _Sources(dict):
    """The Lean sources, {path relative to Lean/: lines}.  A page that looks a file up, or walks
    them all, tells the page cache's trace (pagecache.py), which then compares those files."""

    def _note(self, rel):
        pc = sys.modules.get("pagecache")
        if pc is not None:
            pc.note_file(os.path.join(LEAN, rel))

    def __getitem__(self, rel):
        self._note(rel)
        return super().__getitem__(rel)

    def __contains__(self, rel):
        self._note(rel)
        return super().__contains__(rel)

    def items(self):
        for rel in self:
            self._note(rel)
        return super().items()


SOURCES = _Sources()
for path in glob.glob(os.path.join(LEAN, "MobilityMatters", "**", "*.lean"), recursive=True):
    SOURCES[os.path.relpath(path, LEAN)] = open(path, encoding="utf-8").read().split("\n")

#: The first namespace of every source, and the sources by it (in the order of SOURCES): the lookup
#: of `find_decl` without a file reads only the files of its namespace.
_FIRST_NS = {rel: next((l.split()[1] for l in lines if l.startswith("namespace ")), "")
             for rel, lines in dict.items(SOURCES)}
_BY_NS = {}
for _rel, _ns in _FIRST_NS.items():
    _BY_NS.setdefault(_ns, []).append(_rel)

DECL_RE = r"^(?:noncomputable\s+|private\s+|protected\s+)*(?:def|theorem|lemma|abbrev|structure|inductive|class)\s+{}(?=[\s:(\[{{]|$)"


def _decl_block(rel, lines, i):
    """(file, start line, code, docstring) of the declaration on 0-based line `i` of `rel`."""
    start = i
    j = i - 1
    if j >= 0 and lines[j].rstrip().endswith("-/"):
        while j >= 0 and not lines[j].lstrip().startswith("/--"):
            j -= 1
        start = j
    end = i
    while end + 1 < len(lines) and lines[end + 1].strip():
        end += 1
    code = "\n".join(l for l in lines[start:end + 1]
                     if not re.match(r"^\s*-- (atlas|result|problem):", l))
    doc = ""
    m = re.search(r"/--\s*([\s\S]*?)\s*-/", code)
    if m and code.lstrip().startswith("/--"):
        doc = re.sub(r"\s+", " ", m.group(1))
    return rel, start + 1, code, doc


def find_decl(full, rel=None):
    """Return (file, start line, code, docstring) for MobilityMatters.<Short>.<name>.

    With `rel`, the declaration is located in that file by its fully qualified name (nested
    namespaces included; `scripts/assumption_index.py`). Without it, the first file whose first
    namespace is MobilityMatters.<Short> is searched (the old lookup, which misses declarations in
    nested namespaces)."""
    if rel is not None:
        line = assumption_index.locate(full.removeprefix("MobilityMatters."), rel, LEAN)
        if line is None or rel not in SOURCES:
            return None
        return _decl_block(rel, SOURCES[rel], line - 1)
    parts = full.split(".")
    ns, name = "MobilityMatters." + parts[1], ".".join(parts[2:])
    pat = re.compile(DECL_RE.format(re.escape(name)))
    for rel in _BY_NS.get(ns, ()):
        lines = SOURCES[rel]
        for i, line in enumerate(lines):
            if pat.match(line):
                return _decl_block(rel, lines, i)
    return None


SYMBOLS = [
    ("def", "starts a <b>definition</b>: it gives a name to a new object or statement."),
    ("theorem", "starts a <b>theorem</b>: a statement followed by its proof. Lean accepts it only if the proof is complete."),
    ("structure", "defines a record: an object made of several named fields."),
    ("inductive", "defines a type by listing all its possible values."),
    ("abbrev", "a definition that Lean unfolds automatically, like a nickname."),
    (":=", "\"is defined as\": what follows is the body of the definition (or the proof)."),
    ("Prop", "the type of <b>statements</b>: things that are true or false. A definition of type <code>Prop</code> is an assumption that a situation may or may not satisfy."),
    ("∀", "\"for every\"."),
    ("∃!", "\"there is exactly one\"."),
    ("∃", "\"there is some\"."),
    ("→", "between statements, \"implies\" (if … then …); between types, a function from one to the other."),
    ("↔", "\"if and only if\": both statements say the same thing."),
    ("∧", "\"and\"."),
    ("∨", "\"or\"."),
    ("¬", "\"not\"."),
    ("≠", "\"is different from\"."),
    ("∈", "\"is an element of\" a set."),
    ("∉", "\"is not an element of\" a set."),
    ("⊆", "\"is a subset of\"."),
    ("fun", "<code>fun x => …</code> is the function that sends <code>x</code> to <code>…</code>."),
    ("Fin", "<code>Fin k</code> is the set of numbers <code>0, 1, …, k-1</code>; it names the <i>k</i> agents (or robots)."),
    ("ℕ", "the natural numbers 0, 1, 2, … (used for time steps and counts)."),
    ("ℝ", "the real numbers."),
    ("ℤ", "the integers (used for lattice coordinates)."),
    ("Set", "<code>Set X</code>: a set of elements of <code>X</code>."),
    ("Finset", "<code>Finset X</code>: a finite set of elements of <code>X</code>."),
    ("Multiset", "a collection in which an element may occur several times."),
    ("SimpleGraph", "Mathlib's graphs: a set of nodes and a symmetric adjacency relation <code>G.Adj u v</code> without loops."),
    ("Digraph", "Mathlib's directed graphs: an arbitrary adjacency relation."),
    ("Function.Injective", "a function that never sends two different inputs to the same output."),
    ("dist", "the distance between two points."),
    ("≃g", "a graph isomorphism: a renaming of the nodes that preserves edges."),
    ("≃ₗᵢ", "a linear isometry: a map of the plane that keeps distances (a rotation or a reflection)."),
    ("Matrix", "a table of numbers; here a 2×2 matrix acting on the plane."),
    ("by", "starts a proof made of <b>tactics</b>, each one a step that Lean checks."),
    ("Sym2", "an unordered pair <code>{u, v}</code>: an edge."),
    ("ZMod", "<code>ZMod 6</code>: the numbers 0 to 5 with addition wrapping around, used for the six lattice directions."),
]


def symbol_table(code):
    rows = []
    for sym, text in SYMBOLS:
        if re.search(r"(?<![\w.])" + re.escape(sym) + r"(?![\w])", code) or (not sym[0].isalpha() and sym in code):
            rows.append(f"<tr><td><code>{esc(sym)}</code></td><td>{text}</td></tr>")
    if not rows:
        return ""
    return ("<div class=\"table-wrap\"><table class=\"sym\"><tbody>" + "".join(rows)
            + "</tbody></table></div>")


# ---------------------------------------------------------------- atlas data

models = {m: json.load(open(os.path.join(ATLAS, "models", m + ".json"), encoding="utf-8")) for m in MODEL_ORDER}
problems = {}
for p in sorted(glob.glob(os.path.join(ATLAS, "problems", "**", "*.json"), recursive=True)):
    pr = json.load(open(p, encoding="utf-8"))
    problems[pr["id"]] = pr
index_meta = json.load(open(os.path.join(ATLAS, "index.json"), encoding="utf-8"))

glossary = {}
for pr in problems.values():
    for g in pr.get("glossary") or []:
        glossary.setdefault(g["term"].lower(), (g["term"], g["definition"], pr["name"]))

atlas_tags, _, problem_tags = catalogue.scan_lean()


_INDEX = None


def assumption_entries():
    """{owner/axis/value: resolved entry} of `scripts/assumption_index.py` for every key.

    Raises when a key has several tags and no reviewed choice, or when a reviewed declaration is no
    longer in its file: the index never shows the first of several matches."""
    global _INDEX
    if _INDEX is None:
        keys = [f"{o}/{a['id']}/{v['id']}" for o, a in axes_index() for v in a["values"]]
        _INDEX = assumption_index.resolve_all(keys, atlas_tags, root=LEAN)
    return _INDEX


def task_links(ids):
    return ", ".join(f"<a href=\"{HUB}/board/task/{i}\">#{i}</a>" for i in ids)
#: The assumptions with a worked example (`build_examples.py` writes one page per key).
try:
    with open(os.path.join(LEAN, "data", "representatives.json"), encoding="utf-8") as _f:
        REPRESENTATIVES = json.load(_f)
except OSError:
    REPRESENTATIVES = {}


def axes_index():
    """[(owner, axis dict)] in the atlas's order: model axes, then problem-specific axes."""
    out = [(m, a) for m in MODEL_ORDER for a in models[m]["axes"]]
    for pid, pr in problems.items():
        out += [(pid, a) for a in pr.get("axes") or []]
    return out


def settings_for(owner, axis, value):
    """{problem id: [(variant, stated)]} for every catalogued setting that makes the assumption."""
    res = {}
    for pid, pr in problems.items():
        if owner in models and pr["model"] != owner:
            continue
        if owner not in models and pid != owner:
            continue
        axes = {a["id"]: a for a in axes_of(pr, models)}
        if axis not in axes:
            continue
        for var in pr["variants"]:
            asm = var.get("assumptions", {})
            if asm.get(axis, level0(axes[axis])) == value:
                res.setdefault(pid, []).append((var, axis in asm))
    return res


def slug(owner, axis, value):
    return f"{owner}--{axis}--{value}"


# ---------------------------------------------------------------- page chrome

#: The rules the shared stylesheet does not have, for the pages built here.
PAGE_CSS = """
.page-head{display:grid;gap:10px;padding-block:18px 26px;border-bottom:1px solid var(--line)}
.doc-section{padding-block:26px;border-bottom:1px solid var(--line)}
.doc-section>header{display:grid;gap:4px}
.step{font-family:var(--mono);font-size:.8rem;color:var(--accent)}
.lvl{font-family:var(--mono);font-size:.85rem;white-space:nowrap}
.plist{font-size:.9rem}
table.sym td:first-child{white-space:nowrap;width:1%}
tr.current td{background:var(--accent-soft)}
.idx-axis{display:grid;gap:8px;padding-block:14px;border-top:1px solid var(--line)}
.idx-axis:first-of-type{border-top:0}
dl.gloss{display:grid;grid-template-columns:max-content minmax(0,1fr);gap:6px 16px;margin:0}
dl.gloss dt{font-weight:600}
dl.gloss dd{margin:0}
.row .badge{white-space:normal;text-transform:none;letter-spacing:0;font-weight:500;font-size:.8rem}
details>summary{color:var(--accent);font-size:.92rem}
@media (max-width:640px){dl.gloss{grid-template-columns:minmax(0,1fr)}}
"""

#: The old class names, for the builders that have not been migrated to the shared
#: stylesheet yet.  Pages built here do not use them.
LEGACY_CSS = """
.wrap{max-width:980px;margin:0 auto}
.lead{font-size:1.08rem;max-width:72ch}
.note{font-size:.88rem;color:var(--muted)}
.tablewrap{overflow-x:auto}
.step{font-family:var(--mono);font-size:.8rem;color:var(--accent)}
header.page{display:grid;gap:10px;padding-block:18px 26px;border-bottom:1px solid var(--line)}
section{display:grid;gap:14px;padding-block:28px;border-bottom:1px solid var(--line)}
section>header{display:grid;gap:4px}
.panel{background:var(--bg-elev);border:1px solid var(--line);border-radius:var(--radius-sm);padding:14px 16px;display:grid;gap:8px}
.prob{display:grid;gap:8px;padding:14px 16px;border:1px solid var(--line);border-radius:var(--radius-sm);background:var(--bg-elev)}
.settings{display:flex;flex-wrap:wrap;gap:6px}
.tag{font-size:.82rem;border:1px solid var(--line-strong);border-radius:999px;padding:1px 9px;background:var(--bg)}
.tag.stated{border-color:var(--tight);background:var(--tight-soft)}
.lvl{font-family:var(--mono);font-size:.85rem;white-space:nowrap}
.plist{font-size:.9rem}
table.sym td:first-child{white-space:nowrap;width:1%}
tr.current td{background:var(--accent-soft)}
.idx-axis{display:grid;gap:8px;padding-block:14px;border-top:1px solid var(--line)}
.idx-axis:first-of-type{border-top:0}
dl.gloss{display:grid;grid-template-columns:max-content minmax(0,1fr);gap:6px 16px;margin:0}
dl.gloss dt{font-weight:600}
dl.gloss dd{margin:0}
details>summary{cursor:pointer;color:var(--accent);font-size:.92rem}
details[open]>summary{margin-bottom:8px}
input:focus-visible,a:focus-visible,summary:focus-visible{outline:2px solid var(--accent);outline-offset:2px}
@media (max-width:640px){dl.gloss{grid-template-columns:minmax(0,1fr)}}
"""


def page_head(extra_css=""):
    """The extra markup of the <head> of the pages built here.

    It holds the rules of these pages, the box that explains Lean syntax,.
    """
    return f"<style>{PAGE_CSS}{extra_css}{SYNTAX_CSS}</style>"


def document(title, body, standalone=True, *, root="", active="", head_extra=""):
    """A complete page, for the builders that still call this.

    New pages call :func:`layout.page` directly: the shell of the site lives there.
    The `standalone` argument of the old function is accepted and ignored: every page
    is now a complete document.
    """
    extra = head_extra + f"<style>{LEGACY_CSS}{SYNTAX_CSS}</style>"
    return layout.page(title, body, root=root, active=active, head_extra=extra)


def lean_block(full, label=None, rel=None):
    found = find_decl(full, rel)
    if not found:
        return f"<p class=\"muted\">Lean declaration <code>{esc(full)}</code> not found.</p>"
    rel, line, code, _ = found
    cap = label or f"<code>{esc(full)}</code>"
    return (f"<div class=\"card\"><div class=\"muted\">{cap} · <code>Lean/{esc(rel)}</code>, line {line}</div>"
            f"<pre><code>{highlight(code)}</code></pre>{syntax_box(code)}</div>")


# ---------------------------------------------------------------- assumption pages

BASIC_SURVEY = md(index_meta["abstract"])
BASIC_DAG = md(index_meta["intro"])


def how_axes(model):
    for para in model["description"].split("\n\n"):
        if para.startswith("**How the axes work.**"):
            return md(para)
    return ""


def glossary_for(texts):
    blob = " ".join(texts).lower()
    hits = []
    for key, (term, definition, src) in sorted(glossary.items()):
        if len(key) < 3:
            continue
        if re.search(r"(?<![a-z])" + re.escape(key) + r"(?![a-z])", blob):
            hits.append(f"<dt>{esc(term)}</dt><dd>{mdi(definition)} <span class=\"muted\">(glossary of {esc(src)})</span></dd>")
    return "<dl class=\"gloss\">" + "".join(hits[:30]) + "</dl>" if hits else ""


def digest():
    """A digest of everything an assumption page reads from memory (pagecache.py): the survey's
    atlas, the list of the Lean sources (the text of those a page looks up is traced), the tags and the resolved assumption index, the representatives, and
    the data files of the index (`data/assumption-index.json`, `scripts/*_assumption_files.json`)."""
    import hashlib
    import pagecache
    h = hashlib.sha1()
    h.update(pagecache.canonical(sorted(_FIRST_NS.items())).encode())   # the files and their namespaces;
    #                                                         the text of those a page reads is traced
    files = [assumption_index.DATA, os.path.join(LEAN, "data", "representatives.json")]
    files += glob.glob(os.path.join(LEAN, "scripts", "*_assumption_files.json"))
    return [h.hexdigest(), pagecache.files_digest(files),
            pagecache.sha(pagecache.canonical([models, problems, index_meta, glossary, atlas_tags,
                                               problem_tags, sorted(REPRESENTATIVES),
                                               assumption_entries()]))]
