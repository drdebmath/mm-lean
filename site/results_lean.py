"""Lean text for the result pages, read from the library at build time.

A result page never contains Lean typed by hand: its source names a declaration by file and
name, and this module finds the declaration in the file and returns its text.  A missing
file or declaration, or a name that matches twice, is an error (`LeanRefError`), and the
builder stops: the page cannot drift from the library.

    ref = parse_ref("MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: upper")
    d = extract(ref)        # Decl(path, name, start, end, text, split)
    html = highlight(d.text, d.short)

A reference is `<path> :: <name>`; the name is the declaration's name as written after its
keyword (`theorem step` inside `namespace LineRuns` is `step`, or `LineRuns.step`), and an
optional `#k` picks the k-th match when a name is declared twice in one file.  A line range
is `<path> :: L120-L134`.
"""
from __future__ import annotations

import html
import os
import re
import sys
from dataclasses import dataclass

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

DECL_KW = (r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|"
           r"noncomputable\s+def|noncomputable\s+abbrev|noncomputable\s+instance)")
MODIFIERS = r"(?:(?:private|protected|noncomputable|@\[[^\]]*\])\s+)*"


class LeanRefError(Exception):
    """A reference to Lean text that does not resolve."""


@dataclass
class Decl:
    path: str          # relative to the repository root
    name: str          # the name as referenced
    start: int         # first line (1-based), the docstring included
    end: int           # last line (1-based)
    text: str          # the declaration, its docstring included
    split: int         # offset in `text` where the proof (after `:=`) starts, or -1
    keyword: str       # theorem, lemma, def, ...

    @property
    def short(self):
        return self.name.split(".")[-1].split("#")[0]

    @property
    def statement(self):
        return self.text if self.split < 0 else self.text[:self.split].rstrip()

    @property
    def proof(self):
        return "" if self.split < 0 else self.text[self.split:]


_FILES: dict[str, list[str]] = {}


def lines_of(path):
    pc = sys.modules.get("pagecache")          # the page cache's trace sees memoised files too
    if pc is not None:
        pc.note_file(os.path.join(ROOT, path))
    if path not in _FILES:
        full = os.path.join(ROOT, path)
        if not os.path.isfile(full):
            raise LeanRefError(f"Lean file not found: {path}")
        with open(full, encoding="utf-8") as f:
            _FILES[path] = f.read().split("\n")
    return _FILES[path]


def parse_ref(ref):
    if "::" not in ref:
        raise LeanRefError(f"a Lean reference is '<path> :: <name>': {ref!r}")
    path, name = (s.strip() for s in ref.split("::", 1))
    return path, name


def _statement_split(text, keyword):
    """The offset of the `:=` (or `where`) that ends the statement, at bracket depth 0."""
    depth, i, n = 0, 0, len(text)
    # skip the docstring
    if text.lstrip().startswith("/--"):
        i = text.index("-/") + 2
    while i < n:
        ch = text[i]
        if depth == 0 and ch == "\n" and re.match(r"\n[ \t]+\| ", text[i:i + 40]):
            return i + 1                 # definition by equations: `| 0 => …`
        if text.startswith("--", i):
            i = text.find("\n", i)
            if i < 0:
                return -1
            continue
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and text.startswith(":=", i):
            return i
        elif depth == 0 and re.match(r"\swhere\s*\n", text[i - 1:i + 8] if i else ""):
            return -1 if keyword in ("structure", "class", "inductive") else i + 5
        i += 1
    return -1


def extract(ref):
    """The declaration a reference names (see the module docstring)."""
    path, name = parse_ref(ref)
    lines = lines_of(path)
    m = re.fullmatch(r"L(\d+)-L(\d+)", name)
    if m:
        a, b = int(m.group(1)), int(m.group(2))
        if not (1 <= a <= b <= len(lines)):
            raise LeanRefError(f"line range {name} outside {path} ({len(lines)} lines)")
        return Decl(path, name, a, b, "\n".join(lines[a - 1:b]), -1, "")
    pick = 1
    if "#" in name:
        name, k = name.split("#", 1)
        pick = int(k)
    short = name.split(".")[-1]
    pat = re.compile(r"^" + MODIFIERS + r"(" + DECL_KW + r")\s+(?:[\w.]*\.)?" + re.escape(short)
                     + r"(?=[\s:(\[{⦃]|$)")
    hits = []
    for i, ln in enumerate(lines):
        mm = pat.match(ln)
        if mm:
            hits.append((i, mm.group(1)))
    if "." in name:
        # `LineRuns.step`: keep the hits inside `namespace LineRuns` (or declared with the prefix)
        prefix = name.rsplit(".", 1)[0]
        keep = []
        for i, kw in hits:
            if re.match(r"^" + MODIFIERS + DECL_KW + r"\s+" + re.escape(name) + r"\b", lines[i]):
                keep.append((i, kw))
                continue
            ns = [ln.split()[1] for ln in lines[:i] if ln.startswith("namespace ")]
            ends = [ln.split()[1] for ln in lines[:i] if ln.startswith("end ") and len(ln.split()) > 1]
            open_ns = [x for x in ns if ns.count(x) > ends.count(x)]
            if any(x == prefix or x.endswith("." + prefix) for x in open_ns):
                keep.append((i, kw))
        hits = keep
    if not hits:
        raise LeanRefError(f"declaration {name!r} not found in {path}")
    if len(hits) > 1 and pick == 1 and "#" not in ref:
        raise LeanRefError(f"declaration {name!r} matches {len(hits)} times in {path}; add #k")
    if pick > len(hits):
        raise LeanRefError(f"declaration {name!r}#{pick}: only {len(hits)} match(es) in {path}")
    i, kw = hits[pick - 1]
    # the docstring and attributes directly above
    start = i
    j = i - 1
    while j >= 0 and re.match(r"^(@\[|include |open .* in$|omit |--)", lines[j]):
        j -= 1
        start = j + 1
    if j >= 0 and lines[j].rstrip().endswith("-/"):
        k = j
        while k >= 0 and not lines[k].lstrip().startswith("/-"):
            k -= 1
        if k >= 0 and lines[k].lstrip().startswith("/--"):
            start = k
            while start - 1 >= 0 and re.match(r"^(@\[|include |open .* in$)", lines[start - 1]):
                start -= 1
    # the body: up to the next line that starts in column 0
    end = i
    for k in range(i + 1, len(lines)):
        ln = lines[k]
        if ln.strip() == "":
            continue
        if ln[0] not in " \t":
            break
        end = k
    text = "\n".join(lines[start:end + 1])
    kwbare = kw.split()[-1]
    split = _statement_split(text, kwbare) if kwbare not in ("structure", "class", "inductive") else -1
    return Decl(path, name, start + 1, end + 1, text, split, kwbare)


def has_print_axioms(path, full_name_tail):
    """The line of `#print axioms …<tail>` in the file, or 0."""
    for i, ln in enumerate(lines_of(path)):
        if ln.startswith("#print axioms") and ln.split()[-1].endswith(full_name_tail):
            return i + 1
    return 0


def namespace_at(path, line):
    """The innermost namespace open at a line (1-based)."""
    stack = []
    for ln in lines_of(path)[:line - 1]:
        if ln.startswith("namespace "):
            stack.append(ln.split()[1])
        elif ln.startswith("end ") and stack and ln.split()[1:] and stack[-1].endswith(ln.split()[1]):
            stack.pop()
    return ".".join(stack)


def imports_of(path):
    """The library files a Lean file imports directly (repository-relative paths)."""
    out = []
    for ln in lines_of(path):
        m = re.match(r"^(?:public )?import\s+(MobilityMatters\.[\w.]+)", ln)
        if m:
            out.append(m.group(1).replace(".", "/") + ".lean")
        elif ln.strip() and not ln.startswith(("import", "public import", "public meta import", "--", "/-", " ", "-/")) and \
                not ln.startswith("module"):
            if not ln.startswith("prelude"):
                break
    return out


_CLOSURE: dict[str, set] = {}


def import_closure(path):
    """Every library file `path` imports, directly or not."""
    if path in _CLOSURE:
        return _CLOSURE[path]
    seen, todo = set(), [path]
    while todo:
        p = todo.pop()
        for q in imports_of(p) if os.path.isfile(os.path.join(ROOT, p)) else []:
            if q not in seen:
                seen.add(q)
                todo.append(q)
    _CLOSURE[path] = seen
    return seen


# ---------------------------------------------------------------- highlighting

KEYWORDS = {
    "theorem", "lemma", "def", "abbrev", "structure", "inductive", "class", "instance", "where",
    "by", "fun", "if", "then", "else", "have", "show", "from", "let", "match", "with", "do",
    "noncomputable", "private", "protected", "open", "namespace", "section", "end", "variable",
    "include", "in", "at", "deriving", "exact", "refine", "intro", "rintro", "obtain", "rcases",
    "cases", "induction", "simp", "simp_all", "rw", "omega", "decide", "rfl", "unfold", "change",
    "constructor", "linarith", "nlinarith", "positivity", "norm_num", "apply", "use", "set",
    "calc", "split_ifs", "by_cases", "by_contra", "push_cast", "push", "fin_cases", "subst",
    "exfalso", "tauto", "ring", "ring1", "field_simp", "specialize", "first", "all_goals", "dsimp",
    "refine'", "classical", "Type", "Prop", "Sort", "attribute", "set_option", "nomatch",
    "contradiction", "trivial", "congr", "funext", "ext", "left", "right", "exists", "this",
    "linear_combination", "absurd", "revert", "generalizing", "using", "only",
}

_TOKEN = re.compile(
    r"(?P<cm>/-[\s\S]*?-/|--[^\n]*)"
    r"|(?P<str>\"(?:\\.|[^\"\\])*\")"
    r"|(?P<id>[A-Za-z_\u03b1-\u03c9\u0391-\u03a9\u2113][\w'\u03b1-\u03c9\u0391-\u03a9\u2080-\u2089\u2113!?]*"
    r"(?:\.[A-Za-z_\u03b1-\u03c9\u0391-\u03a9][\w'\u03b1-\u03c9\u0391-\u03a9\u2080-\u2089\u2113!?]*)*)"
    r"|(?P<num>\b\d+\b)"
    r"|(?P<other>[\s\S])")


def highlight(code, defname=None):
    """Lean source as HTML with the token classes of the site's stylesheet."""
    out = []
    for m in _TOKEN.finditer(code):
        kind = m.lastgroup
        tok = m.group(0)
        e = html.escape(tok, quote=False)
        if kind == "cm":
            out.append(f'<span class="cm">{e}</span>')
        elif kind == "str":
            out.append(f'<span class="str">{e}</span>')
        elif kind == "num":
            out.append(f'<span class="num">{e}</span>')
        elif kind == "id":
            if tok in KEYWORDS:
                out.append(f'<span class="kw">{e}</span>')
            elif defname and tok.split(".")[-1] == defname:
                out.append(f'<span class="def">{e}</span>')
            else:
                out.append(e)
        else:
            out.append(e)
    return "".join(out)
