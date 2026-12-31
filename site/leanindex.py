"""The Lean formalisations of the library, read and parsed: every top-level file of
`MobilityMatters/Theorems` (and the proof files of `Formalization`) that the library imports, with
its module docstring and declarations, and the links of a declaration (GitHub, the graph).

Moved out of `build_lean.py` on 24 Nov 2026: the home page and the explainers read it without
importing that builder.  `report_title` reads the report pages that `build_reports.py` writes.
"""
import glob
import hashlib
import html
import json
import os
import re

from sitelib import HERE, LEAN, mdi  # noqa: F401

THEOREMS = os.path.join(LEAN, "MobilityMatters", "Theorems")


# ---------------------------------------------------------------- the Lean source

# The declarations that get a page of their own.
KINDS = ("theorem", "def", "structure")


# The badge of each kind of declaration: theorems are proved, the others are not.
BADGES = {"theorem": ("proved", "Theorem"),
          "def": ("", "Definition"),
          "structure": ("", "Structure")}


DECL_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*\n?[ \t]*)*"
    r"(?:(?:private|protected|noncomputable|local|scoped|partial|nonrec)[ \t]+)*"
    r"(theorem|lemma|def|structure|abbrev|inductive|class)\b")


# A Lean name: letters (Greek and subscripts too), digits, `_`, `'`, `?`, `!`, dots, or «…».
NAME_RE = re.compile(r"[ \t]*((?:«[^»\n]*»|[^\s:(){}\[\]⦃⦄«])+)")


REPORT_RE = re.compile(r"proof/([A-Za-z0-9._-]+)\.md")


def comments(text):
    """The comment blocks of the text: (kind, start, end, body).

    `kind` is "module" for a `/-! ... -/` block and "doc" for a `/-- ... -/` block.
    Comments nest in Lean, so the matching `-/` is found by counting.
    """
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("--", i):                       # a line comment
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if not text.startswith("/-", i):
            i += 1
            continue
        kind = "module" if text.startswith("/-!", i) else ("doc" if text.startswith("/--", i) else "other")
        depth, j = 1, i + 2
        while j < n and depth:
            if text[j] == '"':                             # a string literal
                j += 1
                while j < n and text[j] != '"':
                    j += 2 if text[j] == "\\" else 1
                j += 1
                continue
            if text.startswith("/-", j):
                depth += 1
                j += 2
                continue
            if text.startswith("-/", j):
                depth -= 1
                j += 2
                continue
            j += 1
        if depth:                                          # unterminated: stop here
            break
        out.append((kind, i, j, text[i + 3:j - 2]))
        i = j
    return out


def statement(text, i):
    """The declaration header that starts at `i`, up to `:=` or `where`.

    The header may run over several lines: it ends at the `:=` or the `where` that
    introduces the body, at the first line of a `match` on the type, or at the first line
    that is not indented further than the declaration itself.
    """
    line_start = text.rfind("\n", 0, i) + 1
    indent = i - line_start
    depth, pos, n = 0, i, len(text)
    end = n
    while pos < n:
        nl = text.find("\n", pos)
        if nl < 0:
            nl = n
        line = text[pos:nl]
        stripped = line.strip()
        if stripped and depth == 0:
            ind = len(line) - len(line.lstrip())
            if ind <= indent and pos > i:                # the declaration ended above
                end = pos
                break
            if stripped.startswith("|"):                 # the equations of a `match`
                end = pos
                break
        j = pos
        while j < nl:
            ch = text[j]
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth -= 1
            elif depth == 0:
                if text.startswith(":=", j):
                    end = j
                    break
                if (text.startswith("where", j)
                        and (j == 0 or not (text[j - 1].isalnum() or text[j - 1] == "_"))
                        and (j + 5 >= n or not (text[j + 5].isalnum() or text[j + 5] == "_"))):
                    end = j
                    break
            j += 1
        if end != n:
            break
        pos = nl + 1
    return text[i:end].rstrip()


class Decl:
    """One declaration of a Lean file."""

    def __init__(self, kind, name, code, doc, start, end, line):
        self.kind, self.name, self.code = kind, name, code
        self.doc, self.start, self.end = doc, start, end
        self.line = line                               # the line of the source file

    @property
    def anchor(self):
        return "decl-" + re.sub(r"[^A-Za-z0-9]+", "-", self.name).strip("-")


class Module:
    """One Lean file, read and parsed."""

    def __init__(self, path):
        self.path = path
        self.file = os.path.basename(path)
        self.stem = self.file[:-len(".lean")]
        self.text = open(path, encoding="utf-8").read()
        self.blocks = comments(self.text)
        self.module_doc = ""
        self.sections = []                                # the later `/-! ... -/` blocks
        self.decls = []
        self._parse()

    # ------------------------------------------------------------ parsing

    @property
    def repo(self):
        """The path of the file in the repository."""
        return repo_path(self.path)

    def github(self, decl=None):
        """The link to the file on GitHub, at the line of `decl` when one is given."""
        return github_url(self.path, decl.line if decl else None)

    def full_name(self, decl):
        """The fully qualified name of a declaration of the file, or None."""
        return full_name(self.path, decl.name, namespace_at(self.text, decl.start))

    def line_of(self, offset):
        """The line of the source file the character `offset` is on."""
        return self.text.count("\n", 0, offset) + 1

    def _parse(self):
        text = self.text
        comment_ranges = [(s, e) for _, s, e, _ in self.blocks]
        module_blocks = [(s, e, b) for k, s, e, b in self.blocks if k == "module"]
        if module_blocks:
            self.module_doc = module_blocks[0][2]
            for s, e, b in module_blocks[1:]:
                self.sections.append((s, e, b))
        docs = [(s, e, b) for k, s, e, b in self.blocks if k == "doc"]
        for m in DECL_RE.finditer(text):
            if any(s <= m.start() < e for s, e in comment_ranges):
                continue                                    # inside a comment
            kind = m.group(1)
            name = NAME_RE.match(text, m.end())
            name = name.group(1) if name else ""
            doc = ""
            for s, e, b in docs:                          # the docstring just above
                if e <= m.start() and not text[e:m.start()].strip():
                    doc = b
            code = statement(text, m.start())
            self.decls.append(Decl(kind, name, code, doc.strip(), m.start(), m.end(),
                                   self.line_of(m.start(1))))

    # ------------------------------------------------------------ the facts we show

    @property
    def title(self):
        """The title of the module: its first heading, or the file name."""
        for line in self.module_doc.split("\n"):
            if line.startswith("# "):
                return line[2:].strip()
        return self.stem

    @property
    def plain_title(self):
        """The title of the module, without the Markdown marks."""
        return self.title.replace("`", "").replace("*", "")

    @property
    def theorems(self):
        return [d for d in self.decls if d.kind == "theorem"]

    @property
    def main_theorem(self):
        ts = self.theorems
        return ts[-1] if ts else None

    @property
    def shown_decls(self):
        """The declarations that get a section of the page."""
        return [d for d in self.decls if d.kind in KINDS and d.doc]

    def slugs(self, text):
        """The reports that `text` mentions, as (slug, title) pairs."""
        out = []
        for slug in REPORT_RE.findall(text):
            slug = slug.rstrip(".")
            page = os.path.join(HERE, f"report-{slug}.html")
            if os.path.exists(page) and slug not in [s for s, _ in out]:
                out.append((slug, report_title(slug)))
        return out

    def reports(self):
        """Every report mentioned in the file, module docstring first."""
        out = list(self.slugs(self.module_doc))
        for d in self.decls:
            for pair in self.slugs(d.doc):
                if pair[0] not in [s for s, _ in out]:
                    out.append(pair)
        return out


# ---------------------------------------------------------------- GitHub and the graph

#: The public repository; the paths of its files start at the root of the Lean project.
GITHUB = "https://github.com/drdebmath/mm-lean/blob/main/"


#: Every declaration of the library, with its full name and module (written by the graph builder).
DECLS_TSV = os.path.join(HERE, "deps_src", "decls.tsv")


NS_RE = re.compile(r"^[ \t]*(namespace|section|end)\b[ \t]*([^\s-]*)", re.M)


def repo_path(path):
    """The path of a file in the repository: relative to the Lean project, `/`-separated."""
    rel = os.path.relpath(path, LEAN) if os.path.isabs(path) else path
    rel = rel.replace(os.sep, "/")
    return rel[len("Lean/"):] if rel.startswith("Lean/") else rel


def github_url(path, line=None):
    """The link to a file of the repository on GitHub, at a line when one is given."""
    return GITHUB + repo_path(path) + (f"#L{line}" if line else "")


def module_name(path):
    """The Lean module of a file: `MobilityMatters/Theorems/RingCrash.lean` is
    `MobilityMatters.Theorems.RingCrash`."""
    rel = repo_path(path)
    return rel[:-len(".lean")].replace("/", ".") if rel.endswith(".lean") else rel


def namespace_at(text, offset):
    """The namespace open at `offset` of a Lean file (the `namespace` blocks around it)."""
    stack = []
    for m in NS_RE.finditer(text, 0, offset):
        kw, arg = m.group(1), m.group(2)
        if kw == "namespace" and arg:
            stack.append(("ns", arg))
        elif kw == "section":
            stack.append(("sec", arg))
        elif kw == "end" and stack:
            stack.pop()
    return ".".join(a for k, a in stack if k == "ns")


_DECLS = {}


def library_decls(modules_wanted):
    """The full names of the declarations of each wanted module, from `decls.tsv`."""
    missing = set(modules_wanted) - set(_DECLS)
    if missing and os.path.isfile(DECLS_TSV):
        for mod in missing:
            _DECLS[mod] = set()
        with open(DECLS_TSV, encoding="utf-8") as f:
            for line in f:
                parts = line.split("\t", 3)
                if len(parts) > 2 and parts[1] in missing:
                    _DECLS[parts[1]].add(parts[0])
    return {m: _DECLS.get(m, set()) for m in modules_wanted}


def full_name(path, short, namespace=""):
    """The fully qualified name of the declaration `short` of the file `path`, or None.

    The name is looked up among the declarations of the file's module in `decls.tsv`: first
    in the namespace open at the declaration, then in the enclosing namespaces, then as the
    only declaration of the module whose name ends with `short`.
    """
    mod = module_name(path)
    names = library_decls([mod])[mod]
    short = short[len("_root_."):] if short.startswith("_root_.") else short
    parts = namespace.split(".") if namespace else []
    for k in range(len(parts), -1, -1):
        cand = ".".join(parts[:k] + [short])
        if cand in names:
            return cand
    ends = [n for n in names if n == short or n.endswith("." + short)]
    return ends[0] if len(ends) == 1 else None


def graph_url(name, root=""):
    """The link to a declaration on the dependency graph."""
    from urllib.parse import quote
    return f"{root}graph/index.html#find={quote(name, safe='')}"


def report_title(slug):
    """The title of the report `slug`, from the report page."""
    path = os.path.join(HERE, f"report-{slug}.html")
    try:
        text = open(path, encoding="utf-8").read()
    except OSError:
        return slug
    m = re.search(r"<title>(.*?)</title>", text, re.S)
    if not m:
        return slug
    title = html.unescape(m.group(1).strip())
    return re.sub(r"\s*·\s*Mobility Matters in Lean\s*$", "", title)


# ---------------------------------------------------------------- writing

def imported():
    """The Theorems and Formalization modules that the library root `MobilityMatters.lean`
    imports, directly or through another module (a theorem file that only a survey file
    imports is in the library too)."""
    pattern = re.compile(r"^(?:public\s+)?import (MobilityMatters\.[\w.]+)\s*$", re.M)
    seen, stack = set(), ["MobilityMatters"]
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        seen.add(mod)
        path = os.path.join(LEAN, mod.replace(".", os.sep) + ".lean")
        if os.path.isfile(path):
            with open(path, encoding="utf-8") as f:
                stack.extend(pattern.findall(f.read()))
    pick = lambda folder: {m.split(".")[2] for m in seen
                           if m.startswith(f"MobilityMatters.{folder}.") and m.count(".") == 2}
    return pick("Theorems"), pick("Formalization")


# The files of the `Formalization` directory that get a page of their own: the proofs of
# the obligations of the survey.  `Claims.lean` is generated and `Framework.lean` is the
# interface every obligation is stated over; the two are not formalisations.
FORMALIZATION_PAGES = ("Proved", "Obligations")


def modules():
    """Every top-level Lean file of the Theorems directory, and the proof files of the
    Formalization directory, that the library imports; a file still in progress (not yet
    imported) gets no page."""
    names, formalization = imported()
    out = []
    for path in sorted(glob.glob(os.path.join(THEOREMS, "*.lean"))):
        if os.path.splitext(os.path.basename(path))[0] in names:
            out.append(Module(path))
    for path in sorted(glob.glob(os.path.join(LEAN, "MobilityMatters", "Formalization",
                                              "*.lean"))):
        stem = os.path.splitext(os.path.basename(path))[0]
        if stem in formalization and stem.startswith(FORMALIZATION_PAGES):
            out.append(Module(path))
    checkpoint_path = os.path.join(LEAN, "data", "ring-formalization-progress-2026-10-26.json")
    if os.path.isfile(checkpoint_path):
        with open(checkpoint_path, encoding="utf-8") as f:
            checkpoint = json.load(f)
        evidence = checkpoint.get("evidence_files", {})
        fresh = bool(evidence) and all(os.path.isfile(os.path.join(LEAN, p)) and
            hashlib.sha256(open(os.path.join(LEAN, p), "rb").read()).hexdigest() == h
            for p, h in evidence.items())
        root_imports = open(os.path.join(LEAN, "MobilityMatters.lean"), encoding="utf-8").read()
        if fresh:
            for relative in checkpoint.get("modules", []):
                name = relative[:-5].replace("/", ".")
                if re.search(r"^(?:public )?import " + re.escape(name) + r"\s*$", root_imports, re.M):
                    out.append(Module(os.path.join(LEAN, relative)))
    return out
