"""The report's statement next to the Lean theorem that formalises it (25 Nov 2026).

`build_lean.py` shows, on the page of a Lean file, a section "Report and Lean, side by side".
This module finds the pairs.  A pair is made **only** when the docstring of the Lean theorem
names a numbered statement of a report of the file ("**Theorem A.**", "Lemma 2 of the report",
"This is Lemma A of `proof/….md`") and that statement is found, once, in the report.  Nothing is
matched by similarity of the texts: where the docstring names no statement, or the statement is
not found, or two reports of the file have a statement with that number, there is no pair, and
the page shows the docstring instead, under the label "Lean docstring".

Two halves:

* `report_statements(slug)` reads `proof/<slug>.md` and returns its numbered statements
  (theorems, lemmas, propositions, corollaries, "Statement S"), each with its text as the report
  has it and the `##` section it is in (the only anchors a report page has);
* `named_statements(doc)` reads a docstring and returns the statements it names, with the report
  it says they are in, when it says so.

`pairs(module)` puts the two together.  Used by `build_lean.py` only.
"""
import os
import re
from urllib.parse import quote

from sitelib import HERE, LEAN, INTERNAL_SLUG_RE

PROOF = os.path.join(LEAN, "proof")

KIND = r"(Theorem|Lemma|Proposition|Corollary|Statement|Claim)"
# A label: 1, 4.2, 1', A, A', B.1, S.  A capital letter counts only when it stands alone.
LABEL = r"((?:[A-Z](?:\.\d+)*|\d+(?:\.\d+)*)['′]?)(?![A-Za-z0-9])"
# "Lemma 2", "Lemmas 5 and 6", "Lemmas 2, 3 and 5"
GROUP = KIND + r"(s?)\s+" + LABEL + r"((?:(?:\s*,\s*|\s+and\s+)" + LABEL + r")*)"
GROUP_RE = re.compile(GROUP)
LABEL_RE = re.compile(LABEL)


def norm_label(label):
    return label.replace("′", "'")


# ---------------------------------------------------------------- the statements of a report

class Statement:
    """One numbered statement of a report."""

    def __init__(self, slug, kind, label, title, text, section, line, truncated, find):
        self.slug, self.kind, self.label, self.title = slug, kind, label, title
        self.text = text                 # Markdown, as the report has it
        self.section = section           # the id of the `##` section it is in, or ""
        self.line = line
        self.truncated = truncated       # the text shown stops before the statement does
        self.find = find                 # a few words to find it by on the report page, or ""

    @property
    def key(self):
        return (self.kind.lower(), self.label)

    @property
    def name(self):
        return f"{self.kind} {self.label}"

    def href(self):
        """The link to the statement on the report page: the section, and the words to find."""
        url = f"report-{self.slug}.html"
        frag = self.section
        if self.find:
            frag += ":~:text=" + quote(self.find, safe="").replace("-", "%2D")
        return url + ("#" + frag if frag else "")


def _blocks(text):
    """The blocks of a Markdown text (separated by blank lines; a fenced code block and a display
    formula are one block each), as (first line number, lines)."""
    out, cur, start = [], [], 0
    lines = text.split("\n")
    i, n = 0, len(lines)

    def flush():
        nonlocal cur
        if cur:
            out.append((start, cur))
            cur = []

    while i < n:
        ln = lines[i]
        if ln.startswith("```"):
            flush()
            j = i + 1
            while j < n and not lines[j].startswith("```"):
                j += 1
            out.append((i + 1, lines[i:j + 1]))
            i = j + 1
            continue
        if ln.strip() == "$$":
            flush()
            j = i + 1
            while j < n and not lines[j].strip().endswith("$$"):
                j += 1
            out.append((i + 1, lines[i:j + 1]))
            i = j + 1
            continue
        if ln.strip() == "":
            flush()
        else:
            if not cur:
                start = i + 1
            cur.append(ln)
        i += 1
    flush()
    return out


HEAD_RE = re.compile(r"^(#{1,6})\s+(.*)$")
# "### 4.1 Theorem 1 (two robots)", "## 4. Theorem A: f + 2 robots cannot terminate"
HEAD_STMT_RE = re.compile(r"^(?:§?\d+(?:\.\d+)*\.?\s+)?" + KIND + r"\s+" + LABEL + r"\s*(.*)$")
# "**Theorem B (dichotomy).** Let …", "> **Lemma C.** Let …", "**Lemma A** (evenly spaced)."
BOLD_STMT_RE = re.compile(r"^(>\s*)?\*\*" + KIND + r"\s+" + LABEL + r"(?:\s*\(([^*]*)\))?\s*[.:]?\*\*")
# a paragraph that begins another part of the text: "*Proof.*", "**Proof.**", "Proof."
PROOF_RE = re.compile(r"^(?:>\s*)?[*_]{0,2}\(?(?:Proof|Sketch|Idea of (?:the )?proof)\b", re.I)
# "*Port labelling.* …", "**Remarks on Theorem 1.** …": a short label in italics or bold
LEAD_RE = re.compile(r"^\*{1,2}([A-Z][^*\n]{0,60}?)[.:]?\*{1,2}")
STATEMENT_LEAD_RE = re.compile(r"^\*{1,2}(?:Statement|Setting)[.:]?\*{1,2}[.:]?\s*")
HR_RE = re.compile(r"^(-{3,}|\*{3,}|_{3,})$")
# a paragraph that is in italics from its first character to its last
ITALIC_BLOCK_RE = re.compile(r"^\*(?!\*)[^\n].*\*$", re.S)
LISTY_RE = re.compile(r"^(\s*([-*+]|\d+[.)])\s+|\s{2,}\S|\$\$|```|>|\|)")

#: A statement is shown in full up to this many characters; a longer one is cut at a paragraph.
CAP = 1700


def section_id(title):
    """The id `md.py` gives the `##` section with this title."""
    return re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")


def _plain(s):
    """True when the words of `s` are on the report page as they are here (no maths, no marks)."""
    return not re.search(r"[$`*_\\<>&]", s)


def parse_report(slug, text):
    """The numbered statements of a report: key -> Statement, and the keys that occur twice."""
    blocks = _blocks(text)
    found, twice = {}, set()
    section = ""
    n = len(blocks)
    starts = []                                # (index, how, kind, label, title)
    for i, (line, lines) in enumerate(blocks):
        first = lines[0]
        h = HEAD_RE.match(first)
        if h:
            m = HEAD_STMT_RE.match(h.group(2).strip())
            if m and len(lines) == 1:
                title = re.sub(r"^[:.]\s*", "", m.group(3).strip())
                pm = re.fullmatch(r"\((.*)\)", title)
                starts.append((i, "head", m.group(1), norm_label(m.group(2)),
                               pm.group(1) if pm else title))
            continue
        m = BOLD_STMT_RE.match(first)
        if m:
            starts.append((i, "bold", m.group(2), norm_label(m.group(3)), (m.group(4) or "").strip()))
    start_at = {i: s for s in starts for i in [s[0]]}

    def is_heading(i):
        return bool(HEAD_RE.match(blocks[i][1][0]))

    for i, (line, lines) in enumerate(blocks):
        h = HEAD_RE.match(lines[0])
        if h and len(h.group(1)) == 2:
            section = section_id(h.group(2).strip())
        if i not in start_at:
            continue
        _, how, kind, label, title = start_at[i]
        key = (kind.lower(), label)
        body, truncated = [], False
        size = 0
        j = i + 1
        open_end = how == "head"               # read on until the proof, a heading, or the cap
        if how == "bold":
            rest = BOLD_STMT_RE.sub("", "\n".join(lines), count=1)
            rest = re.sub(r"^\s*\([^)]*\)[.:]?\s*$", "", rest, flags=re.S).strip()
            if not rest:
                open_end = True                # the label alone: the statement follows
            body.append("\n".join(lines))
            size = len(body[0])
        else:
            k, restated = j, False             # "### Theorem 1 (…)" and, under it, "**Theorem 1.** …":
            while k < n and not is_heading(k):  # the statement is the second
                if k in start_at and (start_at[k][2].lower(), start_at[k][3]) == key:
                    restated = True
                    break
                k += 1
            if restated:
                continue
        label_only = how == "bold" and open_end
        closed = False                         # the statement is a list, a quotation or a text in
        while j < n:                           # italics: it ends where they end
            first = blocks[j][1][0]
            if is_heading(j) or j in start_at or PROOF_RE.match(first) or HR_RE.match(first.strip()):
                break
            chunk = "\n".join(blocks[j][1])
            content = len(body) - (1 if label_only else 0)
            whole_italic = bool(ITALIC_BLOCK_RE.match(chunk.strip()))
            if content == 0 and (whole_italic or first.startswith(">")
                                 or (label_only and LISTY_RE.match(first))):
                closed = True
            elif closed and not (LISTY_RE.match(first) or whole_italic
                                 or body[-1].rstrip().rstrip("*").endswith(":")):
                break
            if LEAD_RE.match(first) and not STATEMENT_LEAD_RE.match(first) and content > 0:
                break
            if not open_end and not LISTY_RE.match(first) and not body[-1].rstrip().endswith(":"):
                break
            if content > 0 and size + len(chunk) > CAP:
                truncated = True
                break
            body.append(STATEMENT_LEAD_RE.sub("", chunk, count=1) if content == 0 else chunk)
            size += len(chunk)
            j += 1
        if how == "head" and not body:
            continue                           # a heading with nothing under it
        if how == "bold" and open_end and len(body) == 1:
            continue                           # a label with nothing after it
        find = ""
        if how == "bold":
            lead = BOLD_STMT_RE.match(lines[0]).group(0)
            lead = lead.lstrip("> ").strip("*")
            # the label and the plain words after it: the label alone may occur earlier on the page
            after = BOLD_STMT_RE.sub("", " ".join(lines), count=1).strip()
            words = re.match(r"[^$`*_\\<>&\[\]()]*", after).group(0).split()[:6]
            if after and len(words) < len(after.split()[:6]):
                words = words[:-1]             # the last word may be cut by the mark that follows
            find = f"{lead} {' '.join(words)}" if _plain(lead) and len(words) >= 3 else ""
        else:
            head = HEAD_RE.match(lines[0]).group(2).strip()
            find = head if _plain(head) else ""
        st = Statement(slug, kind, label, title.strip(" .:"), "\n\n".join(body), section, line,
                       truncated, find)
        if key in found:
            twice.add(key)
        else:
            found[key] = st
    return found, twice


def report_statements(slug):
    """(statements, keys that occur twice) of `proof/<slug>.md`; ({}, set()) when there is none."""
    path = os.path.join(PROOF, slug + ".md")
    try:
        with open(path, encoding="utf-8") as f:       # opened every time: the page cache sees it
            text = f.read()
    except OSError:
        return {}, set()
    return parse_report(slug, text)


# ---------------------------------------------------------------- the statements a docstring names

CITED_RE = re.compile(r"\[[A-Za-z][\w+-]*\d{2,4}\w*[\],]|of the paper|et al\.|(?<!report)'s (?:Claim|Lemma|Theorem)")


def _group_keys(m):
    """The keys of one match of GROUP_RE: "Lemmas 5 and 6" is Lemma 5 and Lemma 6."""
    kind = m.group(1).lower()
    labels = [m.group(3)] + LABEL_RE.findall(m.group(4) or "")
    return [(kind, norm_label(l)) for l in labels]


def _lead(doc):
    """The heading of a docstring: its first bold span, and the parenthesis right after it."""
    m = re.match(r"\s*\*\*(.+?)\*\*", doc, re.S)
    if not m:
        return "", ""
    bold = " ".join(m.group(1).split())
    after = re.match(r"\s*\(([^()]*(?:\([^()]*\)[^()]*)*)\)", doc[m.end():])
    return bold, " ".join(after.group(1).split()) if after else ""


def _parens(s):
    """The contents of the top-level parentheses of `s`."""
    out, depth, start = [], 0, 0
    for i, ch in enumerate(s):
        if ch == "(":
            if depth == 0:
                start = i + 1
            depth += 1
        elif ch == ")" and depth:
            depth -= 1
            if depth == 0:
                out.append(s[start:i])
    return out


START = r"(?:[Tt]he report's\s+|report,?\s+)?"
AND_MORE = r"(?:\s+and\s+(?:its\s+|the report's\s+)?" + GROUP + r")?"
LEAD_START_RE = re.compile(r"^(?:The\s+)?" + START + GROUP + AND_MORE)
PAREN_START_RE = re.compile(r"^" + START + GROUP + AND_MORE)
THIS_IS_RE = re.compile(r"\bThis is (?:exactly\s+)?" + START + GROUP + AND_MORE)
OF_FILE_RE = re.compile(r"\(" + GROUP + r" of `proof/[A-Za-z0-9._-]+\.md`\)")
MAIN_OF_REPORT_RE = re.compile(r"(?:theorem|form) of the report(?: `proof/[A-Za-z0-9._-]+\.md`)? \(" + GROUP + r"\)")
NOT_RE = re.compile(r"\bnot\s+(?:the report's\s+)?" + GROUP)


HINT_RE = re.compile(r"\s+of\s+(?:the report\s+)?(?:`proof/([A-Za-z0-9._-]+?)\.md`|the ([a-z-]+) report)")


def _keys_of(m):
    """The references of a match of a pattern made of GROUP and AND_MORE: (key, hint) pairs.

    The hint is the report the reference itself names, right after the number ("Lemma 4 of
    `proof/grid-two-robots.md`", "Theorem 1 of the structural report"), or None; a report that
    the docstring mentions elsewhere is not a hint.
    """
    out = []
    text, base = m.string, m.start()
    for g in GROUP_RE.finditer(m.group(0)):
        h = HINT_RE.match(text, base + g.end())
        hint = None
        if h and h.group(1):
            hint = ("slug", h.group(1))
        elif h and h.group(2) not in (None, "same", "first", "earlier", "present"):
            hint = ("word", h.group(2))
        out.extend((k, hint) for k in _group_keys(g))
    return out


def named_statements(doc):
    """The statements a docstring says its theorem is: a list of (key, report hint).

    Only these forms count:

    * the heading of the docstring (its first bold span) begins with the statement:
      "**Theorem A.**", "**Lemma 1, interior case.**", "**Theorem 2 of the report.**";
    * a parenthesis in or right after the heading begins with it: "**The window (Lemma 6)**",
      "**Two robots fail** (Theorem 1 of `proof/grid-two-robots.md`)";
    * a sentence of the body says so: "This is Lemma A of …", "(Theorem 1 of `proof/….md`)",
      "the main theorem of the report (Theorem A)".

    A mention elsewhere ("the bound of Theorem A", "the first step of the proof of Lemma A") is
    not a statement of what the theorem is, and a statement of a cited paper ("[Ilc19, Lemma 1]",
    "Theorem 5 of the paper") is not one of the report.
    """
    keys = []

    def add(found):
        for k, hint in found:
            old = [i for i, (k2, _) in enumerate(keys) if k2 == k]
            if not old:
                keys.append((k, hint))
            elif hint and not keys[old[0]][1]:
                keys[old[0]] = (k, hint)

    bold, after = _lead(doc)
    if bold and not CITED_RE.search(bold):
        m = LEAD_START_RE.match(bold)
        if m:
            add(_keys_of(m))
        for inner in _parens(bold) + ([after] if after else []):
            if CITED_RE.search(inner):
                continue
            m = PAREN_START_RE.match(inner.strip())
            if m:
                add(_keys_of(m))
    for rx in (THIS_IS_RE, OF_FILE_RE, MAIN_OF_REPORT_RE):
        for m in rx.finditer(doc):
            tail = doc[m.end():m.end() + 40]
            if CITED_RE.search(m.group(0)) or re.match(r"\s+of the paper", tail):
                continue
            add(_keys_of(m))
    for m in NOT_RE.finditer(doc):                    # "This is therefore not Lemma Q of the report"
        for k in _group_keys(GROUP_RE.search(m.group(0))):
            keys = [(k2, h) for k2, h in keys if k2 != k]
    return keys


def docstring_heading(doc):
    """What the docstring calls its theorem: its first bold span, with the parenthesis after it."""
    bold, after = _lead(doc)
    if not bold:
        return ""
    return bold + (f" ({after})" if after else "")


# ---------------------------------------------------------------- the pairs of a module

def candidate_reports(module):
    """The reports of the file that a statement may be looked up in: the research reports it
    mentions (not the referee reports, not the working notes), the module docstring's first."""
    out = []
    for slug, _ in module.reports():
        if slug.endswith("-review") or INTERNAL_SLUG_RE.match(slug):
            continue
        out.append(slug)
    return out


class Pairing:
    """What the side-by-side section shows for one theorem."""

    def __init__(self, decl, statements, why=""):
        self.decl = decl
        self.statements = statements       # the report's statements; [] for the docstring fallback
        self.why = why                     # for the fallback: why there is no pair

    @property
    def paired(self):
        return bool(self.statements)


def pair(module, decl, _cache=None):
    """The pairing of one theorem: the report's statements its docstring names, or the fallback."""
    cands = candidate_reports(module)
    if not decl.doc:
        return Pairing(decl, [], "no docstring")
    keys = named_statements(decl.doc)
    if not keys:
        return Pairing(decl, [], "the docstring names no numbered statement")
    if not cands:
        return Pairing(decl, [], "the file names no report")
    cache = _cache if _cache is not None else {}
    out = []
    for key, hint in keys:
        if hint and hint[0] == "slug":
            where = [s for s in cands if s == hint[1]]
        elif hint and hint[1] != "report":
            where = [s for s in cands if s.endswith("-" + hint[1])]
        else:
            where = cands
        hits = []
        for slug in where:
            if slug not in cache:
                cache[slug] = report_statements(slug)
            found, twice = cache[slug]
            if key in found and key not in twice:
                hits.append(found[key])
        if len(hits) == 1:
            out.append(hits[0])
        elif len(hits) > 1:
            return Pairing(decl, [], f"{key[0].capitalize()} {key[1]} is in more than one report of the file")
        else:
            return Pairing(decl, [], f"{key[0].capitalize()} {key[1]} was not found in the report")
    return Pairing(decl, out)


def pairs(module):
    """The pairing of every theorem of the file, in the order of the file."""
    cache = {}
    return [pair(module, d, cache) for d in module.theorems]
