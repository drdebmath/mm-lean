#!/usr/bin/env python3
"""Build the introduction to the Lean formalisation and one worked example per assumption.

Output:
  Lean/Examples/<slug>.lean        one small Lean file per assumption, run with
                                   `lake env lean Examples/<slug>.lean`
  Lean/Examples/out/<slug>.json    Lean's messages for that file, and for a copy with a
                                   misspelt name (kept in Lean/.lake/examples-wrong/)
  site/lean-intro.html             how the assumptions are built in Lean
  site/examples/index.html         the list of worked examples
  site/examples/<slug>.html        one worked example per assumption

Lean is run only on files whose text changed since the last run (delete
Lean/Examples/out/ to run them all again).  The text about the atlas comes from the
Mobility Matters data; the explanations of Lean and of Lean's output are written here.

    python3 Lean/site/build_examples.py
"""
import bisect
import hashlib
import json
import os
import re
import subprocess
import time

import atlas as B
import layout
from sitelib import esc, md, mdi, SURVEY
from atlas import models, problems
from lean_syntax import syntax_box

HERE = B.HERE
LEAN = B.LEAN
EX = os.path.join(LEAN, "Examples")
EX_OUT = os.path.join(EX, "out")
EX_WRONG = os.path.join(LEAN, ".lake", "examples-wrong")
SITE_EX = os.path.join(HERE, "examples")
ENV = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ.get("PATH", ""))

REPS = json.load(open(os.path.join(LEAN, "data", "representatives.json"), encoding="utf-8"))

#: The rules the shared stylesheet does not have, for the pages built here.
EXAMPLES_CSS = """
table.lines td{vertical-align:top}
table.lines td.ln{font-family:var(--mono);font-size:.8rem;color:var(--muted);text-align:right;white-space:nowrap;width:1%}
table.lines td.src{width:46%}
table.lines td.src pre{padding:8px 10px;font-size:12.5px}
table.lines td.what{font-size:.94rem}
table.lines td.what ul{margin:.3rem 0 0;padding-left:1.1rem}
@media (max-width:760px){table.lines,table.lines tbody,table.lines tr,table.lines td{display:block;width:auto}
table.lines tr{border-bottom:1px solid var(--line);padding-block:8px}table.lines td{border:0;padding:.2rem 0}
table.lines td.src{width:auto}table.lines td.ln{text-align:left}}
pre.term{background:#1f1d19;color:#ece8df;border-color:#1f1d19}
pre.term .err{color:#ff9b8a}
ol.expect{display:grid;gap:14px;padding-left:1.3rem;margin:0}
ol.expect>li{padding-left:.3rem}
ol.expect h3{margin-bottom:6px}
.map td:first-child{font-weight:600;white-space:nowrap}
"""

#: The rules the introduction needs on top of the shared stylesheet.  It has no boxes of
#: its own: the sections are plain, their titles are the eyebrows of the shared design,
#: and the tables are the ones of the shared stylesheet.
INTRO_CSS = """
table.sym td:first-child { white-space: nowrap; width: 1%; }
table.map td:first-child { font-weight: 600; white-space: nowrap; }
table.lines td { vertical-align: top; }
table.lines td.ln { font-family: var(--mono); font-size: 0.8rem; color: var(--muted);
  text-align: right; white-space: nowrap; width: 1%; }
table.lines td.src { width: 46%; }
table.lines td.src pre { padding: 8px 10px; font-size: 12.5px; }
table.lines td.what { font-size: 0.94rem; }
table.lines td.what ul { margin: 0.3rem 0 0; padding-left: 1.1rem; }
pre.term { background: #1f1d19; color: #ece8df; border-color: #1f1d19; }
pre.term .err { color: #ff9b8a; }
details.why { margin-top: 8px; }
details.why > summary { list-style: none; display: inline-flex; align-items: center; gap: 6px;
  cursor: pointer; font-size: 0.84rem; color: var(--accent); }
details.why > summary::-webkit-details-marker { display: none; }
details.why > summary .q { display: inline-grid; place-items: center; width: 20px; height: 20px;
  border-radius: 50%; border: 1.5px solid var(--accent); font-weight: 700; font-size: 0.8rem; line-height: 1; }
details.why[open] > summary .q { background: var(--accent); color: var(--bg); }
.whybox { margin-top: 8px; border: 1px solid var(--line-strong); border-radius:var(--radius-sm); background: var(--accent-soft); padding: 10px 14px; display: grid; gap: 10px;
  font-size: 0.92rem; }
.whybox b { display: block; margin-bottom: 2px; }
@media (max-width: 760px) {
  table.lines, table.lines tbody, table.lines tr, table.lines td { display: block; width: auto; }
  table.lines tr { border-bottom: 1px solid var(--line); padding-block: 8px; }
  table.lines td { border: 0; padding: 0.2rem 0; }
  table.lines td.src { width: auto; }
  table.lines td.ln { text-align: left; }
}
"""

# ---------------------------------------------------------------- names in the project

NAME_INDEX = {}
for _rel, _lines in B.SOURCES.items():
    _ns = next((l.split()[1] for l in _lines if l.startswith("namespace ")), "")
    for _i, _l in enumerate(_lines):
        _m = re.match(r"^(?:noncomputable\s+|private\s+|protected\s+)*(?:def|theorem|lemma|abbrev|structure|inductive|class)\s+([^\s(\[{:]+)", _l)
        if _m:
            NAME_INDEX.setdefault(_m.group(1).split(".")[-1], []).append((_rel, _i + 1, _ns + "." + _m.group(1)))


def short(full):
    return full[len("MobilityMatters."):] if full.startswith("MobilityMatters.") else full


# ---------------------------------------------------------------- explaining Lean code

SHORT = [
    ("∀", "“for every”"), ("∃!", "“there is exactly one”"), ("∃", "“there is some”"),
    ("∧", "“and”"), ("∨", "“or”"), ("¬", "“not”"), ("↔", "“if and only if”"),
    ("→", "“implies” between statements; between types, “a function from … to …”"),
    ("=>", "in <code>fun x => …</code>, “gives”: the function sends <code>x</code> to what follows"),
    ("≠", "“is different from”"), ("≤", "“is at most”"), ("≥", "“is at least”"),
    ("∈", "“is an element of”"), ("∉", "“is not an element of”"), ("⊆", "“is a subset of”"),
    ("∩", "intersection of sets"), ("∪", "union of sets"), ("∅", "the empty set"),
    ("''", "<code>f '' S</code> is the set of values of <code>f</code> on the set <code>S</code>"),
    ("∑", "a sum"), ("·", "a blank for the argument: <code>(· + v)</code> means <code>fun x => x + v</code>"),
    ("⟨", "<code>⟨a, b⟩</code> groups pieces: it builds a proof of “… and …” or “there is …” from its parts (after <code>rintro</code> or <code>obtain</code>, it takes such a proof apart)"),
    ("↑", "turns a value into a value of a larger type, such as a natural number into a real number"),
    ("∘", "composition of functions"), ("%", "remainder of a division"),
    ("Set.univ", "the set of everything (here: all agents or robots)"),
    ("True", "the statement that is always true: nothing is required"),
    ("False", "the statement that is never true"),
    ("Prop", "the type of statements"),
    ("Type*", "any type"),
    ("ℕ", "natural numbers 0, 1, 2, …"), ("ℤ", "integers"), ("ℝ", "real numbers"),
    ("Fin", "<code>Fin k</code> is the numbers <code>0, …, k-1</code>"),
    ("Finset", "a finite set"), ("Set", "a set"),
    (".card", "the number of elements"), ("dist", "the distance between two points"),
    ("fun", "“the function that sends …”"),
]

GLOSS = {
    "SimpleGraph": "a graph (Mathlib): nodes joined by undirected edges, no loops",
    "Digraph": "a directed graph (Mathlib)",
    "Adj": "<code>G.Adj u v</code>: nodes <code>u</code> and <code>v</code> are joined by an edge",
    "Connected": "the graph is connected: any two nodes are joined by a path",
    "LocallyFinite": "every node has finitely many neighbours",
    "degree": "the number of neighbours of a node",
    "neighborSet": "the set of neighbours of a node",
    "Walk": "a walk: a sequence of nodes, each joined to the next by an edge",
    "IsTree": "the graph is a tree: connected and without cycles",
    "Fintype": "the type is finite",
    "Finite": "is finite",
    "Countable": "can be listed as a first, second, third, … element",
    "Nonempty": "is not empty: has at least one element",
    "Injective": "<code>Function.Injective f</code>: <code>f</code> never gives the same output for two different inputs",
    "Bool": "<code>true</code> or <code>false</code>",
    "Option": "either a value (<code>some x</code>) or nothing (<code>none</code>)",
    "Multiset": "a collection in which an element may occur several times",
    "List": "a list of elements, in order",
    "Unit": "the type with exactly one element",
    "PseudoMetricSpace": "there is a distance between elements",
    "EuclideanSpace": "<code>EuclideanSpace ℝ (Fin 2)</code> is the plane, with its usual distance",
    "DecidableEq": "Lean can decide whether two elements are equal",
    "card": "the number of elements",
    "range": "<code>Set.range f</code>: the set of all values of the function <code>f</code>",
    "image": "the set of values of a function on a set",
    "filter": "keeps the elements that satisfy a condition",
    "univ": "all elements",
    "inl": "<code>Or.inl h</code> proves “A or B” from a proof <code>h</code> of A",
    "inr": "<code>Or.inr h</code> proves “A or B” from a proof <code>h</code> of B",
    "symm": "the same fact with its two sides swapped",
    "trans": "chains two facts: from a ≤ b and b ≤ c, a ≤ c (or the same with =, <)",
    "AddCircle": "a circle, seen as the numbers modulo its length",
    "Group": "a group: elements that can be combined and undone",
    "MulAction": "a group acting on a set, moving its elements around",
    "orbit": "all the places an element can be moved to by the group",
    "arbitrary": "<code>Classical.arbitrary</code>: some element, without saying which",
    "lattice": "the triangular lattice on which the particles sit (defined in the project)",
}

SHORT_SYMS = {sym for sym, _ in SHORT}

TACTICS = {
    "intro": "names the objects and hypotheses of the goal so later steps can use them",
    "rintro": "names the objects and hypotheses of the goal, splitting them into parts",
    "exact": "finishes the current goal with the proof that follows",
    "simp": "simplifies the goal with known facts",
    "simp_all": "simplifies the goal and all hypotheses with known facts",
    "refine": "gives part of the proof; each <code>?_</code> becomes a goal to prove next",
    "obtain": "takes apart a fact of the form “there is …” or “… and …” and names the parts",
    "rcases": "takes apart a fact of the form “there is …”, “… and …” or “… or …”, case by case",
    "cases": "splits into cases",
    "apply": "reduces the goal by using a known fact whose conclusion matches it",
    "rw": "rewrites the goal using an equation",
    "rwa": "rewrites using an equation, then closes the goal with a hypothesis",
    "unfold": "replaces a defined name by its definition",
    "constructor": "splits a goal “… and …” (or “… if and only if …”) into its parts",
    "use": "gives the example for a goal of the form “there is …”",
    "omega": "proves facts about whole numbers by arithmetic",
    "linarith": "proves inequalities that follow by adding up hypotheses",
    "norm_num": "proves facts about specific numbers by calculation",
    "decide": "lets Lean check a finite fact by computation",
    "trivial": "closes an obvious goal",
    "rfl": "both sides are the same by definition",
    "by_cases": "splits into the case where a statement is true and the case where it is false",
    "by_contra": "starts a proof by contradiction",
    "push_neg": "moves “not” inside a statement",
    "induction": "proves the goal by induction",
    "ext": "proves two sets or functions equal by comparing them element by element",
    "left": "chooses the left side of an “or” to prove",
    "right": "chooses the right side of an “or” to prove",
    "have": "proves an intermediate fact and names it",
    "show": "states the goal in a clearer form",
    "calc": "proves the goal by a chain of steps",
    "aesop": "searches for a proof automatically",
    "tauto": "proves the goal by logic alone",
    "positivity": "proves that a quantity is positive or non-negative",
    "fin_cases": "checks each of finitely many cases",
    "split_ifs": "splits an “if … then … else …” into its cases",
    "classical": "allows reasoning by cases on any statement",
    "subst": "replaces a variable by the value it is equal to",
    "absurd": "derives the goal from two contradictory facts",
    "contradiction": "closes the goal because the hypotheses contradict each other",
    "filter_upwards": "works inside an “eventually” statement",
    "ring": "proves an equation by algebra",
    "field_simp": "clears denominators",
    "nlinarith": "proves inequalities, also using products of hypotheses",
    "gcongr": "proves an inequality by comparing the two sides piece by piece",
    "specialize": "applies a hypothesis to particular values",
    "exists": "gives the example for a goal of the form “there is …”",
    "infer_instance": "lets Lean find the needed fact automatically",
    "first": "tries the alternatives in turn",
    "all_goals": "applies the step to every remaining goal",
    "any_goals": "applies the step to each goal where it works",
    "norm_cast": "moves number conversions out of the way",
    "exact_mod_cast": "finishes the goal, up to number conversions",
}

CLASSES = {
    "Fintype": "the type is finite",
    "Finite": "the type is finite",
    "Nonempty": "the type has at least one element",
    "DecidableEq": "Lean can decide whether two elements are equal",
    "PseudoMetricSpace": "there is a distance between elements",
    "MetricSpace": "there is a distance between elements",
}

BRACKETS = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}


def matching(s, i):
    """Index of the bracket that closes s[i]."""
    depth, j = 0, i
    while j < len(s):
        if s[j] in BRACKETS:
            depth += 1
        elif s[j] in BRACKETS.values():
            depth -= 1
            if depth == 0:
                return j
        j += 1
    return len(s) - 1


def split_top(s, sep):
    """Split s at occurrences of sep outside brackets."""
    out, depth, cur, i = [], 0, "", 0
    while i < len(s):
        if s[i] in BRACKETS:
            depth += 1
        elif s[i] in BRACKETS.values():
            depth -= 1
        if depth == 0 and s.startswith(sep, i):
            out.append(cur)
            cur, i = "", i + len(sep)
            continue
        cur += s[i]
        i += 1
    out.append(cur)
    return [x.strip() for x in out]


def find_top(s, sep):
    depth = 0
    for i, ch in enumerate(s):
        if ch in BRACKETS:
            depth += 1
        elif ch in BRACKETS.values():
            depth -= 1
        elif depth == 0 and s.startswith(sep, i):
            return i
    return -1


def gloss_type(t):
    t = t.strip()
    simple = {"Prop": "a statement", "ℕ": "a natural number", "ℝ": "a real number", "ℤ": "an integer",
              "Type": "a type", "Type*": "any type", "Bool": "true or false"}
    if t in simple:
        return simple[t]
    parts = split_top(t, "→")
    if len(parts) > 1:
        return (f"a function: from {', then '.join('<code>' + esc(p) + '</code>' for p in parts[:-1])} "
                f"to <code>{esc(parts[-1])}</code>")
    m = re.match(r"^(Set|Finset)\s+(.+)$", t)
    if m:
        return f"a {'finite ' if m.group(1) == 'Finset' else ''}set of elements of <code>{esc(m.group(2))}</code>"
    m = re.match(r"^Fin\s+(\S+)$", t)
    if m:
        return f"one of the numbers <code>0, …, {esc(m.group(1))}-1</code>"
    return ""


def project_refs(text, skip, rel=None):
    """Explanations of the project definitions and Mathlib names a piece of code uses."""
    out = []
    for tok in dict.fromkeys(re.findall(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*", text)):
        last = tok.split(".")[-1]
        if last in skip or len(last) < 3:
            continue
        hits = NAME_INDEX.get(last) or []
        if len(hits) > 1 and rel:
            hits = [h for h in hits if h[0] == rel] or hits
        if len(hits) > 1:
            hits = [h for h in hits if h[2].endswith("." + tok)] or hits
        if len(hits) == 1:
            hrel, line, full = hits[0]
            found = B.find_decl(full)
            doc = f": <i>{mdi(found[3])}</i>" if found and found[3] else ""
            out.append(f"<code>{esc(tok)}</code> is defined in the project{doc} "
                       f"(<code>{esc(short(full))}</code>, <code>Lean/{esc(hrel)}</code>, line {line})")
        elif not hits and last in GLOSS and tok not in SHORT_SYMS:
            out.append(f"<code>{esc(tok)}</code>: {GLOSS[last]}")
    return out


def read_aloud(t):
    """A rough reading of a statement in words."""
    if not re.search(r"[∀∃∧∨¬↔]", t) or "fun " in t or "⟨" in t:
        return ""
    r = re.sub(r"∃!\s*([^,]+),", r"there is exactly one \1 such that", t)
    r = re.sub(r"∃\s*([^,]+),", lambda m: ("there are " if len(m.group(1).split()) > 1 and not re.search(r"[∈<>≤≥:]", m.group(1))
                                            else "there is ") + m.group(1) + " such that", r)
    r = re.sub(r"∀\s*([^,]+),", r"for every \1,", r)
    for a, b_ in (("∧", "and"), ("∨", "or"), ("↔", "if and only if"), ("¬ ", "not "), ("¬", "not ")):
        r = r.replace(a, b_)
    return r


def symbols_in(text):
    out, seen = [], set()
    for sym, mean in SHORT:
        if sym in seen:
            continue
        if sym[0].isalpha() or sym.startswith("."):
            hit = re.search(r"(?<![\w.])" + re.escape(sym) + r"(?![\w.])", text)
        else:
            hit = sym in text
        if hit:
            if sym == "∃" and "∃!" in text and text.count("∃") == text.count("∃!"):
                continue
            seen.add(sym)
            out.append(f"<code>{esc(sym)}</code>: {mean}")
    return out


def bullets(items):
    return "<ul>" + "".join(f"<li>{x}</li>" for x in items) + "</ul>" if items else ""


def explain_header(h):
    m = re.match(r"^((?:(?:noncomputable|private|protected)\s+)*)(def|theorem|lemma|abbrev|structure|inductive|class|instance)\s+"
                 r"([^\s(\[{⦃:]+)?(.*)$", h.strip(), re.S)
    if not m:
        return "", []
    mods, kind, name, rest = m.group(1), m.group(2), m.group(3) or "", m.group(4)
    rest = re.sub(r"\s+", " ", rest).strip()
    binders = []
    while rest and rest[0] in BRACKETS:
        j = matching(rest, 0)
        binders.append(rest[:j + 1])
        rest = rest[j + 1:].strip()
    rtype = rest[1:].strip() if rest.startswith(":") else ""
    rtype = re.sub(r"\s*where$", "", rtype)
    what = {"def": f"Starts the <b>definition</b> of <code>{esc(name)}</code>.",
            "abbrev": f"Starts the definition of <code>{esc(name)}</code>, a short name that Lean replaces by its meaning whenever needed.",
            "theorem": f"States a <b>theorem</b> called <code>{esc(name)}</code>. Lean accepts it only if the proof that follows is complete.",
            "lemma": f"States a <b>theorem</b> called <code>{esc(name)}</code>.",
            "structure": f"Defines <code>{esc(name)}</code>, an object made of the named fields listed below.",
            "inductive": f"Defines <code>{esc(name)}</code> by listing all its possible values.",
            "class": f"Defines <code>{esc(name)}</code>, a property of a type that Lean can find automatically.",
            "instance": "Tells Lean that a type has a property, so that Lean can find it automatically."}[kind]
    if "noncomputable" in mods:
        what += (" <code>noncomputable</code>: Lean cannot run this definition as a program (it uses real numbers "
                 "or a choice), but it can reason about it.")
    items = []
    for b in binders:
        o, inner = b[0], b[1:-1].strip()
        if o == "[":
            cls = inner.split()[0] if inner else ""
            items.append(f"<code>{esc(b)}</code>: a requirement that Lean checks by itself"
                         + (f": {CLASSES[cls]}" if cls in CLASSES else "") + ".")
            continue
        k = find_top(inner, ":")
        names, ty = (inner[:k].strip(), inner[k + 1:].strip()) if k >= 0 else (inner, "")
        g = gloss_type(ty)
        word = "inputs" if len(names.split()) > 1 else "input"
        auto = (f" Lean fills {'them' if word == 'inputs' else 'it'} in by itself from the other inputs "
                "(that is what the curly brackets mean).") if o in "{⦃" else ""
        items.append(f"<code>{esc(names)}</code>: {word} of type <code>{esc(ty)}</code>"
                     + (f", that is, {g}" if g else "") + "." + auto)
    if binders:
        what += " Its inputs, in order:" + bullets(items)
    if rtype:
        if kind in ("theorem", "lemma"):
            what += f" After the inputs, the colon gives the statement that is proved: <code>{esc(rtype)}</code>."
        elif rtype == "Prop":
            what += (" After the inputs, <code>: Prop</code> says the result is a <b>statement</b>: for each choice of "
                     "inputs it is true or false.")
        else:
            g = gloss_type(rtype)
            what += f" After the inputs, the colon gives the type of the result: <code>{esc(rtype)}</code>" + (f", {g}" if g else "") + "."
    return what, [name.split(".")[-1]] + [n for b in binders for n in b[1:-1].split(":")[0].split()]


def explain_code(code, rel=None):
    """[(source lines, explanation html)] for a declaration."""
    lines = code.split("\n")
    rows, i, skip = [], 0, set()
    in_struct, mode = False, "def"
    while i < len(lines):
        s = lines[i].strip()
        if not s:
            i += 1
            continue
        if s.startswith("/-"):
            j = i
            while "-/" not in lines[j]:
                j += 1
            text = re.sub(r"^/-[-!]?\s*|\s*-/$", "", " ".join(x.strip() for x in lines[i:j + 1]))
            rows.append((lines[i:j + 1], f"A comment in words, between <code>/--</code> and <code>-/</code>: "
                                         f"<i>{mdi(text)}</i> Lean does not check it; editors show it when you point at the name."))
            i = j + 1
            continue
        if s.startswith("--"):
            rows.append(([lines[i]], "A comment for the reader. Lean ignores it."))
            i += 1
            continue
        if s.startswith("set_option"):
            rows.append(([lines[i]], "Changes a setting of Lean for the next declaration only."))
            i += 1
            continue
        if re.match(r"^(?:(?:noncomputable|private|protected)\s+)*(def|theorem|lemma|abbrev|structure|inductive|class|instance)\b", s):
            j = i
            joined = lines[i]
            while find_top(joined, ":=") < 0 and not re.search(r"\bwhere\s*$", joined) and j + 1 < len(lines):
                j += 1
                joined += "\n" + lines[j]
            k = find_top(joined, ":=")
            head = joined[:k] if k >= 0 else joined
            body = joined[k + 2:].strip() if k >= 0 else ""
            what, names = explain_header(head)
            skip.update(names)
            refs = project_refs(head, skip, rel)
            if refs:
                what += " Names used here:" + bullets(refs)
            kind = re.search(r"\b(def|theorem|lemma|abbrev|structure|inductive|class|instance)\b", head).group(1)
            mode = "tactic" if body.startswith("by") else ("proof" if kind in ("theorem", "lemma", "instance") else "def")
            in_struct = bool(re.search(r"\bwhere\s*$", joined))
            if in_struct:
                what += " <code>where</code> starts the list of fields."
            if k >= 0:
                if body.startswith("by"):
                    what += " <code>:= by</code>: the proof follows, as a list of steps (called <i>tactics</i>) that Lean checks one by one."
                    rest = body[2:].strip()
                    if rest:
                        what += " " + explain_body(rest, skip, rel, mode)
                else:
                    what += " <code>:=</code> means “is defined as”: what follows is the body."
                    if body:
                        what += " " + explain_body(body, skip, rel, mode)
            rows.append((lines[i:j + 1], what))
            i = j + 1
            continue
        if in_struct and re.match(r"^[\w']+\s*:", s):
            j = i
            while j + 1 < len(lines) and lines[j + 1].startswith("    "):
                j += 1
            name, ty = s.split(":", 1)
            g = gloss_type(" ".join(x.strip() for x in lines[i:j + 1]).split(":", 1)[1])
            fr = project_refs(" ".join(lines[i:j + 1]).split(":", 1)[1], skip, rel)
            rows.append((lines[i:j + 1], f"A field called <code>{esc(name.strip())}</code> of type "
                                         f"<code>{esc(' '.join(x.strip() for x in lines[i:j + 1]).split(':', 1)[1].strip())}</code>"
                                         + (f", that is, {g}" if g else "") + "." + (" Names used here:" + bullets(fr) if fr else "")))
            i = j + 1
            continue
        if s.startswith("|"):
            rows.append(([lines[i]], "One of the possible values (or one case)." + " " + explain_body(s[1:], skip, rel, mode)))
            i += 1
            continue
        rows.append(([lines[i]], explain_body(s, skip, rel, mode)))
        i += 1
    return rows


def explain_body(s, skip, rel=None, mode="def"):
    t = re.sub(r"^[·\s]+", "", s)
    first = re.match(r"[a-z_]+", t)
    parts = []
    if s.lstrip().startswith("·"):
        parts.append("<code>·</code> at the start of a line works on the next goal that is still open.")
    if mode == "tactic" and first and first.group(0) in TACTICS and not t.startswith("fun "):
        parts.append(f"<code>{esc(first.group(0))}</code> {TACTICS[first.group(0)]}.")
        more = [f"<code>{esc(x)}</code> {TACTICS[x]}" for x in dict.fromkeys(re.findall(r"(?:;|<;>|by)\s*([a-z_]+)", t))
                if x in TACTICS and x != first.group(0)]
        if more:
            parts.append("Then " + "; ".join(more) + ".")
        if "<;>" in t:
            parts.append("<code>&lt;;&gt;</code> applies the next step to every goal produced by the previous one.")
    else:
        if mode == "def":
            parts.append("The body: the statement itself.")
        elif mode == "proof":
            parts.append("The proof, written directly (without tactics): it builds the proof from facts proved before.")
        else:
            parts.append("A step of the proof.")
        if re.search(r"\bby\b", t):
            tacs = [f"<code>{esc(x)}</code> {TACTICS[x]}" for x in dict.fromkeys(re.findall(r"(?:by|;)\s*([a-z_]+)", t)) if x in TACTICS]
            if tacs:
                parts.append("Inside, <code>by</code> starts a short proof: " + "; ".join(tacs) + ".")
        if mode == "def":
            ra = read_aloud(t)
            if ra:
                parts.append(f"Read aloud, roughly: “{esc(ra)}”.")
    sym = symbols_in(t)
    refs = project_refs(t, skip, rel)
    if sym:
        parts.append("Symbols:" + bullets(sym))
    if refs:
        parts.append("Names:" + bullets(refs))
    return " ".join(parts)


def lines_table(rows, first_line=None):
    out = []
    n = first_line
    for src, what in rows:
        ln = ""
        if n is not None:
            ln = f"{n}" if len(src) == 1 else f"{n}–{n + len(src) - 1}"
            n += len(src)
        out.append(f"<tr><td class=\"ln\">{ln}</td><td class=\"src\"><pre><code>{B.highlight(chr(10).join(src))}</code></pre></td>"
                   f"<td class=\"what\">{what}{syntax_box(chr(10).join(src))}</td></tr>")
    return "<div class=\"table-wrap\"><table class=\"lines\"><thead><tr><th>Line</th><th>Lean</th><th>What it says</th></tr></thead>" \
           f"<tbody>{''.join(out)}</tbody></table></div>"


def decl_section(full, intro):
    found = B.find_decl(full)
    if not found:
        return f"<p class=\"muted\">Lean declaration <code>{esc(full)}</code> not found.</p>"
    rel, line, code, _ = found
    # find_decl drops tag lines; keep line numbers right by numbering only when no tag was inside
    src = B.SOURCES[rel]
    raw = "\n".join(src[line - 1:line - 1 + len(code.split("\n"))])
    num = line if raw == code else None
    return (f"<div class=\"prose\">{intro}<p>File <code>Lean/{esc(rel)}</code>, from line {line}.</p></div>"
            + lines_table(explain_code(code, rel), num))


# ---------------------------------------------------------------- reading Lean's output

def check_inputs(data):
    """Explain the output of #check @Name: the inputs and the result."""
    k = data.find(" : ")
    if k < 0:
        return ""
    ty = re.sub(r"\s+", " ", data[k + 3:])
    parts = split_top(ty, "→")
    items = []
    for p in parts[:-1]:
        if p[0] in "{⦃":
            items.append(f"<code>{esc(p)}</code>: filled in by Lean itself (curly brackets).")
        elif p[0] == "[":
            inner = p[1:-1].strip()
            cls = inner.split()[0] if inner else ""
            items.append(f"<code>{esc(p)}</code>: a requirement Lean checks by itself"
                         + (f": {CLASSES[cls]}" if cls in CLASSES else "") + ".")
        else:
            g = gloss_type(p[1:-1].split(":", 1)[1] if p.startswith("(") and ":" in p else p)
            items.append(f"<code>{esc(p)}</code>: an input you give" + (f"; {g}" if g else "") + ".")
    res = parts[-1]
    tail = ("The last part, <code>Prop</code>, says the result is a statement: true or false for the inputs."
            if res == "Prop" else f"The last part, <code>{esc(res)}</code>, is the type of the result.")
    if not items:
        return f"<p>Lean prints the name, a colon, and its type. {tail}</p>"
    return ("<p>Lean prints the name, a colon, and then its type. The arrows <code>→</code> separate the inputs, "
            "in order:</p>" + bullets(items) + f"<p>{tail} Lean writes <code>Type u_1</code> where the code says "
            "<code>Type*</code>: <code>u_1</code> is a <i>universe level</i>, a technical detail you can ignore.</p>")


def explain_message(cmd, data, severity):
    if severity == "error":
        return "<p>An <b>error</b>: Lean could not accept this line. See the explanation below the output.</p>"
    if cmd.startswith("#check"):
        return check_inputs(data)
    if cmd.startswith("#print axioms"):
        if "does not depend on any axioms" in data:
            return "<p>The proof uses no axioms at all: it follows from the definitions alone.</p>"
        ax = re.findall(r"\[(.*)\]", data)
        ax = [a.strip() for a in ax[0].split(",")] if ax else []
        bad = [a for a in ax if a == "sorryAx"]
        return (f"<p>The proof relies on these axioms: {', '.join('<code>' + esc(a) + '</code>' for a in ax)}. "
                "<code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code> are Lean's three standard "
                "axioms, used by almost all of mathematics in Lean. "
                + ("<b>The list contains <code>sorryAx</code>: the proof is unfinished.</b>" if bad else
                   "The list has no <code>sorryAx</code> (Lean's marker for a missing proof), so the proof is complete.")
                + "</p>")
    if cmd.startswith("#print"):
        kind = data.split()[0] if data else ""
        if kind == "theorem":
            what = "the word <code>theorem</code>, its full name, a colon, and the statement it proves"
        elif kind == "structure":
            what = "the word <code>structure</code>, its full name, and its fields with their types"
        else:
            what = ("the word <code>def</code>, the full name, a colon, the type (the same as for <code>#check</code>), "
                    "then <code>:=</code> and the body. In the body, <code>fun a b … =></code> names the inputs in order, and "
                    "what comes after <code>=></code> is the meaning")
        extra = (" The <code>.{u_1}</code> after the name is a universe level, a technical detail you can ignore."
                 if ".{u" in data.split("\n")[0] else "")
        return (f"<p>Lean prints {what}.{extra} Lean prints it in its own way: full names, and sometimes small "
                "rewritings of the notation, so it can look slightly different from the source above.</p>")
    if cmd.startswith("#eval"):
        return "<p>Lean computes the value and prints it. The quotes show it is a piece of text (a <code>String</code>).</p>"
    return ""


def terminal(msgs, relpath):
    out = []
    for m in msgs:
        d = m["data"].rstrip("\n")
        if m["severity"] == "information":
            out.append(esc(d))
        else:
            kind = m.get("kind", "")
            tag = m["severity"] + (f"({kind})" if kind and kind != "[anonymous]" else "")
            out.append(f"<span class=\"err\">{esc(relpath)}:{m['pos']['line']}:{m['pos']['column']}: {esc(tag)}: {esc(d)}</span>")
    return "<pre class=\"term\"><code>" + "\n".join(out) + "</code></pre>"


# ---------------------------------------------------------------- the example files

def rep_entries():
    text = open(os.path.join(LEAN, "MobilityMatters", "Representatives.lean"), encoding="utf-8").read()
    lines = text.split("\n")
    out = {}
    for i, l in enumerate(lines):
        m = re.match(r"^def (rep_\w+) : Representative :=$", l)
        if m:
            key = re.match(r'\s*⟨"([^"]+)"', lines[i + 1]).group(1)
            out[key] = (m.group(1), i, "\n".join(lines[i - 1:i + 2]))
    return out, lines


REP_ENTRIES, REP_LINES = rep_entries()


def order_names(owner, axis):
    order = B.catalogue.ORDER.get(f"{owner}/{axis}", "")
    return ["MobilityMatters." + x.strip().split(" (")[0] for x in order.split(",") if x.strip()]


def plain(s):
    s = re.sub(r"\$([^$]*)\$", r"\1", s or "")
    s = re.sub(r"\*\*([^*]+)\*\*", r"\1", s)
    return s.replace("-/", "- /")


def example_lines(key, wrong=False):
    """The example file as [(text, explanation or None)]."""
    r = REPS[key]
    a = short("MobilityMatters." + B.atlas_tags[key][0][0])
    rep_name, _, entry = REP_ENTRIES[key]
    spec = short(re.findall(r"``([\w.]+)", entry)[1])
    owner, axis, value = key.split("/")
    thms = [short(n) for n in order_names(owner, axis) if B.find_decl(n)]
    slug = B.slug(owner, axis, value)
    setting = f"catalogued setting `{r['variant']}`" if r.get("variant") else "no catalogued setting yet"
    a_used = a + "X" if wrong else a
    L = [
        ("/-", "<code>/-</code> starts a comment block; it ends with <code>-/</code>. Lean skips everything in between."),
        ("Worked example for one assumption of the Mobility Matters survey.", None),
        ("", None),
        (f"Assumption: {key}", None),
        (f"  {plain(r['label'])}", None),
        (f"Problem: {r['problem_name']}, {setting}", None),
        ("", None),
        ("Run it from the Lean folder with:", None),
        (f"  lake env lean Examples/{slug}.lean", None),
        ("-/", None),
        ("import MobilityMatters.Representatives",
         "Loads the whole formalisation: <code>MobilityMatters.Representatives</code> imports every other file of the "
         "project, and they import Mathlib, Lean's library of mathematics. This is the slow step: Lean reads thousands "
         "of already-compiled files from disk."),
        ("", None),
        ("open MobilityMatters",
         f"Lets us write short names: <code>{esc(a)}</code> instead of <code>MobilityMatters.{esc(a)}</code>."),
        ("", None),
        ("-- Step 1. The assumption: its name and its type.", "A comment (<code>--</code> to the end of the line)."),
        (f"#check @{a_used}",
         f"<code>#check</code> asks Lean for the type of <code>{esc(a)}</code>: what it takes as input and what it gives. "
         "The <code>@</code> asks Lean to show every input, also those it normally fills in by itself."),
        ("", None),
        ("-- Step 2. The assumption: its whole definition.", "A comment."),
        (f"#print {a}", "<code>#print</code> asks Lean to print the whole definition."),
        ("", None),
        ("-- Step 3. The problem: the name and type of its specification.", "A comment."),
        (f"#check @{spec}", f"The type of <code>{esc(spec)}</code>, the Lean specification of the problem."),
        ("", None),
        ("-- Step 4. The problem: its whole specification.", "A comment."),
        (f"#print {spec}", "The whole specification."),
        ("", None),
        ("-- Step 5. The entry that pairs the assumption with the problem.", "A comment."),
        (f"#eval Representatives.{rep_name}.assumption",
         f"<code>#eval</code> computes a value and prints it. <code>Representatives.{esc(rep_name)}</code> is the entry for "
         "this assumption in <code>Representatives.lean</code>; <code>.assumption</code> is its first field."),
        (f"#eval Representatives.{rep_name}.problem", "The field <code>problem</code>: the survey's id of the problem."),
        (f"#eval Representatives.{rep_name}.setting",
         "The field <code>setting</code>: the survey's id of the catalogued setting (empty if there is none)."),
    ]
    if thms:
        L += [("", None),
              ("-- Step 6. The theorems on this axis, and the axioms their proofs use.", "A comment.")]
        for t in thms:
            L.append((f"#print axioms {t}",
                      f"<code>#print axioms</code> lists the basic axioms that the proof of <code>{esc(t)}</code> relies on. "
                      "It is the standard way to confirm that a proof is complete."))
    return L


IMPORT = "import MobilityMatters.Representatives"


def run_batch(name, texts):
    """Run many example files in ONE Lean process and return the messages of each.

    Every example has the same single import, which loads the whole library (about 5 GB and up to a
    minute), so one process per file is slow and fills the memory.  The files are joined under one
    import, each keeping its own line numbers through an offset.  Returns ({key: messages}, seconds)."""
    lines, start = [IMPORT], {}
    for key, text in texts.items():
        assert text.count(IMPORT) == 1, key
        start[key] = len(lines)
        lines += text.replace(IMPORT, "").split("\n")
    path = os.path.join(EX_WRONG, f"batch-{name}.lean")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    t = time.time()
    p = subprocess.run(["lake", "env", "lean", "--json", path], cwd=LEAN, capture_output=True, text=True, env=ENV)
    keys, starts, out = list(start), list(start.values()), {k: [] for k in start}
    for line in p.stdout.splitlines():
        if not line.startswith("{"):
            continue
        m = json.loads(line)
        at = bisect.bisect_left(starts, m["pos"]["line"]) - 1
        if at < 0:
            raise SystemExit(f"Lean could not load the library: {m['data'][:300]}")
        for end in ("pos", "endPos"):
            if m.get(end):
                m[end]["line"] -= starts[at]
        m.pop("fileName", None)
        out[keys[at]].append(m)
    if not p.stdout.strip():
        raise SystemExit("Lean printed nothing: " + p.stderr[-300:])
    return out, round(time.time() - t, 1)


def run_all(keys):
    """{key: result} for every example; only new, changed or failed ones are run again."""
    results, good, bad, digest = {}, {}, {}, {}
    for key in keys:
        slug = B.slug(*key.split("/"))
        g = "\n".join(x for x, _ in example_lines(key)) + "\n"
        b = "\n".join(x for x, _ in example_lines(key, wrong=True)) + "\n"
        path, opath = os.path.join(EX, slug + ".lean"), os.path.join(EX_OUT, slug + ".json")
        h = hashlib.sha256((g + b).encode()).hexdigest()
        if os.path.exists(opath) and os.path.exists(path):
            old = json.load(open(opath, encoding="utf-8"))
            # A cached failure is not reused: it is usually a missing .olean during a concurrent
            # build, not a fault of the example, and it would otherwise stay on the page for good.
            failed = old.get("exit") != 0 or any(m.get("severity") == "error" for m in old.get("messages", [])) \
                or any("object file" in m.get("data", "") for m in old.get("wrong_messages", []))
            if old.get("hash") == h and not failed and open(path, encoding="utf-8").read() == g:
                results[key] = old
                continue
        with open(path, "w", encoding="utf-8") as f:
            f.write(g)
        good[key], bad[key], digest[key] = g, b, h
    if good:
        gm, secs = run_batch("good", good)
        bm, _ = run_batch("wrong", bad)
        for key in good:
            err = [int(any(m["severity"] == "error" for m in ms[key])) for ms in (gm, bm)]
            results[key] = {"hash": digest[key], "messages": gm[key], "seconds": round(secs / len(good), 1),
                            "exit": err[0], "wrong_messages": bm[key], "wrong_exit": err[1]}
            with open(os.path.join(EX_OUT, B.slug(*key.split("/")) + ".json"), "w", encoding="utf-8") as f:
                json.dump(results[key], f, ensure_ascii=False, indent=1)
    print(len(good), "examples run,", len(results) - len(good), "unchanged")
    return results


# ---------------------------------------------------------------- pages

def crumbs(depth, *items):
    up = "../" * depth
    parts = [f"<a href=\"{up}index.html\">Home</a>"] + list(items)
    return "<nav class=\"crumbs\" aria-label=\"Breadcrumb\">" + "<span>›</span>".join(parts) + "</nav>"


def example_page(key, res, axis, val):
    r = REPS[key]
    owner, axid, value = key.split("/")
    slug = B.slug(owner, axid, value)
    is_model = owner in models
    model = models[owner] if is_model else models[problems[owner]["model"]]
    a_full = "MobilityMatters." + B.atlas_tags[key][0][0]
    rep_name, rep_i, entry = REP_ENTRIES[key]
    spec_full = re.findall(r"``([\w.]+)", entry)[1]
    thms = [n for n in order_names(owner, axid) if B.find_decl(n)]
    L = example_lines(key)
    title = val.get("label", value)
    title_plain = re.sub(r"\$([^$]*)\$", r"\1", title)
    rel = f"Examples/{slug}.lean"

    b = [crumbs(1, "<a href=\"index.html\">Worked examples</a>",
                f"<span>{esc(model['name'] if is_model else problems[owner]['name'])}</span>",
                f"<span>{esc(axis['name'])}</span>")]
    b.append(f"<header class=\"page-head\"><div class=\"eyebrow\">Worked example · {esc(axis['name'])}</div><h1>{mdi(title)}</h1>"
             f"<p class=\"lede\">One assumption, one problem, one small Lean file: every line of Lean code, what Lean prints, "
             f"and what to expect at each step. The problem is <b>{esc(r['problem_name'])}</b>.</p>"
             "<nav class=\"toc\" aria-label=\"Contents\"><a href=\"#start\">Start here</a><a href=\"#survey\">The survey</a>"
             "<a href=\"#lean-assumption\">Assumption in Lean</a><a href=\"#lean-problem\">Problem in Lean</a>"
             "<a href=\"#pairing\">The pairing</a>" + ("<a href=\"#theorems\">Theorems</a>" if thms else "")
             + "<a href=\"#file\">The example file</a><a href=\"#output\">The output</a><a href=\"#expect\">What to expect</a></nav></header>")

    # 1. start here
    b.append("<section class=\"doc-section\" id=\"start\"><header><div class=\"step\">1 · Start here</div><h2>What this page shows</h2></header>"
             "<div class=\"prose\"><p><b>Lean</b> is a programming language in which you can write mathematical definitions "
             "and proofs, and the computer checks them. In this project, every assumption of the Mobility Matters survey "
             "is written as a Lean definition, and every problem of the survey as a Lean specification. "
             "If you have not read it yet, start with <a href=\"../lean-intro.html\">How the assumptions are built in Lean</a>.</p>"
             "<p>This page follows one assumption from start to end:</p><ol>"
             "<li>what the survey says about the assumption and about the problem chosen for it;</li>"
             "<li>the Lean code of the assumption, of the problem, of the entry that pairs them, and of the theorems on the axis, line by line;</li>"
             f"<li>a small Lean file, <code>Lean/{esc(rel)}</code>, that asks Lean about all of these;</li>"
             "<li>what Lean prints when you run that file, message by message;</li>"
             "<li>what to expect at each step, including what happens when something is wrong.</li></ol></div></section>")

    # 2. the survey
    var_html = ""
    if r.get("variant"):
        var_html = (f"<h3>The catalogued setting: {mdi(r['variant_title'])}</h3><div class=\"prose\">{md(r.get('variant_summary', ''))}"
                    + ("<p>This setting states the assumption.</p>" if r.get("explicit") else
                       "<p>This setting does not state anything on this axis, so it makes the level-0 assumption.</p>")
                    + f"</div><p class=\"muted\"><a href=\"{B.problem_link(r['problem'], r['variant'])}\">This setting in the survey</a>.</p>")
    else:
        var_html = ("<p class=\"muted\">No catalogued setting of the survey makes this assumption yet, so the problem "
                    f"used here is the one this axis belongs to. <a href=\"{B.problem_link(r['problem'])}\">The problem in the survey</a>.</p>")
    b.append(f"<section class=\"doc-section\" id=\"survey\"><header><div class=\"step\">2 · The survey</div><h2>The assumption and the problem</h2></header>"
             f"<div class=\"card\"><div class=\"eyebrow\">Assumption · level {val.get('level', 0)} of the axis <i>{esc(axis['name'])}</i> "
             f"of {esc(model['name'] if is_model else problems[owner]['name'])}</div>"
             f"<div class=\"prose\">{md(val.get('definition', ''))}</div>"
             f"<p class=\"muted\">More on this assumption, its axis and every problem that uses it: "
             f"<a href=\"../assumptions/a/{slug}.html\">its page in the index of assumptions</a>.</p></div>"
             f"<div class=\"card\"><div class=\"eyebrow\">Problem</div><h3>{esc(r['problem_name'])}</h3>"
             f"<div class=\"prose\">{md(r.get('statement', ''))}</div>{var_html}</div></section>")

    # 3. assumption in Lean
    b.append("<section class=\"doc-section\" id=\"lean-assumption\"><header><div class=\"step\">3 · The assumption in Lean</div>"
             f"<h2><code>{esc(short(a_full))}</code></h2></header>"
             + decl_section(a_full, "<p>The assumption is a Lean definition. The table explains it line by line. "
                                    f"In the source, the line just above it is the tag <code>-- atlas: {esc(key)}</code>, "
                                    "which links the definition to the survey.</p>")
             + "</section>")

    # 4. problem in Lean
    b.append("<section class=\"doc-section\" id=\"lean-problem\"><header><div class=\"step\">4 · The problem in Lean</div>"
             f"<h2><code>{esc(short(spec_full))}</code></h2></header>"
             + decl_section(spec_full, "<p>The <b>specification</b> of a problem says, as a Lean statement, what the "
                                       "entities must achieve. The source tags it with "
                                       f"<code>-- problem: {esc(r['problem'])}</code>.</p>")
             + "</section>")

    # 5. the pairing
    rows = [([REP_LINES[rep_i - 1]], "A comment in words that names the assumption, the problem and the setting."),
            ([REP_LINES[rep_i]], f"Defines <code>{esc(rep_name)}</code>, of type <code>Representative</code>: a record with five fields, "
                                 "defined at the top of the same file."),
            ([REP_LINES[rep_i + 1]], "The five fields, in order, between <code>⟨</code> and <code>⟩</code>:" + bullets([
                "the survey's id of the assumption, as text;",
                "the Lean name of its definition. The double backquote <code>``</code> makes Lean look the name up: "
                "if no definition has that name, the file does not compile;",
                "the survey's id of the problem;",
                "the survey's id of the catalogued setting (empty if there is none);",
                "the Lean name of the problem's specification, also looked up by Lean."]))]
    b.append("<section class=\"doc-section\" id=\"pairing\"><header><div class=\"step\">5 · The pairing</div><h2>One entry in <code>Representatives.lean</code></h2></header>"
             "<div class=\"prose\"><p>The file <code>Lean/MobilityMatters/Representatives.lean</code> has one entry for each of the "
             f"{len(REP_ENTRIES)} assumptions. It is written by the script <code>Lean/scripts/representatives.py</code> from the survey's data. "
             f"At the end of the file, the theorem <code>all_length</code> checks that the list of entries has length {len(REP_ENTRIES)}.</p></div>"
             + lines_table(rows, rep_i) + "</section>")

    # 6. theorems
    if thms:
        tb = "".join(f"<h3><code>{esc(short(t))}</code></h3>" + decl_section(t, "") for t in thms)
        b.append("<section class=\"doc-section\" id=\"theorems\"><header><div class=\"step\">6 · Theorems on the axis</div>"
                 "<h2>What Lean proves about this axis</h2></header>"
                 "<div class=\"prose\"><p>The survey orders the assumptions of an axis by level. These theorems check that order "
                 "on the Lean definitions, for example that a stronger assumption implies a weaker one. Every proof "
                 "after <code>:=</code> is checked by Lean.</p></div>" + tb + "</section>")

    # 7. the example file
    rows, in_comment = [], False
    for n, (text, what) in enumerate(L, 1):
        if in_comment:
            rows[-1][1].append(text)
            in_comment = text != "-/"
            continue
        if not text.strip():
            continue
        rows.append([n, [text], what, None])
        in_comment = text == "/-"
    trs = []
    for n, src, what, _ in rows:
        if what is None:
            continue
        ln = f"{n}" if len(src) == 1 else f"{n}–{n + len(src) - 1}"
        trs.append(f"<tr><td class=\"ln\">{ln}</td><td class=\"src\"><pre><code>{B.highlight(chr(10).join(src))}</code></pre></td>"
                   f"<td class=\"what\">{what}{syntax_box(chr(10).join(src))}</td></tr>")
    full = "\n".join(t for t, _ in L)
    b.append(f"<section class=\"doc-section\" id=\"file\"><header><div class=\"step\">{7 if thms else 6} · The example file</div><h2><code>Lean/{esc(rel)}</code></h2></header>"
             "<div class=\"prose\"><p>This file does not prove anything new. It asks Lean questions about the code above. "
             "Lines that start with <code>#</code> are <b>commands</b>: each one makes Lean print a message. "
             "Here is the whole file:</p></div>"
             f"<pre><code>{B.highlight(full)}</code></pre>"
             "<div class=\"prose\"><p>And line by line (empty lines are left out):</p></div>"
             "<div class=\"table-wrap\"><table class=\"lines\"><thead><tr><th>Line</th><th>Lean</th><th>What it does</th></tr></thead>"
             f"<tbody>{''.join(trs)}</tbody></table></div></section>")

    # 8. output
    msgs = res["messages"]
    by_line = {}
    for m in msgs:
        by_line.setdefault(m["pos"]["line"], []).append(m)
    blocks = []
    for n, (text, _) in enumerate(L, 1):
        if not text.startswith("#"):
            continue
        for m in by_line.get(n, []):
            blocks.append(f"<div class=\"card\"><div class=\"muted\">Line {n}</div><pre><code>{B.highlight(text)}</code></pre>"
                          f"<div class=\"eyebrow\">Lean prints</div><pre><code>{esc(m['data'].rstrip())}</code></pre>"
                          f"{explain_message(text, m['data'], m['severity'])}"
                          f"{syntax_box(m['data']) if m['severity'] == 'information' and not text.startswith(('#eval', '#print axioms')) else ''}</div>")
    errors = [m for m in msgs if m["severity"] == "error"]
    ncmd = sum(1 for t, _ in L if t.startswith("#"))
    b.append(f"<section class=\"doc-section\" id=\"output\"><header><div class=\"step\">{8 if thms else 7} · The output</div><h2>What Lean prints</h2></header>"
             "<div class=\"prose\"><p>In a terminal, go to the <code>Lean</code> folder and type:</p></div>"
             f"<pre class=\"term\"><code>lake env lean {esc(rel)}</code></pre>"
             "<div class=\"prose\"><p><code>lake</code> is Lean's build tool; <code>lake env</code> runs a command with the "
             "project's libraries available; <code>lean</code> checks the file and prints its messages. "
             f"This is the complete output, recorded from a real run ({res['seconds']} seconds on the computer that built this page):</p></div>"
             + terminal(msgs, rel)
             + f"<div class=\"prose\"><p>There are {len(msgs)} messages, one for each of the {ncmd} commands, "
             + ("and no errors." if not errors else f"and {len(errors)} error(s).")
             + " Here they are one by one, with what each means:</p></div>" + "".join(blocks) + "</section>")

    # 9. what to expect
    wm = [m for m in res["wrong_messages"] if m["severity"] == "error"]
    a_short = short(a_full)
    wrong_html = ""
    if wm:
        w = wm[0]
        wrong_html = (f"<p>Suppose you make a typo on line {w['pos']['line']} and write <code>#check @{esc(a_short)}X</code>. "
                      "This is what Lean prints for that line (also recorded from a real run):</p>"
                      + terminal([w], rel)
                      + f"<p>The message starts with the file name, the line ({w['pos']['line']}) and the column "
                        f"({w['pos']['column']}, counted from 0) where the problem is, then the word <code>error</code> and "
                        "the reason: no definition has that name. The other commands still print their messages. "
                        "The same check protects <code>Representatives.lean</code>: there, a wrong name stops the whole project from building.</p>")
    b.append(f"<section class=\"doc-section\" id=\"expect\"><header><div class=\"step\">{9 if thms else 8} · What to expect</div><h2>What happens, and when</h2></header>"
             "<ol class=\"expect\">"
             "<li><h3>Once: when you set up the project</h3><div class=\"prose\">"
             "<p>Install Lean with <code>elan</code> (Lean's installer). Then, in the <code>Lean</code> folder, run "
             "<code>lake exe cache get</code>, which downloads the compiled Mathlib library (several gigabytes), and "
             "<code>lake build</code>, which checks every file of the project. When the build ends, the last line is</p>"
             f"<pre class=\"term\"><code>{esc(BUILD_LAST)}</code></pre>"
             "<p>A line starting with <code>warning:</code> may appear before it: a remark about how the files import Mathlib. "
             "It does not affect any definition or proof.</p></div></li>"
             "<li><h3>Each time: when you run the example file</h3><div class=\"prose\">"
             f"<p>The command takes a few seconds ({res['seconds']} seconds here). Almost all of that time is spent on "
             "line 11, loading the compiled project and Mathlib; the commands themselves are answered almost instantly. "
             "The messages then appear all at once, in the order of the lines.</p></div></li>"
             "<li><h3>When everything is right</h3><div class=\"prose\">"
             "<p>Every message is plain information, as in the output above. No line starts with the file name and "
             "<code>error</code>."
             + (" Each <code>#print axioms</code> lists only <code>propext</code>, <code>Classical.choice</code> and "
                "<code>Quot.sound</code> (or no axioms at all), and never <code>sorryAx</code>." if thms else "")
             + "</p></div></li>"
             f"<li><h3>When a name is wrong</h3><div class=\"prose\">{wrong_html}</div></li>"
             "<li><h3>When you open the file in an editor</h3><div class=\"prose\">"
             "<p>In VS Code with the Lean 4 extension, open the <code>Lean</code> folder and then this file. While the "
             "project loads, an orange bar marks the lines not yet checked. Then click on a line that starts with "
             "<code>#</code>: the <i>Lean Infoview</i> panel shows the same message as above. Point at a name to see its "
             "comment in words.</p></div></li>"
             "</ol></section>")
    return layout.page(f"{title_plain} · worked example", "\n".join(b), root="../",
                       active="lean-intro", head_extra=B.page_head(EXAMPLES_CSS))


def examples_index(keys):
    b = [crumbs(1, "<span>Worked examples</span>")]
    b.append("<header class=\"page-head\"><div class=\"eyebrow\">Mobility Matters · Lean</div><h1>Worked examples</h1>"
             f"<p class=\"lede\">One worked example for each of the {len(REP_ENTRIES)} assumptions: the assumption, one problem chosen for it, "
             "a small Lean file, and what Lean prints when you run it.</p>"
             "<p>New to Lean? Start with <a href=\"../lean-intro.html\">How the assumptions are built in Lean</a>.</p></header>")
    b.append("<div class=\"controls\"><label for=\"q\" class=\"eyebrow\">Filter</label>"
             "<input id=\"q\" type=\"search\" placeholder=\"Filter by assumption, axis or problem\"></div>")

    def block(owner, axis):
        rows = []
        for v in sorted(axis["values"], key=lambda v: v.get("level", 0)):
            k = f"{owner}/{axis['id']}/{v['id']}"
            if k not in REP_ENTRIES:
                continue
            r = REPS[k]
            rows.append(f"<tr data-text=\"{esc((axis['name'] + ' ' + v.get('label', '') + ' ' + r['problem_name']).lower())}\">"
                        f"<td class=\"lvl\">{v.get('level', 0)}</td>"
                        f"<td><a href=\"{B.slug(owner, axis['id'], v['id'])}.html\">{mdi(v.get('label', v['id']))}</a></td>"
                        f"<td>{esc(r['problem_name'])}" + (f" <span class=\"muted\">· {mdi(r['variant_title'])}</span>" if r.get('variant') else "")
                        + "</td></tr>")
        if not rows:
            return ""                      # no example yet for this axis
        return (f"<div class=\"idx-axis\"><h3>{esc(axis['name'])}</h3><div class=\"table-wrap\"><table><thead><tr><th>Level</th>"
                "<th>Assumption</th><th>Problem (catalogued setting)</th></tr></thead>"
                f"<tbody>{''.join(rows)}</tbody></table></div></div>")

    for m in B.MODEL_ORDER:
        b.append(f"<section class=\"doc-section\"><header><div class=\"step\">Model</div><h2>{esc(models[m]['name'])}</h2></header>"
                 + "".join(block(m, a) for a in models[m]["axes"]) + "</section>")
    b.append("<section class=\"doc-section\"><header><div class=\"step\">Problem-specific axes</div><h2>Axes that belong to one problem</h2></header>")
    for pid, pr in sorted(problems.items(), key=lambda x: x[1]["name"]):
        if pr.get("axes"):
            blocks = "".join(block(pid, a) for a in pr["axes"])
            if blocks:
                b.append(f"<h3 style=\"margin-top:10px\">{esc(pr['name'])}</h3>" + blocks)
    b.append("</section>")
    b.append("""<script>
(function(){var q=document.getElementById('q');q.addEventListener('input',function(){
var w=q.value.trim().toLowerCase().split(/\\s+/).filter(Boolean);
document.querySelectorAll('tr[data-text]').forEach(function(tr){var t=tr.getAttribute('data-text');
tr.hidden=!w.every(function(x){return t.indexOf(x)>=0;});});
document.querySelectorAll('.idx-axis').forEach(function(d){d.hidden=!d.querySelector('tr[data-text]:not([hidden])');});});})();
</script>""")
    return layout.page("Worked examples", "\n".join(b), root="../",
                       active="lean-intro", head_extra=B.page_head(EXAMPLES_CSS))


def raw_lines(rel, start, end):
    return B.SOURCES[rel][start - 1:end]


def raw_decl(full):
    """Source lines of a declaration including its tag lines: (rel, first line, lines)."""
    rel, line, code, _ = B.find_decl(full)
    src = B.SOURCES[rel]
    first = line
    while first > 1 and re.match(r"^-- (atlas|problem):", src[first - 2]):
        first -= 1
    i = line - 1
    while i < len(src) and src[i].strip():
        i += 1
    return rel, first, src[first - 1:i]


def intro_page(example_res):
    ssync = "MobilityMatters.Schedule.IsSSync"
    fsync = "MobilityMatters.Schedule.IsFSync"
    thm = "MobilityMatters.Schedule.IsFSync.isSSync"
    spec = "MobilityMatters.Specs.GathersPlane"
    key = "mobile-robots-in-the-plane/scheduler/ssync"
    model = models["mobile-robots-in-the-plane"]
    axis = next(a for a in model["axes"] if a["id"] == "scheduler")
    vals = {v["id"]: v for v in axis["values"]}

    def code_rows(full, tag_note=True):
        rel, first, src = raw_decl(full)
        rows = []
        for l in src:
            if re.match(r"^-- (atlas|problem):", l):
                rows.append(([l], "The <b>tag</b>: a comment that names the survey's model (or problem), axis and assumption "
                                  "(or the survey's problem). Lean ignores it; the scripts of the project read it to connect the "
                                  "code to the survey."))
        code = "\n".join(l for l in src if not re.match(r"^-- (atlas|problem):", l))
        rows += explain_code(code, rel)
        return (f"<p class=\"muted\">File <code>Lean/{esc(rel)}</code>, from line {first}.</p>" + lines_table(rows, first))

    basic = B.SOURCES["MobilityMatters/Basic.lean"]
    cls_start = next(i for i, l in enumerate(basic) if l.startswith("class AtlasAxis")) + 1
    cls = basic[cls_start - 2:cls_start + 4]
    al = next(i for i, l in enumerate(basic) if l.startswith("def AssumesLess")) + 1
    al_src = basic[al - 3:al]

    rep_name, rep_i, _ = REP_ENTRIES[key]
    AL = next(i for i, l in enumerate(REP_LINES) if l.startswith("theorem all_length"))
    res = example_res[key]
    slug = B.slug(*key.split("/"))

    b = [crumbs(0, "<span>How the assumptions are built in Lean</span>")]
    b.append("\n<p class=\"eyebrow\">Mobility Matters · Lean · introduction</p>\n"
             "<h1>How the assumptions are built in Lean</h1>\n"
             "<p class=\"lede\">From the survey's assumptions to code that a computer checks, starting from zero. "
             "No knowledge of Lean is needed.</p>\n"
             "<nav class=\"toc\" aria-label=\"Contents\"><a href=\"#lean\">What Lean is</a><a href=\"#map\">The plan</a>"
             "<a href=\"#s1\">An assumption</a><a href=\"#s2\">Levels</a><a href=\"#s3\">A problem</a>"
             "<a href=\"#s4\">The pairing</a><a href=\"#s5\">Checking it all</a><a href=\"#s6\">Running an example</a>"
             "<a href=\"#symbols\">Symbols</a></nav>")

    b.append("<section class=\"doc-section\" id=\"lean\"><header><div class=\"step\">0 · Basics</div><h2>What Lean is</h2></header><div class=\"prose\">"
             "<p><b>Lean</b> is a programming language for mathematics. You write a definition or a theorem in a file, and Lean "
             "checks it: every name must exist, every expression must have the right type, and every proof must be complete. "
             "If anything is wrong, Lean reports an error and points to the line.</p>"
             "<p>A Lean file is plain text. It is made of <b>declarations</b>, each starting with a keyword: "
             "<code>def</code> for a definition, <code>theorem</code> for a theorem with its proof, <code>structure</code> "
             "for a record with named fields. Text after <code>--</code>, or between <code>/-</code> and <code>-/</code>, "
             "is a comment for people; Lean skips it.</p>"
             "<p><b>Mathlib</b> is Lean's library of mathematics (numbers, sets, graphs, geometry). This project builds on it. "
             "<b>Lake</b> is Lean's build tool: it checks all the files of a project in the right order.</p>"
             "<p>The most important idea: in Lean, a <b>statement</b> is a value of type <code>Prop</code>. A definition that "
             "ends in <code>: Prop</code> is a statement that depends on its inputs, true for some inputs and false for others. "
             "This is exactly what an assumption is: a situation either satisfies it or does not.</p></div></section>")

    b.append("<section class=\"doc-section\" id=\"syntax\"><header><div class=\"step\">0b · Basics</div><h2>Reading Lean: spaces, dots and brackets</h2></header>"
             "<div class=\"prose\"><p>Lean looks unusual at first because it writes a few very common things differently from school "
             "mathematics. The most important one: <b>a space means “apply a function”</b>. In the definition of SSYNC below, "
             "<code>σ</code> is a schedule: a function that takes a round number <code>t</code> and gives the set of robots active in that "
             "round. Mathematics writes that set as σ(t); Lean writes <code>σ t</code>.</p>"
             "<p>Why? In Lean every function takes its inputs <i>one at a time</i>. The positions of the robots, for example, are a function "
             "<code>c</code> of a round and a robot. Lean treats it as a function that takes a round <code>t</code> and gives back another "
             "function, <code>c t</code>, which takes a robot <code>i</code> and gives its position. So <code>c t i</code> means "
             "<code>(c t) i</code>, which mathematics would write c(t)(i) or c(t, i). Writing a space instead of brackets keeps long "
             "formulas readable. Brackets are still used, but only to group: <code>(σ t).Nonempty</code> says that the set "
             "<code>σ t</code> is non-empty.</p></div>"
             "<div class=\"table-wrap\"><table><thead><tr><th>Lean</th><th>Mathematics</th><th>Read as</th></tr></thead><tbody>"
             "<tr><td><code>σ t</code></td><td>σ(t)</td><td>σ applied to t: the robots active in round t</td></tr>"
             "<tr><td><code>c t i</code></td><td>c(t)(i)</td><td>the position of robot i in round t</td></tr>"
             "<tr><td><code>level a = 0</code></td><td>level(a) = 0</td><td>applying comes first, then <code>=</code></td></tr>"
             "<tr><td><code>(σ t).Nonempty</code></td><td>σ(t) ≠ ∅</td><td>dot notation: the property <code>Nonempty</code> of the set σ t</td></tr>"
             "<tr><td><code>σ.Fair</code></td><td>Fair(σ)</td><td>dot notation: the property <code>Fair</code> of σ</td></tr>"
             "<tr><td><code>(σ : RoundSchedule A)</code></td><td>σ ∈ RoundSchedule(A)</td><td>σ has type RoundSchedule A</td></tr>"
             "<tr><td><code>fun t => σ t</code></td><td>t ↦ σ(t)</td><td>the function sending t to σ t</td></tr>"
             "<tr><td><code>∀ t ≥ T, P</code></td><td>for all t ≥ T, P</td><td>for every t with t ≥ T, P holds</td></tr>"
             "<tr><td><code>∃ T p, P</code></td><td>there exist T and p with P</td><td>several variables at once</td></tr>"
             "</tbody></table></div>"
             "<div class=\"prose\"><p>Next to every piece of Lean code on these pages there is a box marked "
             "<span style=\"display:inline-grid;place-items:center;width:20px;height:20px;border-radius:50%;border:1.5px solid var(--accent);color:var(--accent);font-weight:700;font-size:.8rem\">?</span> "
             "<i>Why is it written like this?</i> Click it to see the syntax of that piece of code explained, with examples taken from the code itself.</p></div></section>")

    b.append("<section class=\"doc-section\" id=\"map\"><header><div class=\"step\">The plan</div><h2>From the survey to Lean</h2></header>"
             f"<div class=\"prose\">{B.BASIC_DAG}{B.how_axes(models[B.MODEL_ORDER[0]])}"
             "<p>Each part of the survey becomes one kind of Lean code:</p></div>"
             "<div class=\"table-wrap\"><table class=\"map\"><thead><tr><th>In the survey</th><th>In Lean</th><th>Where</th></tr></thead><tbody>"
             "<tr><td>Model</td><td>A folder of Lean files</td><td><code>Graphs/</code>, <code>Plane/</code>, <code>Matter/</code>, "
             "<code>Search/</code>, and <code>Common/Schedule.lean</code> for schedulers shared by several models</td></tr>"
             "<tr><td>Assumption (a value of an axis)</td><td>One definition, usually ending in <code>: Prop</code>, with the tag "
             "<code>-- atlas: model/axis/value</code> above it</td><td>the model's files; <code>Problems/</code> for axes of one problem</td></tr>"
             "<tr><td>Levels of an axis</td><td>The class <code>AtlasAxis</code>, and theorems that a stronger assumption implies a weaker one</td>"
             "<td><code>Basic.lean</code>, and next to the definitions</td></tr>"
             "<tr><td>Problem</td><td>A <b>specification</b>: a definition saying what the entities must achieve, tagged "
             "<code>-- problem: id</code></td><td><code>Specs/</code> (and <code>Problems/Exploration.lean</code>)</td></tr>"
             "<tr><td>Catalogued setting</td><td>An entry pairing an assumption with a problem and one of its settings</td>"
             "<td><code>Representatives.lean</code></td></tr>"
             "</tbody></table></div>"
             "<div class=\"prose\"><p>The rest of this page follows one assumption through every row of this table: "
             f"<b>{mdi(vals['ssync']['label'])}</b>, on the axis <i>{esc(axis['name'])}</i> of the model "
             f"<i>{esc(model['name'])}</i>.</p></div></section>")

    b.append("<section class=\"doc-section\" id=\"s1\"><header><div class=\"step\">Step 1</div><h2>An assumption is a definition</h2></header>"
             f"<div class=\"prose\"><p>The survey's definition: {mdi(vals['ssync'].get('definition', ''))}</p>"
             "<p>In Lean, the robots are activated in <i>rounds</i>. A schedule <code>σ</code> says, for each round "
             "<code>t</code>, which set of robots <code>σ t</code> is active. The assumption is a statement about the schedule:</p></div>"
             + code_rows(ssync)
             + f"<div class=\"prose\"><p>The level-2 assumption of the same axis, {mdi(vals['fsync']['label'])}, is another "
             "definition next to it:</p></div>" + code_rows(fsync) + "</section>")

    b.append("<section class=\"doc-section\" id=\"s2\"><header><div class=\"step\">Step 2</div><h2>Levels: stronger assumptions imply weaker ones</h2></header>"
             "<div class=\"prose\"><p>The survey gives every assumption a level. In <code>Basic.lean</code> an axis is "
             "described by the class <code>AtlasAxis</code>: every value has a level, and exactly one value, the one that "
             "assumes nothing, has level 0.</p></div>"
             f"<p class=\"muted\">File <code>Lean/MobilityMatters/Basic.lean</code>, from line {cls_start - 1}.</p>"
             + lines_table(explain_code("\n".join(cls)), cls_start - 1)
             + "<div class=\"prose\"><p>Then “setting <code>b</code> assumes at least as much as <code>a</code>” is defined, and "
             "the file proves that this is an order (it is reflexive, transitive and antisymmetric):</p></div>"
             + lines_table(explain_code("\n".join(al_src)), al - 2)
             + "<div class=\"prose\"><p>For the definitions of one axis, the order becomes a theorem: the stronger "
             "assumption implies the weaker one. A schedule where every robot is active in every round is in particular "
             "a schedule where a non-empty, fair set is active:</p></div>"
             + code_rows(thm)
             + "<div class=\"prose\"><p>This is why an algorithm proved under a weaker assumption also works under a stronger one.</p></div></section>")

    b.append("<section class=\"doc-section\" id=\"s3\"><header><div class=\"step\">Step 3</div><h2>A problem is a specification</h2></header>"
             f"<div class=\"prose\"><p>The survey's problem <b>{esc(problems['gathering']['name'])}</b>: "
             f"{mdi(problems['gathering'].get('summary', ''))}</p>"
             "<p>Its specification says what the robots must achieve. A configuration <code>Config n</code> gives the "
             "position of each of the <code>n</code> robots, and <code>c t</code> is the configuration at round <code>t</code>:</p></div>"
             + code_rows(spec)
             + "<div class=\"prose\"><p>Every one of the survey's 51 problems has such a specification in <code>Lean/MobilityMatters/Specs/</code>. "
             "The proof explained on <a href=\"proof.html\">Two robots never meet</a> shows that, under SSYNC, two robots "
             "cannot always achieve this specification.</p></div></section>")

    r = REPS[key]
    rows = [([REP_LINES[rep_i - 1]], "A comment in words."),
            ([REP_LINES[rep_i]], f"Defines the entry <code>{esc(rep_name)}</code>, a record of type <code>Representative</code>."),
            ([REP_LINES[rep_i + 1]], "Its five fields: the survey's id of the assumption, the Lean name of its definition, "
                                     "the survey's id of the problem, the id of the catalogued setting, and the Lean name of "
                                     "the problem's specification. The double backquote <code>``</code> makes Lean look a name up, "
                                     "so a misspelt name is an error.")]
    b.append("<section class=\"doc-section\" id=\"s4\"><header><div class=\"step\">Step 4</div><h2>One problem for each assumption</h2></header>"
             "<div class=\"prose\"><p>To see each assumption at work, the project pairs it with one problem: a catalogued "
             "setting of that problem that makes the assumption. The script <code>Lean/scripts/representatives.py</code> "
             "chooses it from the survey's data (it prefers settings that state the assumption, then the problem's standard "
             f"setting) and writes one entry per assumption. For SSYNC it chose <b>{esc(r['problem_name'])}</b>, setting "
             f"<i>{mdi(r['variant_title'])}</i>:</p></div>"
             + lines_table(rows, rep_i)
             + f"<div class=\"prose\"><p>At the end of the file, a theorem checks that there are {len(REP_ENTRIES)} entries, one for every "
             "assumption of the survey:</p></div>"
             + lines_table(explain_code("\n".join(REP_LINES[AL - 2:AL + 1])), AL - 1)
             + "<p class=\"muted\">For 14 assumptions no catalogued setting exists yet; their entry uses the problem the axis belongs to "
             "(or a problem of the model) with an empty setting.</p></section>")

    b.append("<section class=\"doc-section\" id=\"s5\"><header><div class=\"step\">Step 5</div><h2>Lean checks everything</h2></header>"
             "<div class=\"prose\"><p>In the <code>Lean</code> folder, the command <code>lake build</code> checks every file. "
             "The project, together with the part of Mathlib it uses, is 9037 files (<i>jobs</i>). These are the last lines "
             "of a real run:</p></div>"
             f"<pre class=\"term\"><code>{esc(BUILD_TAIL)}</code></pre>"
             "<div class=\"prose\"><ul>"
             "<li><code>⚠ [9020/9037] Replayed MobilityMatters.Basic</code>: file 9020 of 9037 was already checked, and Lean replays "
             "its messages; the <code>⚠</code> means one of them is a warning.</li>"
             "<li><code>warning: … consider adding `module` …</code>: a remark about a newer way of importing Mathlib. It does "
             "not change any definition or proof.</li>"
             "<li><code>Build completed successfully</code>: every definition is well formed, every name exists, and every proof is complete. "
             "If something were wrong, the last line would say the build failed, after an <code>error:</code> message naming the file and line.</li>"
             "</ul><p>The first time, the build takes a while: <code>lake exe cache get</code> first downloads the compiled "
             "Mathlib (several gigabytes) so that Mathlib does not have to be checked again. After that, a build where nothing changed "
             "takes a few seconds.</p></div></section>")

    b.append("<section class=\"doc-section\" id=\"s6\"><header><div class=\"step\">Step 6</div><h2>Running an example</h2></header>"
             "<div class=\"prose\"><p>For each assumption there is a small file in <code>Lean/Examples/</code> that asks Lean about "
             "the assumption, its problem and the theorems on its axis. You run it with</p></div>"
             f"<pre class=\"term\"><code>lake env lean Examples/{esc(slug)}.lean</code></pre>"
             f"<div class=\"prose\"><p>and Lean prints, after a few seconds ({res['seconds']} here):</p></div>"
             + terminal(res["messages"], f"Examples/{slug}.lean")
             + f"<div class=\"prose\"><p>Every line of that file and every message is explained on its worked example page: "
             f"<a href=\"examples/{esc(slug)}.html\">{mdi(vals['ssync']['label'])}</a>. "
             f"<a href=\"examples/index.html\">All {len(REP_ENTRIES)} worked examples</a>.</p></div></section>")

    b.append("<section class=\"doc-section\" id=\"symbols\"><header><div class=\"step\">Reference</div><h2>Symbols you will meet</h2></header>"
             + B.symbol_table(" ".join(s for s, _ in B.SYMBOLS)) + "</section>")
    b.append("<section class=\"doc-section\"><header><div class=\"step\">Next</div><h2>Where to go next</h2></header><div class=\"prose\"><ul>"
             "<li><a href=\"examples/index.html\">Worked examples</a>: one per assumption.</li>"
             "<li><a href=\"assumptions/index.html\">Index of assumptions</a>: every assumption with the problems that use it.</li>"
             "<li><a href=\"proof.html\">Two robots never meet</a>: a complete Lean proof, explained.</li>"
             f"<li><a href=\"{SURVEY}\">The Mobility Matters survey</a>.</li></ul></div></section>")
    body = "\n".join(b)
    # the shared design: plain sections, their titles as eyebrows, no boxes of their own
    body = body.replace('<section class="doc-section"', "<section")
    body = re.sub(r'<div class="step">(.*?)</div>', r'<p class="eyebrow">\1</p>', body)
    return layout.page("How the assumptions are built in Lean", body, root="",
                       active="lean-intro", head_extra="<style>" + INTRO_CSS + "</style>")


def build_tail():
    p = subprocess.run(["lake", "build"], cwd=LEAN, capture_output=True, text=True, env=ENV)
    lines = [l for l in (p.stdout + p.stderr).strip().split("\n") if l.strip()]
    return "\n".join(lines[-3:]), lines[-1]


def main():
    global BUILD_TAIL, BUILD_LAST
    for d in (EX, EX_OUT, EX_WRONG, SITE_EX):
        os.makedirs(d, exist_ok=True)
    BUILD_TAIL, BUILD_LAST = build_tail()
    every = [f"{o}/{a['id']}/{v['id']}" for o, a in B.axes_index() for v in a["values"]]
    # The examples exist for the assumptions the Lean project has a representative for.
    keys = [k for k in every if k in REP_ENTRIES]
    if len(keys) != len(every):
        print("no representative yet for:", len(every) - len(keys))
    results = run_all(keys)
    bad = [k for k, r in results.items() if r["exit"] != 0 or any(m["severity"] == "error" for m in r["messages"])]
    if bad:
        print("Lean errors in examples:", bad)
    for o, a in B.axes_index():
        for v in a["values"]:
            k = f"{o}/{a['id']}/{v['id']}"
            if k not in results:
                continue
            with open(os.path.join(SITE_EX, B.slug(o, a["id"], v["id"]) + ".html"), "w", encoding="utf-8") as f:
                f.write(example_page(k, results[k], a, v))
    with open(os.path.join(SITE_EX, "index.html"), "w", encoding="utf-8") as f:
        f.write(examples_index(keys))
    with open(os.path.join(HERE, "lean-intro.html"), "w", encoding="utf-8") as f:
        f.write(intro_page(results))
    print(len(keys), "worked examples in", SITE_EX, "; intro", os.path.join(HERE, "lean-intro.html"))


BUILD_TAIL = BUILD_LAST = ""

if __name__ == "__main__":
    main()
