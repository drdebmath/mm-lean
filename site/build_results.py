#!/usr/bin/env python3
"""Build site/results/: the survey's results as a dependency graph, and a page per result group.

    python3 Lean/site/build_results.py

Output
------
* `site/results/index.html`: the graph.  One band per problem family; in each band the model
  class, the family, the assumptions of the variant (each linked to its assumption page), the
  variant, its results and the results they rest on, with "depends on" edges; the other results
  of the family, greyed, as they would appear once written up; below, the same content as a table.
* `site/results/<slug>.html`: one page per result group: (a) the result in the survey's words,
  (b) the final theorem (the generated statement, the proving theorem, its axioms), (c) its
  dependency graph, (d) the proof, prose and Lean side by side, (e) what is not formalised, the
  caveats, and the differences from the source.

Inputs
------
* `site/results_src/<slug>.md`, one file per result group (format below);
* the survey data (problems, models, references): the live data of the survey, as the other
  builders and the generator of the claims read it (`build_progress.DATA`); the snapshot
  `ownscratch/pinned/data` of 2 November is read only when the live data is absent;
* `site/results_src/accepted.json`: the contributions accepted through the Lean hub (task,
  accepting commit, what is proved and what is not, Lean references, tracker rows);
* `site/results_src/submitted.json`: the hub tasks submitted and not accepted (what the
  submission proves and what it does not, Lean references, tracker rows, the independent
  reviewer's verdict); the hub's own state of each task (submitted, accepted, returned; the
  automated review's verdict) is read at build time from the hub's database, read-only, when
  it is there (`LEAN_HUB_DB`, default `../lean-hub/hub.db`); a task the hub records as
  accepted, or one that is also in `accepted.json`, stops the build;
* the trackers `verify/survey/<family>*.md` (the status of every row, read through
  `build_progress.family_rows`, and the status cell verbatim);
* the Lean library: every Lean text on the pages is extracted from the files at build time
  (`results_lean.extract`); a reference that does not resolve stops the build.

Source format (`results_src/<slug>.md`)
---------------------------------------
A header of `key: value` lines, a line `---`, then blocks.  A block starts with a line
`# Row <obligation name>`, `# Step <id> | <title>` or `# Section <name>`; its first lines,
up to the first blank line, are `key: value` fields; the rest is Markdown (the subset of
`md.py`; no `$…$` maths, write Unicode).

Header keys: `title`, `family` (survey problem id), `variant` (survey variant id), `order`
(position on the index), `summary` (the lede), `nav` (short title for the graph and the table).

`# Row` fields:
  `role`      main (a row of this group), support (a row this group rests on, written up here
              briefly) or context (a row of the variant shown in the graph only);
  `label`     the short claim shown in the graph;
  `theorem`   `<path> :: <name>`, the theorem that proves the generated row;
  `depends`   `<row> (<kind>), …` with kind `uses`, `nonvacuity` or `same`;
  `axioms`    the output of `#print axioms` for the theorem;
  `checked`   how and when the axioms were checked;
  `anchor`    for a context row, the anchor of the page that discusses it.
  The body says, in one or two sentences, what the generated statement means.
`# Step` fields: `lean` (repeatable; `<path> :: <name>`, optionally followed by `[open]` to
show the proof unfolded or `[statement]` to show no proof), `check` (a step checked by
computation: what is checked).  The body is the step in prose.
`# Section` names: `model` (the model, under the final theorem), `routine` (the parts of the
proof not shown), `not-formalised`, `caveats`, `differences`.
"""
from __future__ import annotations

import glob
import html
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SRC = os.path.join(HERE, "results_src")
OUT = os.path.join(HERE, "results")
PINNED = os.path.join(ROOT, "ownscratch", "pinned", "data")
SURVEY = "https://debasishpattanayak.com/mobility-matters/"
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))

import layout  # noqa: E402
import md  # noqa: E402
import progressdata as build_progress  # noqa: E402  (the ledger's data; was the builder)
# The rows whose generated statement lost the survey's bound count as restricted, not proved
# (`build_progress.build` and `build_assumptions.home_ledger` set this too); without it the
# badges and the ledger figure of this page disagree with the progress page.
build_progress.WEAK = build_progress.weakened_obligations()
build_progress.freeze()
# The live survey data; the pinned snapshot lacks what the survey added after 2 November 2026.
DATA = build_progress.DATA if os.path.isdir(os.path.join(build_progress.DATA, "problems")) else PINNED
import familyhub  # noqa: E402  (the counts and the links of a family page's panel)
import results_graph as rg  # noqa: E402
import results_lean as rl  # noqa: E402
from sitelib import mdi  # noqa: E402


def esc(s):
    return html.escape(str(s), quote=True)


class BuildError(Exception):
    pass


# ---------------------------------------------------------------- the survey data

def _load_data():
    problems = {}
    for p in glob.glob(os.path.join(DATA, "problems", "**", "*.json"), recursive=True):
        with open(p, encoding="utf-8") as f:
            pr = json.load(f)
        problems[pr["id"]] = pr
    models = {}
    for p in glob.glob(os.path.join(DATA, "models", "*.json")):
        with open(p, encoding="utf-8") as f:
            m = json.load(f)
        models[m["id"]] = m
    with open(os.path.join(DATA, "references.json"), encoding="utf-8") as f:
        refs = json.load(f)
    return problems, models, refs


PROBLEMS, MODELS, REFS = _load_data()

TEX = [
    (r"\\varphi", "φ"), (r"\\lambda", "λ"), (r"\\Omega", "Ω"), (r"\\Theta", "Θ"), (r"\\le(q)?\b", "≤"),
    (r"\\ge(q)?\b", "≥"), (r"\\cdot", "·"), (r"\\pi", "π"), (r"\\alpha", "α"), (r"\\times", "×"),
    (r"\\infty", "∞"), (r"\\sqrt", "√"), (r"\\log\s*", "log "), (r"\\,", " "), (r"\\ ", " "),
    (r"\\text\{([^}]*)\}", r"\1"), (r"\\mathrm\{([^}]*)\}", r"\1"),
]
SUB = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")


def tex(s):
    """The survey's `$…$` mathematics as plain Unicode (used for labels and graph diagrams)."""
    def one(m):
        t = m.group(1)
        for a, b in TEX:
            t = re.sub(a, b, t)
        t = re.sub(r"_\{?(\d+)\}?", lambda x: x.group(1).translate(SUB), t)
        t = re.sub(r"\^\{([^}]*)\}", r"^\1", t)
        return t.replace("{", "").replace("}", "")
    return re.sub(r"\$([^$]+)\$", one, s or "")


def inline(s):
    """Survey or source text, with its TeX available to the shared renderer."""
    return mdi(s)


def math_value(value):
    """A survey measure field is TeX, even when the source does not add delimiters."""
    text = str(value)
    if not text.startswith(("$", r"\(", r"\[")):
        text = "$" + text + "$"
    return inline(text)


def ref_line(key):
    r = REFS.get(key)
    if not r:
        raise BuildError(f"reference {key} not in references.json")
    authors = r.get("authors", [])
    au = ", ".join(authors[:-1]) + (" and " if len(authors) > 1 else "") + authors[-1] if authors else ""
    link = f"https://doi.org/{r['doi']}" if r.get("doi") else r.get("url", "")
    title = f"<a href=\"{esc(link)}\">{esc(r['title'])}</a>" if link else esc(r["title"])
    return f"{esc(au)}. {title}. <i>{esc(r.get('venue', ''))}</i>, {r.get('year', '')}."


def camel(s):
    return "".join(p[:1].upper() + p[1:] for p in s.split("-"))


# ---------------------------------------------------------------- assumptions of a variant

def owned_axes(pr):
    """{axis id: (owner, axis)}: the model's axes the problem keeps, then the problem's own."""
    model = MODELS[pr["model"]]
    out = {}
    for a in model["axes"]:
        if a["id"] not in (pr.get("ignore_axes") or []):
            out[a["id"]] = (model["id"], a)
    for a in pr.get("axes") or []:
        out[a["id"]] = (pr["id"], a)
    return out


def level0(axis):
    vals = sorted(axis["values"], key=lambda v: v.get("level", 0))
    return vals[0]["id"]


def variant_assumptions(pr, var):
    """[(owner, axis, value, recorded)]: the variant's recorded values, then the defaults of
    the problem's own axes it does not record.  Model axes first."""
    axes = owned_axes(pr)
    rec = var.get("assumptions") or {}
    out = []
    for aid, (owner, axis) in axes.items():
        if aid in rec:
            out.append((owner, axis, rec[aid], True))
        elif owner == pr["id"]:
            out.append((owner, axis, level0(axis), False))
    for aid in rec:
        if aid not in axes:
            raise BuildError(f"{pr['id']}/{var['id']}: assumption axis {aid} not in the survey's axes")
    out.sort(key=lambda t: (t[0] != pr["model"],))
    return out


def value_of(axis, vid):
    for v in axis["values"]:
        if v["id"] == vid:
            return v
    raise BuildError(f"value {vid} not on the axis {axis['id']}")


def assumption_href(owner, axis, vid, root):
    rel = f"assumptions/a/{owner}--{axis['id']}--{vid}.html"
    if not os.path.isfile(os.path.join(HERE, rel)):
        raise BuildError(f"assumption page missing: site/{rel}")
    return root + rel


def value_label(axis, vid):
    return tex(value_of(axis, vid).get("label", vid))


# ---------------------------------------------------------------- statuses (the trackers)

STATUS = {  # class -> (label, glyph)
    "proved": ("proved", "●"),
    "restricted": ("restricted", "◐"),
    "pending": ("non-vacuity pending", "◔"),
    "partial": ("partial", "◑"),
    "refuted": ("refuted", "⊗"),
    "vacuous": ("vacuous", "⊘"),
    "stated": ("stated only", "○"),
}

STATUS_HELP = {
    "proved": "the generated statement is proved over the variant's generated model",
    "restricted": "proved only for part of the instances, in another model, or in a weaker form",
    "pending": "proved, but no solver yet shows that it is not vacuous",
    "partial": "a proof with a remaining gap",
    "refuted": "the negation of the generated statement is proved",
    "vacuous": "true only because of the shape of the model; does not count",
    "stated": "stated over the model; no proof yet",
}

_ROWS = {}


def family_status(fam):
    if fam not in _ROWS:
        _ROWS[fam] = (build_progress.family_rows(fam), build_progress.obligation_variants(fam),
                      sorted(build_progress.claim_ids(fam)))
    return _ROWS[fam]


def tracker_cell(fam, name):
    """(file, status cell) of the last tracker row of `name` with a status (as the progress
    page reads it)."""
    found = None
    for path in build_progress.family_files(fam):
        with open(path, encoding="utf-8") as f:
            for line in f:
                if not line.startswith("|") or "---" in line or f"`{name}`" not in line and \
                        f".{name}`" not in line:
                    continue
                cells = [c.strip() for c in line.strip().strip("|").split("|")]
                for c in cells:
                    bare = c.upper().strip("*_` ")
                    if any(bare.startswith(w) for w, _ in build_progress.STATUS_WORDS):
                        found = (os.path.relpath(path, ROOT), c)
    if not found:
        raise BuildError(f"no tracker row with a status for {name} ({fam})")
    return found


def row_kind(name):
    if name.startswith("open_"):
        return "open", "Open question"
    if name.startswith("obligation_lb_"):
        return "lower", "Lower bound"
    if name.startswith("obligation_optimal_"):
        return "optimal", "Optimality"
    return "upper", "Result"


def survey_record(pr, var, name):
    """The survey's record of a row: (kind, ref key or '', entry)."""
    kind, _ = row_kind(name)
    vname = var["id"].replace("-", "_")
    if kind == "optimal":
        measure = name[len("obligation_optimal_"):-len("_" + vname)]
        ent = (var.get("optimality") or {}).get(measure)
        if ent is None:
            raise BuildError(f"{name}: no optimality entry {measure!r} in the variant")
        return kind, "", dict(ent, measure=measure)
    m = re.fullmatch(r"obligation_(?:lb_)?(\w+?)_" + re.escape(vname) + r"_(\d+)", name)
    if not m:
        raise BuildError(f"cannot read the survey index of {name}")
    key, idx = m.group(1), int(m.group(2))
    lst = var.get("lower_bounds" if kind == "lower" else "results") or []
    if idx >= len(lst) or lst[idx].get("ref") != key:
        raise BuildError(f"{name}: survey entry {idx} is not [{key}]")
    return kind, key, lst[idx]


def survey_html(kind, key, ent):
    parts = []
    if kind == "upper":
        meas = [f"{m} {math_value(ent[m])}" for m in ("agents", "colours", "memory", "time")
                if ent.get(m) is not None and ent[m] != ""]
        parts.append(f"<p><b>Upper bound</b>: {', '.join(meas)} (role “{esc(ent.get('role', ''))}”).</p>")
        if ent.get("note"):
            parts.append(f"<p>{inline(ent['note'])}</p>")
        if ent.get("assumes"):
            parts.append("<p class=\"muted\">The survey records the assumptions:</p><ul>"
                         + "".join(f"<li>{inline(a)}</li>" for a in ent["assumes"]) + "</ul>")
    elif kind == "lower":
        parts.append(f"<p><b>Lower bound</b> on the measure <i>{esc(ent['measure'])}</i>: at least "
                     f"{math_value(ent['bound'])}. Bottleneck: {esc(ent.get('bottleneck', ''))}.</p>")
        if ent.get("preconditions"):
            parts.append("<p class=\"muted\">The survey records the preconditions:</p><ul>"
                         + "".join(f"<li>{inline(a)}</li>" for a in ent["preconditions"]) + "</ul>")
    else:
        parts.append(f"<p><b>Optimality</b> of the measure <i>{esc(ent['measure'])}</i>: "
                     f"{esc(ent.get('status', ''))}. {inline(ent.get('note', ''))}</p>")
    if key:
        parts.append(f"<p class=\"rp-cite\">[{esc(key)}] {ref_line(key)}</p>")
    return "".join(parts)


# ---------------------------------------------------------------- the sources

ROW_KEYS = {"role", "label", "theorem", "depends", "axioms", "checked", "anchor"}
STEP_KEYS = {"lean", "check"}


class Group:
    def __init__(self, path):
        self.path = path
        self.slug = os.path.basename(path)[:-3]
        with open(path, encoding="utf-8") as f:
            text = f.read()
        head, sep, rest = text.partition("\n---\n")
        if not sep:
            raise BuildError(f"{path}: no '---' after the header")
        self.meta = {}
        for ln in head.strip().split("\n"):
            k, _, v = ln.partition(":")
            self.meta[k.strip()] = v.strip()
        for k in ("title", "family", "variant", "summary", "nav"):
            if k not in self.meta:
                raise BuildError(f"{path}: header key {k!r} missing")
        self.rows, self.steps, self.sections = [], [], {}
        for blk in re.split(r"(?m)^# ", "\n" + rest)[1:]:
            first, _, body = blk.partition("\n")
            typ, _, arg = first.partition(" ")
            fields, lines = [], body.split("\n")
            keys = ROW_KEYS if typ == "Row" else STEP_KEYS if typ == "Step" else set()
            while lines and lines[0].strip():
                k, sep, v = lines[0].partition(":")
                if not sep or k.strip() not in keys:
                    break
                fields.append((k.strip(), v.strip()))
                lines.pop(0)
            text = "\n".join(lines).strip()
            if typ == "Row":
                d = dict(fields)
                d["name"] = arg.strip()
                d["body"] = text
                d.setdefault("role", "main")
                self.rows.append(d)
            elif typ == "Step":
                sid, _, title = arg.partition("|")
                self.steps.append({"id": sid.strip(), "title": title.strip(), "body": text,
                                   "lean": [v for k, v in fields if k == "lean"],
                                   "check": next((v for k, v in fields if k == "check"), "")})
            elif typ == "Section":
                self.sections[arg.strip()] = text
            else:
                raise BuildError(f"{path}: unknown block '# {first}'")
        self.pr = PROBLEMS.get(self.meta["family"])
        if not self.pr:
            raise BuildError(f"{path}: family {self.meta['family']} not in the survey data")
        self.var = next((v for v in self.pr["variants"] if v["id"] == self.meta["variant"]), None)
        if not self.var:
            raise BuildError(f"{path}: variant {self.meta['variant']} not in {self.meta['family']}")
        self.vname = self.var["id"].replace("-", "_")
        fam = self.meta["family"]
        status, variants, ids = family_status(fam)
        mine = [n for n in ids if variants.get(n) == self.vname]
        named = [r["name"] for r in self.rows]
        missing = [n for n in mine if n not in named]
        if missing:
            raise BuildError(f"{path}: rows of the variant without a '# Row' block: {missing}")
        for r in self.rows:
            if r["name"] not in mine:
                raise BuildError(f"{path}: {r['name']} is not a generated row of {self.vname}")
            r["status"] = status.get(r["name"], "stated")
            r["kind"], r["kind_label"] = row_kind(r["name"])
            r["survey"] = survey_record(self.pr, self.var, r["name"])
            r["tracker"] = tracker_cell(fam, r["name"])
            r["deps"] = []
            for part in filter(None, (p.strip() for p in r.get("depends", "").split(","))):
                m = re.fullmatch(r"(\w+)(?:\s*\((\w+)\))?", part)
                if not m or m.group(1) not in named:
                    raise BuildError(f"{path}: {r['name']} depends on unknown row {part!r}")
                r["deps"].append((m.group(1), m.group(2) or "uses"))
            if r["role"] != "context":
                if "theorem" not in r:
                    raise BuildError(f"{path}: {r['name']} has no 'theorem'")
                r["decl"] = rl.extract(r["theorem"])
        self.model_ref = (f"MobilityMatters/Survey/{camel(fam)}/Models/{camel(self.var['id'])}.lean"
                          f" :: model_{self.vname}")
        self.claims_path = f"MobilityMatters/Formalization/Claims/{camel(fam)}/{camel(self.var['id'])}.lean"
        for s in self.steps:
            s["decls"] = []
            for ref in s["lean"]:
                opt = ""
                m = re.match(r"(.*?)\s*\[(open|statement)\]\s*$", ref)
                if m:
                    ref, opt = m.group(1), m.group(2)
                s["decls"].append((rl.extract(ref), opt))

    @property
    def main_rows(self):
        return [r for r in self.rows if r["role"] == "main"]

    def row(self, name):
        return next(r for r in self.rows if r["name"] == name)


# ---------------------------------------------------------------- Lean blocks

_WRITTEN = re.compile(r"^" + rl.MODIFIERS + rl.DECL_KW + r"\s+([^\s:(\[{⦃]+)")


def written_name(d):
    """The declaration's name as written in the file (`PlaneFrames.holdsRun`, `Tab.WD`), to be
    qualified by the enclosing namespaces; the last component when the line is not found."""
    for ln in d.text.split("\n"):
        m = _WRITTEN.match(ln)
        if m and m.group(1).split(".")[-1] == d.short:
            return m.group(1)
    return d.short


def lean_block(d, opt="", collapse_at=6, caption=None, fold_head=False):
    """A declaration: its statement (or the whole definition), the proof behind a toggle.
    `fold_head`: the docstring and comment lines above the declaration go behind a toggle."""
    if fold_head:
        lines = d.text.split("\n")
        k = next(i for i, ln in enumerate(lines) if re.match(r"^(def|theorem|lemma|abbrev|noncomputable)", ln))
        if k > 3:
            head = "\n".join(lines[:k])
            body = rl.Decl(d.path, d.name, d.start + k, d.end, "\n".join(lines[k:]), -1, d.keyword)
            inner = lean_block(body, opt, collapse_at, caption)
            fold = (f"<details class=\"rs-proof\"><summary>show the generator's docstring and comments "
                    f"({k} lines, from line {d.start})</summary><pre class=\"lean\"><code>"
                    f"{rl.highlight(head)}</code></pre></details>")
            return inner.replace("</div><pre", "</div>" + fold + "<pre", 1)
    full = rl.namespace_at(d.path, d.start)
    full = (full + "." if full else "") + written_name(d)
    cap = caption or f"<code>{esc(full)}</code>"
    where = (f"<span class=\"rs-where\">{esc(d.path)}, line{'s' if d.end > d.start else ''} "
             f"{d.start}{'–' + str(d.end) if d.end > d.start else ''}</span>")
    head = f"<div class=\"rs-lean-head\">{cap}{where}</div>"
    is_thm = d.keyword in ("theorem", "lemma")
    if d.split >= 0 and not is_thm and opt != "statement" and d.text.count("\n") < 25:
        d = rl.Decl(d.path, d.name, d.start, d.end, d.text, -1, d.keyword)   # a short definition: whole
    if d.split >= 0 and opt != "open":
        stmt = rl.highlight(d.statement, d.short)
        proof_lines = d.proof.count("\n") + 1
        if opt == "statement":
            tail = " …" if d.statement.endswith("where") or d.proof.lstrip().startswith("|") else " := …"
            return f"<div class=\"rs-lean\">{head}<pre class=\"lean\"><code>{stmt}{tail}</code></pre></div>"
        if proof_lines <= 3 and len(d.proof) < 200:
            return (f"<div class=\"rs-lean\">{head}<pre class=\"lean\"><code>"
                    f"{rl.highlight(d.text, d.short)}</code></pre></div>")
        what = "proof" if is_thm else "definition"
        return (f"<div class=\"rs-lean\">{head}<pre class=\"lean\"><code>{stmt}</code></pre>"
                f"<details class=\"rs-proof\"><summary>show {what} ({proof_lines} lines)</summary>"
                f"<pre class=\"lean\"><code>{rl.highlight(d.proof, d.short)}</code></pre></details></div>")
    n = d.text.count("\n") + 1
    code = rl.highlight(d.text, d.short)
    if n > 40 and opt != "open":
        first = "\n".join(d.text.split("\n")[:collapse_at * 2])
        return (f"<div class=\"rs-lean\">{head}<pre class=\"lean\"><code>{rl.highlight(first, d.short)}\n  …</code></pre>"
                f"<details class=\"rs-proof\"><summary>show all {n} lines</summary>"
                f"<pre class=\"lean\"><code>{code}</code></pre></details></div>")
    return f"<div class=\"rs-lean\">{head}<pre class=\"lean\"><code>{code}</code></pre></div>"


def prose(text):
    return md.convert(text)[1]


def badge(status):
    label, glyph = STATUS[status]
    return f"<span class=\"badge rs-st st-{status}\">{esc(label)}</span>"


# ---------------------------------------------------------------- graph nodes shared by both graphs

def chip_nodes(g, root, layer, w=112):
    out = []
    model_id = "m:" + g.pr["model"]
    fam_id = "f:" + g.pr["id"]
    for owner, axis, vid, rec in variant_assumptions(g.pr, g.var):
        label = value_label(axis, vid)
        out.append(rg.Node(
            id=f"a:{owner}/{axis['id']}/{vid}",
            content=[("eyebrow", axis["name"] + ("" if rec else " · default")),
                     ("text", value_of(axis, vid).get("label", vid))],
            kind="asm" if rec else "asm k-default", href=assumption_href(owner, axis, vid, root),
            w=w, layer=layer,
            deps=[(model_id if owner == g.pr["model"] else fam_id, "in")] if layer else [],
            tip=f"Assumption: {axis['name']} = {label}" + ("" if rec else " (the family's default)")))
    return out


def result_node(g, r, href, layer=None, deps=None, w=232, show="file"):
    label, glyph = STATUS[r["status"]]
    key = r["survey"][1]
    eyebrow = r["kind_label"] + (f" · {key}" if key else "")
    content = [("eyebrow", eyebrow), ("title", r["label"])]
    if r.get("decl"):
        content.append(("mono", os.path.basename(r["decl"].path) if show == "file" else r["decl"].short))
    return rg.Node(
        id="r:" + r["name"],
        content=content,
        kind="res" + (" k-ctx" if r["role"] == "context" else ""), href=href, w=w, layer=layer,
        deps=deps if deps is not None else [], status=r["status"],
        stamp=f"{glyph} {label.upper()}",
        tip=f"{r['kind_label']}: {r['label']} — {label}; row {r['name']}")


# ---------------------------------------------------------------- the index page

def band(g, root="../"):
    pr, var = g.pr, g.var
    model = MODELS[pr["model"]]
    nodes = [
        rg.Node(id="m:" + model["id"], content=[("eyebrow", "Model class"), ("title", model["name"])],
                kind="model", href=f"{root}assumptions/index.html#m-{model['id']}", w=240, layer=0,
                tip=f"Model class of the survey: {model['name']}"),
        rg.Node(id="f:" + pr["id"], content=[("eyebrow", "Problem family"), ("title", pr["name"])],
                kind="family", href=f"{SURVEY}#/problem/{pr['id']}", w=240, layer=0,
                deps=[("m:" + model["id"], "in")], tip=f"Problem family: {pr['name']}"),
    ]
    chips = chip_nodes(g, root, 1, w=108)
    nodes += chips
    vid = f"v:{pr['id']}/{var['id']}"
    nodes.append(rg.Node(id=vid, content=[("eyebrow", "Variant"), ("title", var["title"])],
                         kind="variant", href=f"{g.slug}.html", w=420, layer=2,
                         deps=[(c.id, "assumes") for c in chips],
                         tip=f"Variant: {tex(var['title'])}"))
    for r in g.rows:
        href = (f"{g.slug}.html#row-{r['name']}" if r["role"] != "context"
                else f"{g.slug}.html#{r.get('anchor', 'caveats')}")
        # the bounds on one row, the optimality rows that use them below; an optimality row
        # reaches the variant through the rows it rests on
        layer = 4 if r["kind"] == "optimal" and r["role"] != "context" else 3
        deps = ([] if layer == 4 and r["deps"] else [(vid, "of")]) + [("r:" + d, k) for d, k in r["deps"]]
        nodes.append(result_node(g, r, href, layer=layer, deps=deps))
    return nodes


def others_html(fam, skip_variant):
    status, variants, ids = family_status(fam)
    pr = PROBLEMS[fam]
    titles = {v["id"].replace("-", "_"): v["title"] for v in pr["variants"]}
    by_var = {}
    for n in ids:
        v = variants.get(n)
        if v and v != skip_variant:
            by_var.setdefault(v, []).append(n)
    cards, total = [], 0
    for v in [x["id"].replace("-", "_") for x in pr["variants"]]:
        if v not in by_var:
            continue
        glyphs = []
        for n in by_var[v]:
            st = status.get(n, "stated")
            label, glyph = STATUS[st]
            kind = row_kind(n)[1]
            glyphs.append(f"<span class=\"rg-dot st-{st}\" title=\"{esc(kind)}: {esc(n)} — {esc(label)}\" "
                          f"aria-label=\"{esc(kind)}, {esc(label)}\">{glyph}</span>")
            total += 1
        cards.append(f"<li class=\"rg-ghost\"><span class=\"rg-ghost-t\">{inline(titles.get(v, v))}</span>"
                     f"<span class=\"rg-dots\">{''.join(glyphs)}</span></li>")
    return total, len(cards), "".join(cards)


def legend_html():
    items = "".join(f"<li><span class=\"rg-sw st-{k}\" aria-hidden=\"true\">{g}</span><span><b>{esc(l)}</b>"
                    f"<span class=\"muted\"> — {esc(STATUS_HELP[k])}</span></span></li>"
                    for k, (l, g) in STATUS.items())
    return ("<div class=\"rg-legend\"><div><h3>Status of a result</h3><ul class=\"rg-legend-st\">"
            f"{items}</ul></div><div><h3>Nodes and edges</h3><ul class=\"rg-legend-k\">"
            "<li><span class=\"rg-key k-model\"></span>model class and problem family</li>"
            "<li><span class=\"rg-key k-asm\"></span>an assumption of the variant (dashed: the family's "
            "default, not recorded by the variant); each opens its assumption page</li>"
            "<li><span class=\"rg-key k-variant\"></span>the variant (opens the result page)</li>"
            "<li><span class=\"rg-key k-res\"></span>a result row of the survey, with the Lean file of its "
            "proving theorem (opens its place on the result page)</li>"
            "<li><span class=\"rg-edge\"></span>depends on (the arrow points to what is used)</li>"
            "<li><span class=\"rg-edge e-dash\"></span>a lower bound rests on a solver, so that it is not "
            "vacuous</li></ul></div></div>")


NUMBER_WORDS = ["no", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten"]


def in_words(n):
    return NUMBER_WORDS[n] if 0 <= n < len(NUMBER_WORDS) else str(n)


def has_submitted():
    """True when `results_src/submitted.json` has an entry."""
    path = os.path.join(SRC, "submitted.json")
    if not os.path.isfile(path):
        return False
    with open(path, encoding="utf-8") as f:
        return bool(json.load(f))


# ---------------------------------------------------------------- contributions (accepted.json)

#: Words of the working process (the task queue, its reviews and builds) that a public page does
#: not carry: a sentence of a contribution's summary that uses one is left out.
PROCESS = re.compile(
    r"\bhub\b|coordinator|\bsub-?task|\bsubmi(?:t|ss)|resubmi|#\d|\bparked\b|\bbrief\b|\blanes?\b|"
    r"\bPASSED\b|\bFAILED\b|check_closure|closure \d|tracker text|\breview(?:er|ed)?\b|\bslot\b|"
    r"\bqueue\b|\bticket\b|\bstub\b|\bstubs\b|\bruling\b|\bpatch\b|acceptance|\baccepted\b",
    re.I)

#: The badge of a contribution: the classes of the legend, but a contribution that proves no
#: survey row (a model, an audit, a lemma) is supporting work, not a row "stated only".
CONTRIB_STATE = {"stated": "supporting work"}


def public_text(s):
    """A contributor's summary without the sentences about the working process (see `PROCESS`)
    and without parenthesised references to tasks."""
    s = re.sub(r"\s*\((?:[^()]*?)(?:#\d|\bhub\b|\bsub-?task|coordinator|follow-up of)[^()]*\)", "", s or "",
               flags=re.I)
    parts = re.split(r"(?<=[.;!?])\s+(?=[A-Z`(\[*])", s.strip())
    keep = [scrub(p) for p in parts if p and not PROCESS.search(p)]
    out = " ".join(keep).strip()
    return out.rstrip(";") + ("." if out and out[-1] == ";" else "")


def scrub(t):
    """References to tasks of the working process left inside a sentence that is kept."""
    t = re.sub(r"\s*\((?:[^()]*?)(?:#\d|\bhub\b|\bsub-?task|coordinator|follow-ups? of)[^()]*\)", "", t or "",
               flags=re.I)
    t = re.sub(r",?\s*(?:a |the )?(?:sub-?task|follow-ups?|part \w+|resubmission)\s+of\s+(?:the )?(?:hub )?"
               r"(?:tasks? )?#?\d+(?:\s*(?:and|,)\s*#?\d+)*", "", t, flags=re.I)
    t = re.sub(r"\s*\b(?:by |since |in )?(?:hub )?(?:sub)?tasks? #?\d+(?:\s*(?:and|,)\s*#?\d+)*", "", t, flags=re.I)
    t = re.sub(r"\s*#\d+\b", "", t)
    return re.sub(r"\s+([,.;:])", r"\1", t).strip()


def public_title(s):
    return scrub(re.sub(r"^(?:hub )?task \d+[:,.]?\s*", "", s or "", flags=re.I)) or s


def load_accepted():
    path = os.path.join(SRC, "accepted.json")
    if not os.path.isfile(path):
        return []
    with open(path, encoding="utf-8") as f:
        return json.load(f)


_CAMEL = None


def family_of(e):
    """The family a contribution belongs to: its recorded family; else the family named at the
    head of its title (`<family>/<variant>: …`); else the one family all its Lean files lie in
    (`MobilityMatters/Survey/<Family>/…`); else None (work on the library itself)."""
    global _CAMEL
    if e.get("family"):
        return e["family"]
    m = re.match(r"([a-z0-9-]+)/", e.get("title", ""))
    if m and m.group(1) in PROBLEMS:
        return m.group(1)
    if _CAMEL is None:
        _CAMEL = {camel(f): f for f in PROBLEMS}
    fams = {_CAMEL.get(m.group(1)) for ref in e.get("lean", [])
            for m in [re.match(r"MobilityMatters/Survey/(\w+)/", ref)] if m}
    fams.discard(None)
    return fams.pop() if len(fams) == 1 else None


def contribution_card(e, library):
    """One accepted contribution, folded: its title, state and credit in the summary; what it
    proves, what it leaves out, its Lean declarations (resolved in the library now, or the build
    stops) and the survey rows it bears on, with their status today, inside."""
    if e["state"] not in STATUS:
        raise BuildError(f"accepted.json, task {e['task']}: unknown state {e['state']!r}")
    decls, outside = [], set()
    for ref in e["lean"]:
        d = rl.extract(ref)
        full = rl.namespace_at(d.path, d.start).split(".")[-1] + "." + d.short
        decls.append(f"<li><code>{esc(full)}</code> <span class=\"muted\">{esc(d.path)}, line {d.start}</span></li>")
        if d.path[:-5].replace("/", ".") not in library:
            outside.add(d.path)
    status, ids = ({}, set()) if not e.get("family") else family_status(e["family"])[::2]
    rows = []
    for name in e["rows"]:
        if name not in ids:
            raise BuildError(f"accepted.json, task {e['task']}: {name} is not a generated row of {e['family']}")
        rows.append(f"<li>{badge(status.get(name, 'stated'))} <code class=\"rs-row\">{esc(name)}</code></li>")
    for _, href in e.get("links", []):
        if not os.path.isfile(os.path.normpath(os.path.join(OUT, href))):
            raise BuildError(f"accepted.json, task {e['task']}: no page {href}")
    links = " · ".join(f"<a href=\"{esc(href)}\">{esc(label)}</a>" for label, href in e.get("links", []))
    # Hub contributors are credited for the tokens they gave, not as authors (see acknowledgements).
    who = esc(e.get("contributor") or "")
    if who and who != "debasish":
        who = f"tokens: {who}"
    credit = " · ".join(x for x in (who, esc(e.get("accepted", "")),
                                    f"commit <code>{esc(e['commit'])}</code>" if e.get("commit") else "") if x)
    note = ("<p class=\"muted\">Not checked by the default build: "
            + ", ".join(f"<code>{esc(p)}</code>" for p in sorted(outside))
            + (" is" if len(outside) == 1 else " are") + " not imported by <code>MobilityMatters.lean</code> "
            "and has to be built by name.</p>") if outside else ""
    proved, missing = public_text(e["proved"]), public_text(e["missing"])
    st = e["state"]
    label = CONTRIB_STATE.get(st, STATUS[st][0])
    return (f"<details class=\"rc-item\" id=\"c-{e['task']}\"><summary><span class=\"rc-t\">{inline(public_title(e['title']))}</span>"
            f"<span class=\"rc-meta\"><span class=\"badge rs-st st-{st}\">{esc(label)}</span>"
            f"<span class=\"muted\">{credit}</span></span></summary><div class=\"rc-body\">"
            + (f"<p><b>What it proves.</b> {inline(proved)}</p>" if proved else "")
            + (f"<p><b>What it leaves out.</b> {inline(missing)}</p>" if missing else "") + note
            + (f"<h4>Lean declarations</h4><ul class=\"rs-decls\">{''.join(decls)}</ul>" if decls else "")
            + (f"<h4>The survey results it bears on, with their status today</h4>"
               f"<ul class=\"rs-decls\">{''.join(rows)}</ul>" if rows else "")
            + (f"<p>{links}</p>" if links else "") + "</div></details>")


def contributions_html(entries, library, heading, intro, sid="contributions"):
    if not entries:
        return ""
    entries = sorted(entries, key=lambda e: (list(STATUS).index(e["state"]), -e["task"]))
    counts = {}
    for e in entries:
        counts[e["state"]] = counts.get(e["state"], 0) + 1
    summ = ", ".join(f"{n} {CONTRIB_STATE.get(k, STATUS[k][0])}" for k, n in
                     sorted(counts.items(), key=lambda kv: list(STATUS).index(kv[0])))
    return (f"<section class=\"rg-tables\" id=\"{sid}\"><header><h2>{heading}</h2></header>"
            f"<p class=\"muted\">{intro} {len(entries)} in all: {summ}. Open an entry for what it proves, "
            "what it leaves out and its Lean declarations.</p>"
            + "".join(contribution_card(e, library) for e in entries) + "</section>")


# ---------------------------------------------------------------- submitted, not accepted

HUB_DB = os.environ.get("LEAN_HUB_DB", os.path.join(os.path.dirname(ROOT), "lean-hub", "hub.db"))
REVIEW_WORDS = {"ok": "ok", "check": "check (a person has to look)", "reject": "reject"}


def hub_states(tasks):
    """task id -> the hub's record of it (status, accepted, day of submission, last automated
    review), read from the hub's database opened read-only.  `None` when the database is not
    there or cannot be read: the page then says that the state was not read."""
    if not os.path.isfile(HUB_DB):
        return None
    import sqlite3
    import time
    day = lambda ts: time.strftime("%d %b %Y", time.localtime(ts)).lstrip("0") if ts else ""
    out = {}
    try:
        db = sqlite3.connect(f"file:{HUB_DB}?mode=ro", uri=True, timeout=5)
        try:
            for t in tasks:
                row = db.execute("select status, accepted_at, finished from tasks where id=?", (t,)).fetchone()
                if row is None:
                    raise BuildError(f"submitted.json: the hub has no task {t}")
                rev = db.execute("select verdict, ts from reviews where task=? order by ts desc limit 1",
                                 (t,)).fetchone()
                out[t] = {"status": row[0], "accepted": row[1] is not None, "submitted": day(row[2]),
                          "review": rev[0] if rev else "", "review_day": day(rev[1]) if rev else ""}
        finally:
            db.close()
    except sqlite3.Error:
        return None
    return out


def submitter_words(name):
    """Who submitted, in the page's words. Everything solved on the coordinator's computer,
    by agents or otherwise, is credited to `debasish` (user instruction, 14 Nov 2026); the
    former local agent identities `agent-…` and `terra-…` are shown under that name."""
    if name == "debasish" or name.startswith(("agent-", "terra-")):
        return "debasish"
    return esc(name)


def ledger_words():
    tot = build_progress.totals(build_progress.family_records())
    return f"{tot['proved']} proved of {tot['obligations']} obligations"


def submitted_html():
    """The hub tasks submitted and not accepted (`results_src/submitted.json`), kept apart from
    the accepted contributions and marked so on every card.  Nothing here is a result of the
    library and nothing here is counted: the rows a submission bears on are shown with their
    status in the trackers today, and a row the trackers already count as proved may not be
    listed unless the entry says where else it is proved (`counted_elsewhere`).  A task the
    hub records as accepted, or one listed in `accepted.json`, stops the build."""
    path = os.path.join(SRC, "submitted.json")
    if not os.path.isfile(path):
        return ""
    with open(path, encoding="utf-8") as f:
        entries = json.load(f)
    if not entries:
        return ""
    accepted = set()
    apath = os.path.join(SRC, "accepted.json")
    if os.path.isfile(apath):
        with open(apath, encoding="utf-8") as f:
            accepted = {e["task"] for e in json.load(f)}
    ids_all = [t for e in entries for t in [e["task"]] + e.get("subtasks", [])]
    hub = hub_states(ids_all)
    library = build_progress.imported_modules()
    cards = []
    for e in entries:
        task = e["task"]
        where = f"submitted.json, task {task}"
        if task in accepted:
            raise BuildError(f"{where}: the task is in accepted.json; remove it from submitted.json")
        state_cls, state_label = "review", "under review · not accepted"
        if hub is not None:
            for t in [task] + e.get("subtasks", []):
                if hub[t]["accepted"]:
                    raise BuildError(f"{where}: the hub records task {t} as accepted; move the entry to "
                                     "accepted.json with its accepting commit")
            h = hub[task]
            if h["status"] == "done":
                state = f"Submitted {esc(h['submitted'])}; <b>not accepted</b>."
            else:
                state_cls, state_label = "returned", "returned · not accepted"
                state = (f"Submitted {esc(h['submitted'])}, then <b>returned to the queue</b> (the hub's state "
                         f"of the task today: <i>{esc(h['status'])}</i>); not accepted.")
            state += (f" Automated review of {esc(h['review_day'])}: <i>{esc(REVIEW_WORDS.get(h['review'], h['review']))}</i>."
                      if h["review"] else " No automated review ran.")
        else:
            state = ("Submitted; <b>not accepted</b>. The hub's database was not read when this page was built, "
                     "so the state is the one recorded with this entry.")
        if e.get("audit"):
            state += " " + inline(e["audit"])
        decls, outside = [], set()
        for ref in e.get("lean", []):
            d = rl.extract(ref)
            full = rl.namespace_at(d.path, d.start).split(".")[-1] + "." + d.short
            decls.append(f"<li><code>{esc(full)}</code> <span class=\"muted\">{esc(d.path)}, line {d.start}</span></li>")
            if d.path[:-5].replace("/", ".") not in library:
                outside.add(d.path)
        for rel in e.get("files", []):
            if not os.path.isfile(os.path.join(ROOT, rel)):
                raise BuildError(f"{where}: no file {rel}")
            decls.append(f"<li><code>{esc(rel)}</code></li>")
        rows = []
        if e.get("rows"):
            if not e.get("family"):
                raise BuildError(f"{where}: rows need a family")
            status, _, ids = family_status(e["family"])
            for name in e["rows"]:
                if name not in ids:
                    raise BuildError(f"{where}: {name} is not a generated row of {e['family']}")
                st = status.get(name, "stated")
                if st == "proved" and name not in e.get("counted_elsewhere", []):
                    raise BuildError(f"{where}: the tracker already counts {name} as proved while the task is "
                                     "not accepted; unbook the row, or accept the task and move the entry")
                rows.append(f"<li>{badge(st)} <code class=\"rs-row\">{esc(name)}</code></li>")
        subs = e.get("subtasks", [])
        sub_txt = (" (with its subtask" + ("s " if len(subs) > 1 else " ")
                   + (", ".join(str(t) for t in subs[:-1]) + " and " + str(subs[-1]) if len(subs) > 1
                      else str(subs[0])) + ")") if subs else ""
        fam_txt = f" Family: {esc(PROBLEMS.get(e['family'], {}).get('name', e['family']))}." if e.get("family") else ""
        note = ("<p class=\"muted\">Not in the default build: "
                + ", ".join(f"<code>{esc(p)}</code>" for p in sorted(outside))
                + (" is" if len(outside) == 1 else " are") + " not imported by <code>MobilityMatters.lean</code>; "
                "only the hub's build of the task has compiled " + ("it" if len(outside) == 1 else "them") + ".</p>"
                ) if outside else ""
        cards.append(
            f"<article class=\"rs-row-card rv-card\" id=\"review-{task}\"><header><h3>{inline(e['title'])}</h3>"
            f"<span class=\"badge rv-state rv-{state_cls}\">{esc(state_label)}</span></header>"
            f"<p class=\"muted\">Hub task {task}{sub_txt}, submitted by {submitter_words(e['submitter'])}.{fam_txt}</p>"
            f"<p><b>What the submission proves.</b> {inline(e['proved'])}</p>"
            f"<p><b>What it does not.</b> {inline(e['missing'])}</p>"
            + (f"<ul class=\"rs-decls\">{''.join(decls)}</ul>" if decls else "") + note
            + (f"<p class=\"muted\">The survey rows it bears on, with their status in the ledger today, "
               f"which this submission does not change:</p><ul class=\"rs-decls\">{''.join(rows)}</ul>" if rows else
               "<p class=\"muted\">No survey row rests on this submission.</p>")
            + f"<p><b>Review state.</b> {state}</p>"
            + (f"<p><b>Independent reviewer's verdict.</b> <i>{esc(e['verdict'])}</i>: {inline(e['verdict_reason'])}</p>"
               if e.get("verdict") else
               "<p><b>Independent reviewer's verdict.</b> None yet: no independent review of this submission "
               "is recorded.</p>")
            + "</article>")
    n = len(cards)
    return ("<section class=\"rg-tables rv-section\" id=\"under-review\"><header><h2>Submitted, under review</h2></header>"
            "<p class=\"callout rv-warning\"><strong>Not accepted, not counted.</strong> "
            f"The {in_words(n)} submission{'s' if n != 1 else ''} below {'were' if n != 1 else 'was'} sent through "
            "the Lean hub and wait for the coordinator's decision. None is an accepted contribution, and none "
            f"changes the ledger, which reads {ledger_words()} with or without them: every survey row named here "
            "keeps the status shown beside it. A submission can still be returned or corrected. Where a card carries a "
            "verdict, it is the recommendation of an independent reviewer (an AI agent), not an acceptance; a card "
            "without one has had no independent review.</p>"
            + "".join(cards) + "</section>")


#: The segments of a family's status bar: (key, colour class of `PAGE_CSS`, label).
BAR = [("proved", "tight", "proved"), ("restricted", "near", "restricted"),
       ("pending", "pend", "non-vacuity pending"), ("refuted", "open", "refuted"),
       ("vacuous", "gray", "vacuous"), ("partial", "lean", "partial"), ("stated", "line", "stated only"),
       ("untracked", "sunk", "no status recorded yet")]


def family_counts(rec):
    """The counts of a record of `build_progress.family_records`, for the bar."""
    c = {k: (0 if rec["excluded"] else rec["counts"].get(k, 0)) for k, _, _ in BAR}
    c["untracked"] = rec["untracked"]
    c["obligations"] = rec["obligations"]
    return c


def status_bar(c, small=False):
    n = c["obligations"]
    cells = "".join(f"<span class=\"rx-seg rx-{col}\" style=\"width:{100.0 * c[k] / n:.2f}%\" "
                    f"title=\"{esc(lab)}: {c[k]}\"></span>" for k, col, lab in BAR if n and c.get(k))
    return (f"<span class=\"rx-bar{' rx-bar-sm' if small else ''}\" role=\"img\" "
            f"aria-label=\"{c['proved']} of {n} results proved\">{cells}</span>")


def bar_legend(c=None):
    return ("<ul class=\"rx-legend\">" + "".join(
        f"<li><span class=\"rx-key rx-{col}\" aria-hidden=\"true\"></span>"
        + (f"<b>{c[k]}</b> " if c is not None else "") + f"{esc(lab)}</li>"
        for k, col, lab in BAR if c is None or c.get(k)) + "</ul>")


def family_href(fam):
    return f"family-{fam}.html"


def status_legend():
    items = "".join(f"<li><span class=\"rg-sw st-{k}\" aria-hidden=\"true\">{g}</span><span><b>{esc(l)}</b>"
                    f"<span class=\"muted\"> — {esc(STATUS_HELP[k])}</span></span></li>"
                    for k, (l, g) in STATUS.items())
    return f"<ul class=\"rg-legend-st rx-st\">{items}</ul>"


def rows_table(g_by_row, fam):
    """Every generated result of the family, by variant, with its status today; a written-up
    row links to its place on its result page."""
    status, variants, ids = family_status(fam)
    pr = PROBLEMS[fam]
    order = [v["id"].replace("-", "_") for v in pr["variants"]]
    titles = {v["id"].replace("-", "_"): v["title"] for v in pr["variants"]}
    by_var = {}
    for n in ids:
        by_var.setdefault(variants.get(n, ""), []).append(n)
    out = []
    for v in order + sorted(k for k in by_var if k not in order):
        names = by_var.get(v)
        if not names:
            continue
        for i, n in enumerate(names):
            kind = row_kind(n)[1]
            m = re.fullmatch(r"obligation_(?:lb_)?(\w+?)_" + re.escape(v) + r"_\d+", n) if v else None
            key = f" <span class=\"muted\">[{esc(m.group(1))}]</span>" if m else ""
            g = g_by_row.get(n)
            label = (f"<a href=\"{g.slug}.html#row-{esc(n)}\">{inline(g.row(n)['label'])}</a><br>" if g and
                     g.row(n)["role"] != "context" else "")
            vcell = (f"<td rowspan=\"{len(names)}\" class=\"rx-var\">{inline(titles.get(v, v or '—'))}</td>"
                     if i == 0 else "")
            out.append(f"<tr>{vcell}<td>{label}{esc(kind)}{key}<br><code class=\"rs-row\">{esc(n)}</code></td>"
                       f"<td>{badge(status.get(n, 'stated'))}</td></tr>")
    if not out:
        return ""
    return ("<div class=\"table-wrap\"><table class=\"rg-table rx-rows\"><thead><tr><th>Variant</th><th>Result</th>"
            "<th>Status</th></tr></thead><tbody>" + "".join(out) + "</tbody></table></div>")


def written_table(groups):
    rows = []
    for g in groups:
        for r in g.rows:
            href = (f"{g.slug}.html#row-{r['name']}" if r["role"] != "context"
                    else f"{g.slug}.html#{r.get('anchor', 'caveats')}")
            thm = (f"<code>{esc(r['decl'].short)}</code><br><span class=\"muted\">{esc(r['decl'].path)}</span>"
                   if r.get("decl") else "<span class=\"muted\">none: counted as vacuous, see the caveats</span>")
            deps = ", ".join(f"{inline(g.row(d)['label'])} <span class=\"muted\">({esc(DEP_WORDS[k])})</span>"
                             for d, k in r["deps"]) or "<span class=\"muted\">the variant only</span>"
            key = r["survey"][1]
            rows.append(
                f"<tr><td><a href=\"{href}\">{inline(r['label'])}</a>"
                f"<br><span class=\"muted\">{esc(r['kind_label'])}{(' [' + esc(key) + ']') if key else ''}</span></td>"
                f"<td>{inline(g.var['title'])}</td>"
                f"<td>{badge(r['status'])}</td><td>{thm}</td><td>{deps}</td></tr>")
    return ("<div class=\"table-wrap\"><table class=\"rg-table\"><thead><tr><th>Result</th><th>Variant</th>"
            "<th>Status</th><th>Final theorem</th><th>Depends on</th></tr></thead><tbody>"
            + "".join(rows) + "</tbody></table></div>")


def n_of(n, one, many):
    return f"{n} {one if n == 1 else many}"


def hub_counts(rec, hub):
    """The counts of a family, as (number, label, tone, title): the ledger's record of the family
    (the numbers of the bar and of the progress page) and the survey entries of the coverage report."""
    c = family_counts(rec)
    out = [(rec["variants"], "variants" if rec["variants"] != 1 else "variant", "", "Variants of the survey")]
    if hub.get("entries"):
        n, d = hub["entries"]
        out.append((n, "survey entries" if n != 1 else "survey entry", "",
                    f"Results, lower bounds, optimality claims and open questions the survey records; "
                    f"{d} of them have a Lean statement"))
    out.append((c["obligations"], "stated in Lean", "tone-accent",
                "Lean statements generated from the survey entries (an entry can give more than one)"))
    out.append((c["proved"], "proved", "tone-proved", "Proved in the generated model of the variant"))
    out.append((c["refuted"], "refuted", "tone-open" if c["refuted"] else "",
                "The negation of the Lean statement is proved"))
    return out


def hub_panel(fam, rec, hub, root="../"):
    """The panel "This family at a glance": the counts, and a link to every other page of the
    site about the family (`familyhub.collect`: only the targets that exist)."""
    pr, links = PROBLEMS[fam], hub["links"]
    tiles = "".join(f"<div class=\"stat {tone}\" title=\"{esc(title)}\"><b>{n}</b><span>{esc(label)}</span></div>"
                    for n, label, tone, title in hub_counts(rec, hub))

    def a(href, text):
        return f"<a href=\"{esc(href if href.startswith('http') else root + href)}\">{text}</a>"

    rows = []
    if "statements" in links:
        rows.append(("Statements", a(links["statements"], "The survey and Lean, side by side")))
    if "assumptions" in links:
        href, own = links["assumptions"]
        rows.append(("Assumptions", a(href, f"Assumptions of the models of {esc(MODELS[pr['model']]['name'].lower())}")
                     + (" · " + a("assumptions/index.html#problem-axes",
                                  n_of(own, "assumption", "assumptions") + " specific to this family") if own else "")))
    if "reports" in links:
        href, n = links["reports"]
        rows.append(("Reports", a(href, n_of(n, "report", "reports") + " on this problem")))
    if "explainers" in links:
        rows.append(("Explainers", " · ".join(a(h, inline(t)) for h, t in links["explainers"])))
    if "refutations" in links:
        rows.append(("Refutations", " · ".join(a(h, f"{n} {esc(w)}") for h, n, w in links["refutations"])))
    if "graph" in links:
        rows.append(("Dependency graph", a(links["graph"], "This family's part of the library")))
    rows.append(("Survey", a(f"{SURVEY}#/problem/{pr['id']}", "The problem in the survey")))
    if "source" in links:
        rows.append(("Lean source", " · ".join(a(h, f"The {esc(label)} on GitHub") for label, h in links["source"])))
    return ("<section class=\"rx-hub\" aria-labelledby=\"hub-h\"><h2 class=\"rx-h\" id=\"hub-h\">This family at a "
            f"glance</h2><div class=\"stats rx-stats\">{tiles}</div><dl class=\"rx-links\">"
            + "".join(f"<div><dt>{esc(k)}</dt><dd>{v}</dd></div>" for k, v in rows) + "</dl></section>")


def family_page(fam, rec, groups, contribs, library, hub):
    pr = PROBLEMS[fam]
    model = MODELS[pr["model"]]
    c = family_counts(rec)
    b = ["<nav class=\"crumbs\" aria-label=\"Breadcrumb\"><a href=\"../index.html\">Home</a><span>›</span>"
         f"<a href=\"index.html\">Results</a><span>›</span><span>{esc(pr['name'])}</span></nav>",
         f"<header class=\"page-head\"><p class=\"eyebrow\">Results · {esc(model['name'])}</p>"
         f"<h1>{esc(pr['name'])}</h1><p class=\"lede\">{inline(pr.get('summary', ''))}</p>"]
    toc = []
    if groups:
        toc.append("<a href=\"#written\">Written-up results</a>")
    if c["obligations"]:
        toc.append("<a href=\"#rows\">All results</a>")
    if contribs:
        toc.append("<a href=\"#contributions\">Contributions</a>")
    if len(toc) > 1:
        b.append(f"<nav class=\"toc rs-toc\" aria-label=\"On this page\">{''.join(toc)}</nav>")
    b.append("</header>")
    b.append(hub_panel(fam, rec, hub))
    if rec["excluded"]:
        b.append("<p class=\"callout\">This family is not formalised in this library: its results are stated in "
                 "Lean, but no proof work is done here.</p>")
    if c["obligations"]:
        b.append(f"<section class=\"rx-summary\"><p class=\"rx-head\"><b>{c['proved']}</b> of "
                 f"<b>{c['obligations']}</b> results proved in Lean</p>{status_bar(c)}{bar_legend(c)}</section>")
    if groups:
        b.append("<section id=\"written\" class=\"rg-tables\"><header><h2>Written-up results</h2></header>"
                 "<p class=\"muted\">A written-up result has its own page: the result in the survey's words, the final "
                 "theorem in Lean, its dependencies, and the proof, prose and Lean side by side. The drawing shows the "
                 "model class and the family on top, the assumptions of the variant, the variant, and its results; an "
                 "arrow points to what a node rests on. Every box is a link; hover or focus one to see what it "
                 "depends on.</p>")
        b.append("<details class=\"rg-others rx-legend-box\"><summary>How to read the drawing</summary>"
                 f"{legend_html()}</details>")
        for g in groups:
            svg = rg.render(band(g), width=1200, gapx=22, minwidth=900, keep=(0, 3, 4),
                            label=f"Dependency graph of {g.meta['nav']}")
            b.append(f"<section class=\"rg-band\" id=\"g-{esc(g.slug)}\"><header>"
                     f"<p class=\"eyebrow\">{inline(g.var['title'])}</p>"
                     f"<h3><a href=\"{g.slug}.html\">{inline(g.meta['title'])}</a></h3>"
                     f"<p class=\"muted\">{inline(g.meta['summary'])}</p></header>{svg}</section>")
        b.append("<h3>The same, as a table</h3>" + written_table(groups) + "</section>")
    if c["obligations"]:
        g_by_row = {r["name"]: g for g in groups for r in g.rows}
        b.append("<section id=\"rows\" class=\"rg-tables\"><header><h2>All results of the family</h2></header>"
                 "<p class=\"muted\">Every result the survey records for this family, variant by variant: upper "
                 "bounds (an algorithm that solves the problem), lower bounds (an impossibility), optimality claims "
                 "and open questions. Each is a Lean statement over the Lean model of its variant; the code name is "
                 "the statement's name in the library.</p>"
                 "<div class=\"filters\"><label for=\"rq\" class=\"muted\">Filter</label>"
                 "<input id=\"rq\" type=\"search\" placeholder=\"variant, result, reference, status\"></div>"
                 + rows_table(g_by_row, fam) + "</section>")
    b.append(contributions_html(
        contribs, library, "Contributions",
        "Proofs and supporting work contributed to this family, each checked by the Lean kernel: new theorems "
        "over the survey's models, lemmas the proofs rest on, and models of the source papers."))
    b.append("<p class=\"muted rs-next\"><a href=\"index.html\">All families</a></p>")
    b.append(rg.GRAPH_SCRIPT)
    b.append(PAGE_SCRIPT)
    return layout.page(f"{pr['name']} · Results", "\n".join(b), root="../", active="results",
                       head_extra=PAGE_CSS)


def library_page(contribs, library):
    b = ["<nav class=\"crumbs\" aria-label=\"Breadcrumb\"><a href=\"../index.html\">Home</a><span>›</span>"
         "<a href=\"index.html\">Results</a><span>›</span><span>Work on the library</span></nav>",
         "<header class=\"page-head\"><p class=\"eyebrow\">Results</p><h1>Work on the library</h1>"
         "<p class=\"lede\">Contributions that belong to no single problem family: the shared models and their "
         "parts, the generator of the statements, audits of the models against the sources, and corrections. "
         "They prove no result of the survey by themselves; the results rest on them.</p></header>",
         contributions_html(contribs, library, "Contributions",
                            "Each entry is checked by the Lean kernel where it adds Lean code."),
         "<p class=\"muted rs-next\"><a href=\"index.html\">All families</a></p>", PAGE_SCRIPT]
    return layout.page("Work on the library · Results", "\n".join(b), root="../", active="results",
                       head_extra=PAGE_CSS)


def index_page(groups, recs, fam_pages, contrib_count, lib_count, redirects, hubs):
    tot = {k: 0 for k, _, _ in BAR}
    tot["obligations"] = 0
    for r in recs:
        c = family_counts(r)
        for k in tot:
            tot[k] += c[k]
    b = ["<nav class=\"crumbs\" aria-label=\"Breadcrumb\"><a href=\"../index.html\">Home</a>"
         "<span>›</span><span>Results</span></nav>",
         "<header class=\"page-head\"><p class=\"eyebrow\">Results</p>"
         "<h1>The survey's results in Lean</h1>"
         "<p class=\"lede\">The survey organises its results by problem family (gathering, exploration, "
         "dispersion, …) and, inside a family, by variant: one combination of assumptions on the robots or "
         "agents, such as the scheduler, the visibility or the number of colours. For each variant it records "
         "upper bounds (an algorithm that solves the problem), lower bounds (an impossibility), optimality "
         "claims and open questions. Each of these is a <i>result</i> here: a Lean statement over a Lean model "
         "of its variant, with the status of its proof.</p></header>",
         "<section class=\"rx-summary\"><h2 class=\"rx-h\">Where the survey stands</h2>"
         f"<p class=\"rx-head\"><b>{tot['proved']}</b> of <b>{tot['obligations']}</b> results proved in Lean, in "
         f"{len(recs)} problem families.</p>{status_bar(tot)}{bar_legend(tot)}"
         "<details class=\"rg-others\"><summary>What the statuses mean</summary>"
         f"{status_legend()}</details></section>"]
    # the written-up results
    cards = []
    for g in sorted(groups, key=lambda g: int(g.meta.get("order", 99))):
        badges = " ".join(badge(r["status"]) for r in g.main_rows)
        cards.append(f"<li class=\"rx-card\"><p class=\"eyebrow\">{esc(g.pr['name'])}</p>"
                     f"<h3><a href=\"{g.slug}.html\">{inline(g.meta['title'])}</a></h3>"
                     f"<p class=\"muted\">{inline(g.meta['summary'])}</p><p>{badges}</p></li>")
    b.append("<section class=\"rg-tables\" id=\"written\"><header><h2>Written-up results</h2></header>"
             "<p class=\"muted\">Each has a page with the result in the survey's words, the final theorem in Lean, "
             "its dependency graph, and the proof, prose and Lean side by side.</p>"
             f"<ul class=\"rx-cards\">{''.join(cards)}</ul></section>")
    # the families, by model class
    by_model = {}
    for r in recs:
        by_model.setdefault(PROBLEMS[r["fam"]]["model"], []).append(r)
    rows = []
    for mid in sorted(by_model, key=lambda m: MODELS[m]["name"]):
        rows.append(f"<tr class=\"rx-model\"><th colspan=\"3\" scope=\"rowgroup\">{esc(MODELS[mid]['name'])}</th></tr>")
        for r in sorted(by_model[mid], key=lambda r: PROBLEMS[r["fam"]]["name"]):
            fam = r["fam"]
            c = family_counts(r)
            name = esc(PROBLEMS[fam]["name"])
            link = f"<a href=\"{family_href(fam)}\">{name}</a>" if fam in fam_pages else name
            extra = [n_of(r["variants"], "variant", "variants")]
            ent = hubs.get(fam, {}).get("entries")
            if ent:
                extra.append(n_of(ent[0], "survey entry", "survey entries"))
            if c["obligations"]:
                extra.append(f"{c['obligations']} stated in Lean")
            if c["refuted"]:
                extra.append(f"{c['refuted']} refuted")
            nw = sum(1 for g in groups if g.pr["id"] == fam)
            if nw:
                extra.append(f"{nw} written up")
            if fam_pages.get(fam):
                extra.append(f"{fam_pages[fam]} contribution{'s' if fam_pages[fam] != 1 else ''}")
            if r["excluded"]:
                extra.append("not formalised here")
            nums = (f"{c['proved']} of {c['obligations']} proved" if c["obligations"] else "no results stated yet")
            rows.append(f"<tr id=\"fam-{esc(fam)}\"><td>{link}"
                        + (f"<br><span class=\"muted\">{' · '.join(extra)}</span>" if extra else "")
                        + f"</td><td class=\"rx-num\">{nums}</td><td class=\"rx-barcell\">"
                        + (status_bar(c, small=True) if c["obligations"] else "") + "</td></tr>")
    b.append("<section class=\"rg-tables\" id=\"families\"><header><h2>The problem families</h2></header>"
             "<p class=\"muted\">Grouped by the survey's model classes. Each family's page lists every result "
             "with its status, the written-up results with their dependency graphs, and the contributions to "
             "the family.</p><div class=\"table-wrap\"><table class=\"rg-table rx-fams\"><thead><tr>"
             "<th>Family</th><th>Proved</th><th>Status</th></tr></thead><tbody>"
             + "".join(rows) + "</tbody></table></div>"
             + (f"<p><a href=\"library-work.html\">Work on the library</a> <span class=\"muted\">— {lib_count} "
                "contributions to the shared models and tools that belong to no single family</span></p>"
                if lib_count else "") + "</section>")
    b.append("<script>(function(){var m=" + json.dumps(redirects, separators=(",", ":")) + ";"
             "var h=location.hash.slice(1);if(m[h])location.replace(m[h]);})();</script>")
    return layout.page("Results", "\n".join(b), root="../", active="results", head_extra=PAGE_CSS)


#: Opens a folded contribution named by the address (`#c-N`), filters the table of results.
PAGE_SCRIPT = """<script>
(function(){
  function open(){var h=location.hash.slice(1);if(!h)return;var t=document.getElementById(h);
    if(t&&t.tagName==='DETAILS'){t.open=true;t.scrollIntoView({block:'start'});}}
  open();addEventListener('hashchange',open);
  var q=document.getElementById('rq');if(!q)return;
  q.addEventListener('input',function(){var t=q.value.toLowerCase();
    document.querySelectorAll('.rx-rows tbody tr').forEach(function(r){r.hidden=false;});
    if(!t)return;
    var groups=[],cur=null;document.querySelectorAll('.rx-rows tbody tr').forEach(function(r){
      if(r.querySelector('.rx-var')){cur={v:r.querySelector('.rx-var').textContent.toLowerCase(),rows:[]};groups.push(cur);}
      cur.rows.push(r);});
    groups.forEach(function(g){var vm=g.v.indexOf(t)>=0;var any=false;
      g.rows.forEach(function(r){var m=vm||r.textContent.toLowerCase().indexOf(t)>=0;if(m)any=true;});
      g.rows.forEach(function(r){r.hidden=!any;});});
  });
})();
</script>"""

PAGE_CSS = """<style>
.rx-summary { margin: 0 0 28px; }
.rx-h { margin: 0 0 6px; }
.rx-head { margin: 0 0 6px; font-size: 1.05rem; }
.rx-bar { display: flex; height: 14px; overflow: hidden; background: var(--bg-sunken); box-shadow: inset 0 0 0 1px var(--line); margin: 4px 0 10px; }
.rx-bar-sm { height: 8px; margin: 0; min-width: 90px; }
.rx-seg { display: block; height: 100%; }
.rx-tight { background: var(--tight); } .rx-near { background: var(--near); } .rx-gray { background: var(--gray-line); }
.rx-line { background: var(--accent-line); } .rx-sunk { background: var(--bg-sunken); } .rx-open { background: var(--open); }
.rx-lean { background: var(--lean-line); }
.rx-pend { background: repeating-linear-gradient(45deg, var(--tight-line) 0 4px, var(--near-line) 4px 8px); }
.rx-legend { list-style: none; margin: 0 0 10px; padding: 0; display: flex; flex-wrap: wrap; gap: 4px 16px; font-size: 0.88rem; }
.rx-key { display: inline-block; width: 11px; height: 11px; margin-right: 6px; vertical-align: -1px; box-shadow: inset 0 0 0 1px var(--line); }
.rx-st { list-style: none; margin: 8px 0 0; padding: 0; display: grid; gap: 5px; font-size: 0.9rem; }
.rx-st li { display: flex; gap: 8px; align-items: baseline; }
.rx-cards { list-style: none; margin: 0; padding: 0; display: grid; grid-template-columns: repeat(auto-fill, minmax(min(100%, 300px), 1fr)); gap: 14px; }
.rx-card { border-top: 1px solid var(--line); padding: 10px 0 0; min-width: 0; }
.rx-card h3 { margin: 2px 0 6px; font-size: 1.05rem; }
.rx-card p { margin: 0 0 6px; font-size: 0.92rem; }
.rx-hub { margin: 0 0 28px; }
.rx-stats { grid-template-columns: repeat(auto-fit, minmax(min(118px, 100%), 1fr)); gap: 8px; margin: 6px 0 12px; }
.rx-stats .stat { padding: 8px 12px 7px; box-shadow: none; }
.rx-stats .stat b { font-size: 1.35rem; }
.rx-stats .stat.tone-open b { color: var(--open); }
.rx-links { margin: 0; display: grid; gap: 0; font-size: 0.93rem; }
.rx-links > div { display: grid; grid-template-columns: 11em minmax(0, 1fr); gap: 2px 14px; padding: 5px 0; border-top: 1px solid var(--line); }
.rx-links dt { font:var(--label); color: var(--fg-soft); }
.rx-links dd { margin: 0; min-width: 0; overflow-wrap: anywhere; }
.rx-fams td { vertical-align: middle; }
.rx-fams .rx-model th { font:var(--label); color: var(--fg-soft); padding-top: 18px; }
.rx-num { white-space: nowrap; font-size: 0.88rem; }
.rx-barcell { width: 40%; }
.rx-var { vertical-align: top; font-weight: 600; }
.rx-rows td { vertical-align: top; }
.rg-band > header h3 { margin: 0; }
.rx-legend-box { margin: 0 0 16px; }
.rx-legend-box .rg-legend { margin-top: 8px; }
.rc-item { border-top: 1px solid var(--line-strong); padding: 8px 0; }
.rc-item > summary { cursor: pointer; display: flex; flex-wrap: wrap; gap: 4px 14px; align-items: baseline; }
.rc-item > summary::marker { color: var(--accent); }
.rc-t { flex: 1 1 26em; min-width: 0; overflow-wrap: anywhere; }
.rc-meta { display: inline-flex; flex-wrap: wrap; gap: 4px 10px; align-items: baseline; font-size: 0.85rem; }
.rc-body { padding: 8px 0 4px 18px; max-width: 90ch; }
.rc-body p { font-size: 0.95rem; overflow-wrap: anywhere; }
.rc-body h4 { margin: 10px 0 4px; font:var(--label); color: var(--fg-soft); }
.rc-item:target > summary { background: var(--accent-soft); }
.rg-scroll { max-width: 100%; }
main, .page-head { min-width: 0; }
@media (max-width: 600px) {
  .rx-fams thead { display: none; }
  .rx-fams tr:not(.rx-model) { display: grid; grid-template-columns: 1fr auto; gap: 2px 10px; padding: 8px 0; border-bottom: 1px solid var(--line); }
  .rx-fams tr:not(.rx-model) td { display: block; border: 0; padding: 0 4px; }
  .rx-fams .rx-barcell { grid-column: 1 / -1; width: auto; }
  .rx-fams .rx-model, .rx-fams .rx-model th { display: block; }
  .rc-body { padding-left: 0; }
  .rx-stats { grid-template-columns: repeat(3, minmax(0, 1fr)); }
  .rx-links > div { grid-template-columns: minmax(0, 1fr); }
}
</style>"""


DEP_WORDS = {"uses": "uses its proof", "nonvacuity": "its solver makes this bound non-vacuous",
             "same": "the same theorem", "of": "row of", "in": "belongs to", "assumes": "assumes"}

# ---------------------------------------------------------------- a result page

def page_graph(g):
    """Assumptions → model → lemma files → final theorems, and the rows they rest on."""
    root = "../"
    chips = chip_nodes(g, root, 0, w=106)
    model_path = g.model_ref.split("::")[0].strip()
    nodes = list(chips)
    nodes.append(rg.Node(id="model", content=[("eyebrow", "The model (generated)"),
                                              ("mono", f"model_{g.vname}")],
                         kind="model", href="#model", w=300, layer=1,
                         deps=[(c.id, "assumes") for c in chips],
                         tip=f"The generated model of the variant, {model_path}"))
    row_files = {}
    for r in g.rows:
        if r.get("decl"):
            row_files.setdefault(r["decl"].path, []).append(r)
    files = []                                   # lemma files, in the order the steps use them
    for s in g.steps:
        for d, _ in s["decls"]:
            if d.path not in row_files and d.path not in [f for f, _ in files] and d.path != model_path:
                files.append((d.path, s))
    shown = {model_path: "model"}
    for p, s in files:
        shown[p] = "file:" + p

    def reduced(path, own=None):
        """The shown files `path` imports, minus those implied by others; for a row's file,
        minus what it reaches only through another row's file (an import for a different row
        is not a dependency of this one)."""
        clo = set(rl.import_closure(path))
        for other in row_files:
            if other != path and other in clo:
                clo -= rl.import_closure(other) | {other}
        cand = [q for q in shown if q in clo and q != path]
        keep = [q for q in cand if not any(q in rl.import_closure(o) for o in cand if o != q)]
        return [shown[q] for q in keep]

    for p, s in files:
        nodes.append(rg.Node(id="file:" + p, content=[("eyebrow", "Lemma file"), ("mono", os.path.basename(p)),
                                                      ("text", "step " + s["id"] + ": " + s["title"])],
                             kind="file", href=f"#step-{s['id']}", w=230, minlayer=1,
                             deps=[(d, "imports") for d in reduced(p)],
                             tip=f"{p}, used by step {s['id']}"))
    model_node = next(n for n in nodes if n.id == "model")
    model_node.deps += [(d, "imports") for d in reduced(model_path) if d != "model"]
    for r in g.rows:
        if not r.get("decl"):
            continue
        deps = [(d, "imports") for d in reduced(r["decl"].path)]
        if "model" not in [d for d, _ in deps]:
            deps.append(("model", "imports"))      # every row is stated over the model
        deps += [("r:" + d, k) for d, k in r["deps"] if g.row(d).get("decl")]
        nodes.append(result_node(g, r, f"#row-{r['name']}", deps=deps, w=240))
    return rg.render(nodes, width=1120, gapx=14, label=f"Dependencies of {g.meta['nav']}", minwidth=820)


def result_page(g, all_groups):
    fam, pr, var = g.meta["family"], g.pr, g.var
    rows = [r for r in g.rows if r["role"] != "context"]
    b = []
    b.append("<nav class=\"crumbs\" aria-label=\"Breadcrumb\"><a href=\"../index.html\">Home</a><span>›</span>"
             f"<a href=\"index.html\">Results</a><span>›</span><a href=\"{family_href(fam)}\">{esc(pr['name'])}</a>"
             f"<span>›</span><span>{esc(g.meta['nav'])}</span></nav>")
    badges = " ".join(f"<a class=\"rs-jump\" href=\"#row-{r['name']}\">{esc(r['kind_label'])} "
                      f"{badge(r['status'])}</a>" for r in g.main_rows)
    b.append(f"<header class=\"page-head\"><p class=\"eyebrow\">Result · {esc(pr['name'])} · "
             f"{inline(var['title'])}</p><h1>{inline(g.meta['title'])}</h1>"
             f"<p class=\"lede\">{inline(g.meta['summary'])}</p><p class=\"rs-badges\">{badges}</p>"
             "<nav class=\"toc rs-toc\" aria-label=\"On this page\"><a href=\"#survey\">a · The result</a>"
             "<a href=\"#theorem\">b · The final theorem</a><a href=\"#graph\">c · Dependencies</a>"
             "<a href=\"#proof\">d · The proof</a><a href=\"#caveats\">e · Caveats</a></nav></header>")

    # (a) the survey
    chips = []
    for owner, axis, vid, rec in variant_assumptions(pr, var):
        chips.append(f"<a class=\"badge rs-asm{'' if rec else ' rs-default'}\" "
                     f"href=\"{assumption_href(owner, axis, vid, '../')}\">"
                     f"<span>{esc(axis['name'])}</span> {inline(value_of(axis, vid).get('label', vid))}"
                     f"{'' if rec else ' (default)'}</a>")
    recs = []
    for r in rows:
        kind, key, ent = r["survey"]
        role = "" if r["role"] == "main" else " <span class=\"muted\">(rested on)</span>"
        recs.append(f"<div class=\"rs-rec\"><h3>{esc(r['kind_label'])}: {inline(r['label'])}{role}</h3>"
                    f"{survey_html(kind, key, ent)}</div>")
    b.append("<section class=\"doc-section\" id=\"survey\"><header><h2><span class=\"rs-part\">a</span>The result in the survey's words</h2></header>"
             f"<p>The survey's variant <a href=\"{SURVEY}#/problem/{pr['id']}/{var['id']}\">"
             f"“{inline(var['title'])}”</a> of the problem <i>{esc(pr['name'])}</i> "
             f"(model class: {esc(MODELS[pr['model']]['name'])}) reads:</p>"
             f"<blockquote class=\"rs-quote\">{inline(var.get('summary', ''))}</blockquote>"
             + "".join(recs) +
             "<h3>The variant's assumptions</h3><p class=\"muted\">The values the survey records for the "
             "variant, and the defaults of the family's own axes that it does not record; each links to "
             f"its assumption page.</p><p class=\"rs-asms\">{''.join(chips)}</p></section>")

    # (b) the final theorem
    parts = []
    for r in rows:
        claim = rl.extract(f"{g.claims_path} :: {r['name']}")
        d = r["decl"]
        full = rl.namespace_at(d.path, d.start).split(".")[-1] + "." + d.short
        pline = rl.has_print_axioms(d.path, d.short)
        where_ax = (f"The file prints them at line {pline}. "
                    if pline else "The file has no <code>#print axioms</code> line for it. ")
        file_tr, cell = r["tracker"]
        role = "" if r["role"] == "main" else "<p class=\"muted\">A row this result rests on.</p>"
        parts.append(
            f"<article class=\"rs-row-card\" id=\"row-{esc(r['name'])}\">"
            f"<header><h3>{esc(r['kind_label'])}: {inline(r['label'])}</h3>{badge(r['status'])}</header>{role}"
            "<div class=\"rs-two\"><div class=\"rs-text\"><h4>The generated statement</h4>"
            f"{prose(r['body'])}</div>"
            f"<div class=\"rs-code\">{lean_block(claim, fold_head=True, caption='<code>Claims.' + esc(fam.replace('-', '_')) + '.' + esc(r['name']) + '</code>')}</div></div>"
            "<div class=\"rs-two\"><div class=\"rs-text\"><h4>Proved by</h4>"
            f"<p><code>{esc(full)}</code>, in <code>{esc(d.path)}</code>, line {d.start}.</p>"
            f"<p class=\"rs-axioms\"><b><code>#print axioms</code></b>: <code>[{esc(r.get('axioms', '?'))}]</code> "
            f"— the three standard axioms of Lean and Mathlib, no <code>sorry</code>, no "
            f"<code>native_decide</code>. <span class=\"muted\">{where_ax}{inline(r.get('checked', ''))}</span></p>"
            "</div>"
            f"<div class=\"rs-code\">{lean_block(d)}</div></div>"
            f"<details class=\"rs-tracker\"><summary>The status record of this result "
            f"(<code>{esc(file_tr)}</code>)</summary><p>{mdi(public_text(cell))}</p></details>"
            "</article>")
    model = rl.extract(g.model_ref)
    b.append("<section class=\"doc-section\" id=\"theorem\"><header><h2><span class=\"rs-part\">b</span>The final theorem</h2></header>"
             "<p class=\"muted\">Each row of the survey is a generated Lean statement over the generated model "
             "of the variant. The statements are extracted from the library when this page is built.</p>"
             + "".join(parts) +
             "<article class=\"rs-row-card\" id=\"model\"><header><h3>The model they are stated over</h3></header>"
             f"<div class=\"rs-two\"><div class=\"rs-text\">{prose(g.sections.get('model', ''))}</div>"
             f"<div class=\"rs-code\">{lean_block(model)}</div></div></article></section>")

    # (c) the graph
    b.append("<section class=\"doc-section\" id=\"graph\"><header><h2><span class=\"rs-part\">c</span>Its dependency graph</h2></header>"
             "<p class=\"muted\">From the assumptions of the variant, through the generated model and the lemma "
             "files (each opens the step of the proof that uses it), to the final theorems and the rows they "
             "rest on. An edge between files is an import, after removing the imports implied by others. "
             "Hover or focus a node to see what it depends on.</p>"
             f"{page_graph(g)}</section>")

    # (d) the proof
    steps = []
    for i, s in enumerate(g.steps):
        check = (f"<p class=\"rs-check\"><b>Checked by computation.</b> {inline(s['check'])}</p>"
                 if s["check"] else "")
        codes = "".join(lean_block(d, opt) for d, opt in s["decls"])
        steps.append(f"<li class=\"rs-step\" id=\"step-{esc(s['id'])}\"><div class=\"rs-text\">"
                     f"<h3><span class=\"rs-num\">{esc(s['id'])}</span> {inline(s['title'])}</h3>"
                     f"{prose(s['body'])}{check}</div><div class=\"rs-code\">{codes}</div></li>")
    routine = (f"<div class=\"callout\"><strong>What the steps leave out</strong>{prose(g.sections['routine'])}</div>"
               if "routine" in g.sections else "")
    b.append("<section class=\"doc-section\" id=\"proof\"><header><h2><span class=\"rs-part\">d</span>The proof, text and Lean side by side</h2></header>"
             "<p class=\"muted\">Left: the step in words; the left column alone is the whole proof. Right: the "
             "Lean declarations of the step, with their file and lines; long proofs are folded.</p>"
             f"{routine}<ol class=\"rs-steps\">{''.join(steps)}</ol></section>")

    # (e) caveats
    secs = []
    for key, title in (("not-formalised", "What is not formalised"), ("caveats", "Caveats"),
                       ("differences", "Differences from the source")):
        if key in g.sections:
            secs.append(f"<h3>{title}</h3><div class=\"prose\">{prose(g.sections[key])}</div>")
    b.append("<section class=\"doc-section\" id=\"caveats\"><header><h2><span class=\"rs-part\">e</span>What is not formalised, caveats, and differences from the source</h2></header>"
             + "".join(secs) + "</section>")
    others = " · ".join(f"<a href=\"{x.slug}.html\">{esc(x.meta['nav'])}</a>" for x in all_groups if x is not g)
    b.append(f"<p class=\"muted rs-next\">Other result pages: {others} · <a href=\"{family_href(fam)}\">{esc(pr['name'])}: all results</a> · <a href=\"index.html\">all families</a></p>")
    b.append(rg.GRAPH_SCRIPT)
    b.append(ANCHOR_SCRIPT)
    return layout.page(g.meta["nav"], "\n".join(b), root="../", active="results")


#: A cold load of `page.html#step-N`: the browser jumps (instantly, see `style.css`, section 9)
#: before the web fonts swap in; once the fonts and the page have loaded, the target is aligned
#: again (unless the reader has already scrolled), and smooth scrolling is turned on.
ANCHOR_SCRIPT = """<script>
(function(){
  var d=document.documentElement,moved=false;
  function mark(){moved=true;}
  ['wheel','touchstart','keydown','mousedown'].forEach(function(e){addEventListener(e,mark,{passive:true,once:true});});
  function target(){var h=location.hash.slice(1);if(!h)return null;try{h=decodeURIComponent(h);}catch(e){}return document.getElementById(h);}
  var loaded=new Promise(function(r){if(document.readyState==='complete')r();else addEventListener('load',r);});
  var fonts=document.fonts&&document.fonts.ready?document.fonts.ready:Promise.resolve();
  Promise.all([loaded,fonts]).then(function(){requestAnimationFrame(function(){
    var t=target();if(t&&!moved)t.scrollIntoView({block:'start'});
    d.classList.add('rs-smooth');});});
})();
</script>"""


# ---------------------------------------------------------------- main

def check_links(path):
    """Every relative link of a written page resolves to a file (and its anchor exists)."""
    bad = []
    with open(path, encoding="utf-8") as f:
        text = f.read()
    ids = set(re.findall(r'\bid="([^"]+)"', text))
    for href in re.findall(r'\bhref="([^"]+)"', text):
        if href.startswith(("http://", "https://", "mailto:")):
            continue
        target, _, anchor = href.partition("#")
        if not target:
            if anchor and anchor not in ids:
                bad.append(href)
            continue
        full = os.path.normpath(os.path.join(os.path.dirname(path), target))
        if not os.path.isfile(full):
            bad.append(href)
        elif anchor and full.endswith(os.path.join("graph", "index.html")) and \
                re.fullmatch(r"(results|files)/[\w-]+", anchor):
            # a part view of the graph viewer is a route, not an id: the part's file must exist
            kind, part = anchor.split("/")
            if not os.path.isfile(os.path.join(os.path.dirname(full), kind, part + ".bin")):
                bad.append(href)
        elif anchor and full.endswith(".html"):
            with open(full, encoding="utf-8") as f:
                if f'id="{anchor}"' not in f.read():
                    bad.append(href)
    return bad


def main():
    srcs = sorted(glob.glob(os.path.join(SRC, "*.md")))
    if not srcs:
        raise BuildError(f"no sources in {SRC}")
    groups = [Group(p) for p in srcs]
    for g in groups:
        if g.slug.startswith("family-") or g.slug in ("index", "library-work"):
            raise BuildError(f"{g.path}: the name {g.slug} is taken by the family and index pages")
    submitted_html()          # the checks of submitted.json (not shown on the public pages)
    library = build_progress.imported_modules()
    recs = [r for r in build_progress.family_records() if r["fam"] in PROBLEMS]
    by_fam, lib = {}, []
    for e in load_accepted():
        fam = family_of(e)
        if fam in PROBLEMS:
            by_fam.setdefault(fam, []).append(e)
        else:
            lib.append(e)
    known = {r["fam"] for r in recs}
    for fam in by_fam:
        if fam not in known:
            raise BuildError(f"accepted.json: family {fam} has no record in the trackers")
    os.makedirs(OUT, exist_ok=True)
    written, fam_pages, redirects = [], {}, {}
    hubs = familyhub.collect([r["fam"] for r in recs], {r["fam"]: PROBLEMS[r["fam"]]["model"] for r in recs})

    def write(name, text):
        p = os.path.join(OUT, name)
        with open(p, "w", encoding="utf-8") as f:
            f.write(text)
        written.append(p)

    # A result or family page is rendered again only when its inputs changed (pagecache.py): the
    # survey data (shared), its own records (the key: the ledger's record of the family, its
    # accepted cards, its written-up results, the rows of its trackers), and the files its
    # rendering reads (the Lean files of the cards, the trackers).  Adding one accepted card
    # renders its family's page and the index only.
    import pagecache
    cache = pagecache.PageCache("build_results", shared=[PROBLEMS, MODELS, REFS])

    def cached(name, key, render):
        p = os.path.join(OUT, name)
        cache.page(p, key, render)
        written.append(p)

    for g in groups:
        cached(g.slug + ".html", ["result", g, groups], lambda: result_page(g, groups))
    for r in recs:
        fam = r["fam"]
        mine = [g for g in groups if g.pr["id"] == fam]
        contribs = by_fam.get(fam, [])
        if not (r["obligations"] or mine or contribs):
            continue
        fam_pages[fam] = len(contribs)
        cached(family_href(fam), ["family", fam, r, mine, contribs, sorted(library), family_status(fam), hubs[fam]],
               lambda: family_page(fam, r, mine, contribs, library, hubs[fam]))
        redirects["fam-" + fam] = family_href(fam)
        for e in contribs:
            redirects[f"hub-{e['task']}"] = f"{family_href(fam)}#c-{e['task']}"
    if lib:
        cached("library-work.html", ["library", lib, sorted(library)], lambda: library_page(lib, library))
        for e in lib:
            redirects[f"hub-{e['task']}"] = f"library-work.html#c-{e['task']}"
    first = sorted(groups, key=lambda g: int(g.meta.get("order", 99)))
    redirects["table"] = family_href(first[0].pr["id"]) + "#written" if first else "#families"
    redirects["accepted"] = "#families"
    write("index.html", index_page(groups, recs, fam_pages, sum(fam_pages.values()), len(lib), redirects, hubs))
    cache.save()
    bad = {os.path.relpath(w, HERE): check_links(w) for w in written}
    bad = {k: v for k, v in bad.items() if v}
    if bad:
        raise BuildError(f"broken links: {bad}")
    shown = familyhub.statement_counts()
    differ = sorted(r["fam"] for r in recs if r["fam"] in shown and hubs[r["fam"]]["entries"]
                    and shown[r["fam"]][1] not in (None, hubs[r["fam"]]["entries"][0]))
    if differ:
        print(f"note: statements/ counts the survey entries of {len(differ)} families differently from the "
              f"coverage report (shown here): {', '.join(differ[:6])}{', …' if len(differ) > 6 else ''}")
    print(f"wrote {len(written)} pages to site/results/ ({len(groups)} result groups, "
          f"{len(fam_pages)} family pages)")


if __name__ == "__main__":
    try:
        main()
    except (BuildError, rl.LeanRefError, KeyError, ValueError) as exc:
        print(f"build_results.py: ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
