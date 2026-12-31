"""The data of the progress ledger: the trackers, the generated claims, the classes of every row,
the families and their models.  Moved out of `build_progress.py` on 24 Nov 2026, so that the other
builders (the home page, the results, the false results, the statements) read it without importing
a builder; `build_progress` re-exports it, and an assignment such as `build_progress.WEAK = ...`
reaches this module.

It reads, at call time:
* `verify/survey/STATUS.md` (the tracker: families, variants, obligations);
* `verify/survey/<family>.md` (each family's table of obligations, with a status per row);
* the generated claims `MobilityMatters/Formalization/Claims/**` and the survey's applications
  `MobilityMatters/Survey/**`;
* the Lean files of the hierarchy planned in `DESIGN.md` (does the file exist, is it imported
  by `MobilityMatters.lean`, how many theorems does it prove);
* the survey data (`DATA`), `data/*.json` of the library, and the hub's work registry;
* the opencode workers running on this machine (from `ps` and the scratch logs).

`freeze()` (called by the builders) memoises the parsed inputs for the rest of the process: a
builder reads each tracker and the claims once instead of once per family.  Library users that do
not call it (`lean-hub/proof_tasks.py`, `scripts/rank_*.py`) keep the old behaviour; `read` always
returns the current text of a file.
"""
import datetime
import hashlib
import json
import glob
import html
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import layout  # noqa: E402
import progress_plan  # noqa: E402
from sitelib import mdi  # noqa: E402
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import claims_source  # noqa: E402


class _Joined:
    """A stand-in for a regex match: `group(1)` is the joined text."""
    def __init__(self, text):
        self.text = text

    def group(self, _i):
        return self.text


def read_claims():
    """The generated claims (one file per family since 12 Nov 2026), read through `read`."""
    return claims_source.claims_text(ROOT, read=lambda p: read(p))

esc = html.escape

# The files of the hierarchy, layer by layer (see DESIGN.md).
LAYERS = [
    ("Layer 0 — Common (each assumption once)", [
        ("Common/Schedule.lean", "schedulers: FSYNC, SSYNC, sequential, ASYNC"),
        ("Common/Round.lean", "the Look–Compute–Move engine"),
        ("Common/Memory.lean", "oblivious, finite memory, lights"),
        ("Common/Multiplicity.lean", "multiplicity detection"),
        ("Common/Frames.lean", "local frames: chirality, one axis, compass"),
        ("Common/Faults.lean", "crash and Byzantine faults"),
        ("Common/Goals.lean", "perpetual, terminating, time"),
    ]),
    ("Layer 1 — domains", [
        ("Graphs/Topology.lean", "port-labelled rings, grids, tori, trees, hypercubes"),
        ("Graphs/Robots.lean", "robots on graphs (luminous, φ-hop views)"),
        ("Graphs/AgentsRound.lean", "mobile agents (co-located communication, whiteboards)"),
        ("Plane/LCM.lean", "robots in the plane"),
        ("Matter/LCM.lean", "amoebots"),
    ]),
]

STATUS_WORDS = [
    ("NEGATION PROVED", "refuted"),
    ("WEAKENED", "weakened"),
    ("VACUOUS", "vacuous"),
    ("PROVED", "proved"),
    ("PARTIAL", "partial"),
    ("STATED ONLY", "stated"),
]


def read(path):
    try:
        with open(path, encoding="utf-8") as f:
            return f.read()
    except OSError:
        return ""


_IMPORT_LINE = re.compile(r"^(?:public\s+)?import (MobilityMatters\.[\w.]+)", re.M)
_IMPORTED = None


def imported_modules():
    """The modules of the library: everything `MobilityMatters.lean` imports, directly or through
    another module.  Since the split by assumption (November 2026) the root imports a variant's
    model, its assumption files and most shared layers only through other modules, so the direct
    imports alone undercount what the default build checks.  Read from the `import` lines of the
    sources; no Lean is run."""
    global _IMPORTED
    if _IMPORTED is None:
        seen, stack = set(), _IMPORT_LINE.findall(read(os.path.join(ROOT, "MobilityMatters.lean")))
        while stack:
            mod = stack.pop()
            if mod in seen:
                continue
            seen.add(mod)
            stack.extend(_IMPORT_LINE.findall(read(os.path.join(ROOT, mod.replace(".", "/") + ".lean"))))
        _IMPORTED = seen
    return _IMPORTED


def module_of(rel):
    return "MobilityMatters." + rel[:-5].replace("/", ".")


def count_theorems(text):
    return len(re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma)\s", text, re.M))


def live_counts():
    """The variants (survey data) and the obligations (generated `Claims.lean`) of every family.
    `verify/survey/STATUS.md` is a hand-kept file that lags behind the data; the totals of the page
    come from the data and from the generated file, which are the current truth."""
    import json
    variants = {}
    for path in problem_paths():
        try:
            d = json.loads(read(path))
        except Exception:
            continue
        variants[d["id"]] = len(d.get("variants", []))
    obligations, cur = {}, None
    for line in read_claims().splitlines():
        m = re.match(r"namespace (\w+)", line)
        if m:
            cur = m.group(1).replace("_", "-")
        # `: Prop :=` with no model argument: a row bound to its source model (segment-search, 4 Dec 2026)
        if re.match(r"def (obligation_|open_)\w+ (?:\(M : Model(?:WithClass|\.With(?:Nat|Real) [^)]*)?\)|: Prop :=)", line):
            obligations[cur] = obligations.get(cur, 0) + 1
    return variants, obligations


def tracker():
    """Rows: family, variants, obligations, status.  The status text is read from STATUS.md; the
    numbers of variants and obligations are the live ones (see `live_counts`), and the families
    that STATUS.md does not list are added."""
    status = {}
    for line in read(os.path.join(ROOT, "verify/survey/STATUS.md")).splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) >= 4 and cells[1].isdigit() and "total" not in cells[0]:
            status[cells[0]] = cells[3]
    variants, obligations = live_counts()
    fams = sorted(set(status) | set(variants) | set(obligations))
    return [(f, variants.get(f, 0), obligations.get(f, 0), status.get(f, "")) for f in fams
            if variants.get(f, 0) or obligations.get(f, 0)]


WEAK = set()

# The classes a tracker row can fall in, in the order of the headline. Each obligation row
# counts in exactly one class; only "proved" is a proof over the generated model of the variant.
CLASSES = [
    ("proved", "PROVED in the generated model", "tight",
     "A proof of the generated obligation over the variant's generated model, read from the "
     "tracker tables. Optimality rows derived from an upper and a lower bound, and backend "
     "exports of one proof to several rows, are rows, not independent results."),
    ("restricted", "PROVED only in a sub-family, a relaxation, a paper or library model, or a weakened form",
     "near",
     "Not a discharge of the generated row: the proof covers fewer instances, a stronger "
     "capability, another model, or the generator lost part of the bound."),
    ("pending", "PROVED, non-vacuity pending", "pend",
     "The generated statement is proved, but no admitted solver is exhibited yet, so the "
     "proof may be vacuous; not counted as proved until a solver is shown."),
    ("refuted", "refuted (negation proved)", "open", "The negation of the generated row is proved."),
    ("vacuous", "discharged vacuously or trivially", "gray",
     "True only because no algorithm of the model meets the goal; does not count."),
    ("partial", "partial proof or certification", "lean", "A proof exists with a remaining gate."),
    ("stated", "STATED ONLY", "line", "Stated over a concrete model; no proof yet."),
]
CLASS_KEYS = [k for k, *_ in CLASSES]

# Families other people work on (AGENTS.md, standing rules): no proof work here.
EXCLUDED = {"exploration-recolourable", "map-construction"}


def status_qualifier(status):
    """The qualifier written in parentheses right after the status word of a tracker cell:
    `PROVED (SUB-FAMILY: ...) (`name`)` gives `SUB-FAMILY: ...`.  Only the parenthesised
    groups that follow the status word directly count; prose further on (for example "the
    vacuous one was withdrawn") does not."""
    word = next((w for w, _ in STATUS_WORDS if status.startswith(w)), "")
    rest = status[len(word):]
    groups = []
    while True:
        rest = rest.lstrip(" *_")
        if not rest.startswith("("):
            break
        depth = 0
        for i, ch in enumerate(rest):
            depth += ch == "("
            depth -= ch == ")"
            if depth == 0:
                break
        inner = rest[1:i]
        if not inner.startswith("`"):        # a theorem name, not a qualifier
            groups.append(inner)
        rest = rest[i + 1:]
    return " ; ".join(groups)


def classify(status, weak=False):
    """The class (see CLASSES) of a tracker status cell, upper-cased."""
    qual = status_qualifier(status)
    if status.startswith("VACUOUS"):
        return "vacuous"
    if status.startswith("NEGATION PROVED"):
        return "refuted" if not qual and not weak else "restricted"
    if status.startswith("PROVED"):
        groups = [g.strip() for g in qual.split(";")]
        if any(g.startswith("VACUOUS") for g in groups):
            return "vacuous"
        if "NON-VACUITY PENDING" in qual or "NONVACUITY PENDING" in qual:
            return "pending"
        if weak:
            return "restricted"
        if not qual or qual.startswith("GENERATED"):
            return "proved"
        return "restricted"
    if status.startswith("WEAKENED"):
        return "restricted"
    if status.startswith("PARTIAL"):
        return "partial"
    # STATED ONLY, or a status word the tracker does not know ("REFUTED IN THE MODEL"):
    # the obligation is stated over a concrete model and is not settled
    return "stated"


# **Plane ASYNC rows.**  From 5 to 10 Nov 2026 an ASYNC run of the plane assembler followed the
# round step (no stale view), and an ASYNC upper bound proved over a plane model had to carry the
# qualifier "(SSYNC SEMANTICS)" (restricted class).  Since 11 Nov 2026 the ASYNC runs of the
# plane assembler are the **event runs** of `Assemble/PlaneEventModel.lean` (stale snapshots,
# robots seen while moving; `proof/plane-async-migration.md`): a row proved over a plane model
# is a real ASYNC result, and the qualifier must no longer appear on a plane row
# (`PLANE_ASYNC_QUALIFIER` is kept to check that).
PLANE_FAMILIES = {"gathering", "pattern-formation", "mutual-visibility",
                  "uniform-circle-formation", "scattering"}
PLANE_ASYNC_QUALIFIER = "SSYNC SEMANTICS"


def plane_async_variants():
    """The variant names (`formalize.variant_name`) of the plane families whose scheduler is
    `async` (recorded, or the family's default, `generate_models.PLANE_DEFAULTS`)."""
    if not hasattr(plane_async_variants, "cache"):
        scripts = os.path.join(ROOT, "scripts")
        if scripts not in sys.path:
            sys.path.insert(0, scripts)
        import generate_models as gm  # noqa: E402
        out = {}
        problems = gm.load_problems()
        for fam in PLANE_FAMILIES:
            p = problems.get(fam)
            out[fam] = set() if p is None else {
                gm.variant_name(v) for v in p["variants"]
                if (v.get("assumptions") or {}).get("scheduler",
                                                     gm.PLANE_DEFAULTS["scheduler"]) == "async"}
        plane_async_variants.cache = out
    return plane_async_variants.cache


def obligation_variants(fam):
    """obligation id -> the variant name of its assumptions, from Claims.lean."""
    ns = fam.replace("-", "_")
    claims_text = read_claims()
    # a family's claims are one block per variant file since 12 Nov 2026: join them all
    blocks = re.findall(r"^namespace " + re.escape(ns) + r"\n(.*?)^end "
                        + re.escape(ns) + r"$", claims_text, re.M | re.S)
    namespace = _Joined("\n".join(blocks)) if blocks else None
    text = namespace.group(1) if namespace else ""
    found = dict(re.findall(r"^def ((?:obligation|open)_\w+) \(M : Model(?:WithClass|\.With(?:Nat|Real) [^)]*)?\)\s+\(hassumptions : "
                            r"M\.assumptions = assumptions_(\w+)\)", text, re.M))
    # a row bound to its source model has no `hassumptions`: its variant is the `assumptions_<v>` its body names
    for m in re.finditer(r"^def ((?:obligation|open)_\w+) : Prop :=\n((?:[ \t]+[^\n]*\n)+)", text, re.M):
        v = re.search(r"\bassumptions_(\w+)", m.group(2))
        if not v:  # the body names a helper model: the variant is the last `assumptions_<v>` defined above it
            above = re.findall(r"^def assumptions_(\w+) : Assumptions", text[:m.start()], re.M)
            v = above and re.match(r"(\w+)", above[-1])
        if v:
            found.setdefault(m.group(1), v.group(1))
    return found


def plane_async_upper(fam, name, variants=None):
    """The row `name` of the family `fam` is an upper bound (a result or an optimality, not a
    lower bound and not an open question) of a plane variant whose scheduler is `async`."""
    if fam not in PLANE_FAMILIES or name.startswith(("obligation_lb_", "open_")):
        return False
    variants = obligation_variants(fam) if variants is None else variants
    return variants.get(name) in plane_async_variants()[fam]


PLANE_ASYNC_UNMARKED = []


_CLAIM_DEF_RE = re.compile(r"^def ((?:obligation|open)_\w+) (?:\(M : Model(?:WithClass|\.With(?:Nat|Real) [^)]*)?\)|: Prop :=)")


def _claims_ns_map():
    """Parse all family claim IDs in one linear pass over `read_claims()`."""
    by_ns, stack = {}, []
    for line in read_claims().splitlines():
        if line.startswith("namespace "):
            stack.append(line[10:].strip())
        elif line.startswith("end "):
            name = line[4:].strip()
            for i in range(len(stack) - 1, -1, -1):
                if stack[i] == name:
                    del stack[i:]
                    break
        elif (m := _CLAIM_DEF_RE.match(line)) and stack:
            cid = m.group(1)
            for ns in stack:
                by_ns.setdefault(ns, set()).add(cid)
    return by_ns


def claim_ids(fam):
    return set(_claims_ns_map().get(fam.replace("-", "_"), ()))


def _family_file_map():
    """Assign every `verify/survey/*.md` file to its longest matching family in one pass."""
    names = [r[0] for r in tracker()]
    by_fam = {}
    for path in sorted(glob.glob(os.path.join(ROOT, "verify/survey", "*.md"))):
        stem = os.path.basename(path)[:-3]
        owner = max((n for n in names if stem == n or stem.startswith(n + "-")),
                    key=len, default=None)
        if owner is not None:
            by_fam.setdefault(owner, []).append(path)
    return by_fam


def family_files(fam):
    return list(_family_file_map().get(fam, ()))


# **"How many" open questions** (AGENTS.md, rule of 12 Nov 2026).  A generated open question of
# the bare form `∃ c, ColourComplexityIs M c` / `∃ c, AgentComplexityIs M c` (or the `…IsT`
# and `…IsOn` forms) follows from any one solver by taking the least count, so a proof of it answers nothing.
# It counts as PROVED only when its status cites the **explicit value**, both halves: a statement
# `ColourComplexityIs[T] <model> <numeral>` or `AgentComplexityIs[T] <model> <numeral>`.  Without
# it, a PROVED row is booked in the class "discharged vacuously or trivially".
BARE_COMPLEXITY = re.compile(r"^def (open_\w+) \(M : Model\)[^\n]*\n\s*∃ c, "
                             r"(?:Colour|Agent)ComplexityIs(?:T|On)? M\b", re.M)
EXPLICIT_VALUE = re.compile(r"(?:AGENT|COLOUR)COMPLEXITYIS(?:T|ON)?\s+[\w.]+\s+"
                            r"(?:\([^()]*\)\s+)?\d+\b")


def bare_complexity_questions():
    """The open questions of `Claims.lean` stated as the bare existence of a complexity."""
    claims_text = read_claims()
    return set(BARE_COMPLEXITY.findall(claims_text))


def book(name, status, bare=frozenset(), weak=False):
    """The class of the row `name` with the (upper-cased) status cell `status`: `classify`, and
    the rule on the "how many" open questions (`BARE_COMPLEXITY`)."""
    cls = classify(status, weak=weak)
    if name in bare and cls == "proved" and not EXPLICIT_VALUE.search(status.replace("`", "")):
        return "vacuous"
    return cls


def family_rows(fam):
    """obligation id -> class, from verify/survey/<fam>*.md. A later table of the files
    overrides an earlier one. Only an exact generated identifier of the family counts; legends
    and summary rows do not, and each identifier counts once."""
    ids = claim_ids(fam)
    bare = bare_complexity_questions()
    variants = obligation_variants(fam) if fam in PLANE_FAMILIES else {}
    rows_seen = {}
    for path in family_files(fam):
        for line in read(path).splitlines():
            if not line.startswith("|") or "---" in line:
                continue
            cells = [c.strip().upper().strip("*_` ") for c in line.strip().strip("|").split("|")]
            status = next((c for c in cells
                           if any(c.startswith(word) for word, _ in STATUS_WORDS)), None)
            if status is None:
                continue
            names_in_row = re.findall(r"`((?:Claims\.[\w.]+\.)?(?:obligation|open|lb|optimal)_\w+)`", line)
            name = next((n.split(".")[-1] for n in names_in_row
                         if n.split(".")[-1] in ids), None)
            if name is not None:
                cls = book(name, status, bare, weak=name in WEAK)
                rows_seen[name] = cls
    return rows_seen


def family_counts(fam):
    """Counts of the classes in verify/survey/<fam>*.md (a family may be split in segments).
    "stated" is at least the number of obligations of the family applied to a concrete model
    somewhere under MobilityMatters/Survey that have no settled row."""
    counts = {k: 0 for k in CLASS_KEYS}
    rows_seen = family_rows(fam)
    for cls in rows_seen.values():
        counts[cls] += 1
    ns = fam.replace("-", "_")
    applied = set()
    for path in glob.glob(os.path.join(ROOT, "MobilityMatters", "Survey", "**", "*.lean"),
                          recursive=True):
        applied.update(re.findall(r"Claims\." + ns + r"\.(obligation_\w+)\s+\(?model_",
                                  read(path)))
    settled = sum(counts[k] for k in CLASS_KEYS if k != "stated")
    counts["stated"] = max(counts["stated"], len(applied) - settled)
    return counts, family_files(fam)


def derived_optimal(fam):
    """Rows of the family PROVED in the generated model that are optimality rows: they follow
    from an upper and a lower bound and are not independent results."""
    return sum(1 for name, cls in family_rows(fam).items()
               if cls == "proved" and name.startswith("obligation_optimal_"))


def variant_modules():
    """Rows for MobilityMatters/Variants/**: (rel, theorems, proved, conditional, stated, in library).
    The status counts are read from the status table in the module docstring."""
    out = []
    IMPORTED = imported_modules()
    for path in sorted(glob.glob(os.path.join(ROOT, "MobilityMatters/Variants/**/*.lean"), recursive=True)):
        text = read(path)
        head = text.split("\nnamespace ", 1)[0]
        cond = len(re.findall(r"CONDITIONAL|VACUOUS|PARTIAL", head))
        stated = len(re.findall(r"STATED ONLY|NOT STATED", head))
        proved = len(re.findall(r"\|\s*PROVED\b(?!\s*\()", head)) + len(re.findall(r"PROVED for|PROVED in|PROVED:", head))
        rel = os.path.relpath(path, ROOT)
        out.append((rel, count_theorems(text), proved, cond, stated, module_of(rel[len('MobilityMatters/'):]) in IMPORTED))
    return out

def workers():
    """The opencode workers running now: the brief each one works on."""
    try:
        out = subprocess.run(["ps", "-eo", "etime,command"], capture_output=True,
                             text=True, timeout=10).stdout
    except Exception:
        return []
    rows = []
    for line in out.splitlines():
        if "opencode run" not in line:
            continue
        m = re.search(r"scratchpad/([\w-]+)\.txt", line)
        if not m:
            continue
        etime = line.split()[0]
        brief = ""
        path = re.search(r"(/\S+/scratchpad/[\w-]+\.txt)", line)
        if path:
            text = read(path.group(1))
            t = re.search(r"TASK:\s*(.*)", text)
            brief = (t.group(1) if t else text.strip().splitlines()[-1] if text.strip() else "")
        rows.append((m.group(1), etime, brief[:220]))
    return sorted(rows)


DATA = "../MobilityMatters/data"


def problem_paths():
    """The problem files of the survey data. Since 28 October they live in one folder per
    section (`problems/<section>/<family>.json`); the flat layout is still read."""
    return sorted(set(glob.glob(os.path.join(DATA, "problems", "*.json")) +
                      glob.glob(os.path.join(DATA, "problems", "**", "*.json"), recursive=True)))


def survey_problems():
    """family id -> the problem's JSON, read once."""
    global _PROBLEMS
    if _PROBLEMS is None:
        _PROBLEMS = {}
        for path in problem_paths():
            try:
                d = json.loads(read(path))
            except Exception:
                continue
            _PROBLEMS[d["id"]] = d
    return _PROBLEMS


_PROBLEMS = None


def assumption_rows():
    """Every assumption value of the survey, (axis, value) -> scopes, Lean definitions, uses.

    A scope is a model (data/models/*.json) or a problem with axes of its own; the Lean
    definition of a value is found by its tag `-- atlas: <scope>/<axis>/<value>`."""
    import json
    vals = {}           # (axis, value) -> {"scopes": set, "level": ..., "label": ...}
    for path in sorted(glob.glob(os.path.join(DATA, "models", "*.json"))) + \
            problem_paths():
        try:
            d = json.loads(read(path))
        except Exception:
            continue
        for ax in d.get("axes", []) or []:
            if not isinstance(ax, dict):
                continue
            for v in ax.get("values", []) or []:
                key = (ax["id"], v["id"])
                e = vals.setdefault(key, {"scopes": set(), "label": v.get("short") or v.get("label", "")})
                e["scopes"].add(d["id"])
    uses = {}
    for path in problem_paths():
        try:
            d = json.loads(read(path))
        except Exception:
            continue
        for var in d.get("variants", []):
            for k, v in (var.get("assumptions") or {}).items():
                uses[(k, str(v))] = uses.get((k, str(v)), 0) + 1
    tags = {}
    for path in glob.glob(os.path.join(ROOT, "MobilityMatters", "**", "*.lean"), recursive=True):
        rel = os.path.relpath(path, os.path.join(ROOT, "MobilityMatters"))
        for i, line in enumerate(read(path).splitlines(), 1):
            m = re.match(r"\s*-- atlas: ([\w-]+)/([\w-]+)/([\w-]+)", line)
            if m:
                tags.setdefault((m.group(2), m.group(3)), set()).add(rel)
    rows = []
    for (axis, value), e in sorted(vals.items()):
        files = sorted(tags.get((axis, value), ()))
        rows.append((axis, value, e["label"], sorted(e["scopes"]), files, uses.get((axis, value), 0)))
    return rows


def new_results():
    """Rows of verify/survey/NEW-RESULTS.md: (result, family, report, status, lean, files)."""
    out = []
    for line in read(os.path.join(ROOT, "verify/survey/NEW-RESULTS.md")).splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) >= 6 and cells[3] in ("SOLVED", "PARTLY"):
            out.append(cells[:6])
    return out


def open_questions():
    import json
    n = 0
    for path in problem_paths():
        try:
            d = json.loads(read(path))
        except Exception:
            continue
        n += sum(len(v.get("open") or []) for v in d.get("variants", []))
    return n


def attack_order():
    """family -> rank, from verify/survey/ORDER.md."""
    out = {}
    for line in read(os.path.join(ROOT, "verify/survey/ORDER.md")).splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) >= 2 and cells[0].isdigit():
            out[cells[1]] = int(cells[0])
    return out


# The assemblers (DESIGN.md, layer 2): file, the survey model whose axes it assembles, and
# the families it serves (None: every family of that model not served by another assembler).
# The axes an assembler assembles are the ones its file marks `-- assembles: <axis>`.  The legacy
# engines `Assemble/GraphAgents.lean`, `Assemble/Plane.lean` and `Assemble/Search.lean` were
# retired on 17 Nov 2026 (hub task 139, `archive/legacy-engines-2026-11-17/`); the assembler of
# their models is the composed engine `Assemble/<Engine>/Compose.lean`, which reads one value file
# per axis and carries no such marks, so the axes the retired file marked are recorded here.
RETIRED_ASSEMBLES = {
    "Assemble/GraphAgents/Compose.lean": {
        "communication", "count", "direction", "dynamics", "faults", "graph-size", "ids", "initial",
        "node-memory", "start", "team", "termination", "timing", "topology"},
    "Assemble/Plane/Compose.lean": {
        "algorithm", "body", "faults", "frames", "memory", "movement", "multiplicity", "scheduler",
        "unit", "visibility"},
    "Assemble/Search/Compose.lean": {
        "algorithm", "communication", "domain", "exits", "faults", "goal", "movement", "robots",
        "speeds"},
}
ASSEMBLERS = [
    ("Assemble/GraphAgents/Compose.lean", "mobile-agents-on-graphs", None,
     "mobile agents on graphs"),
    ("Assemble/GraphRobots.lean", "mobile-agents-on-graphs",
     {"exploration-luminous", "oblivious-exploration", "exploration-recolourable",
      "ring-deployment"}, "luminous robots on graphs"),
    ("Assemble/Plane/Compose.lean", "mobile-robots-in-the-plane", None, "robots in the plane"),
    ("Assemble/Matter.lean", "programmable-matter", None, "amoebots"),
    ("Assemble/Search/Compose.lean", "search-in-geometric-domains", None,
     "search in geometric domains"),
]


def assembler_rows(imported):
    """Per assembler: status, axes covered / axes of its model, families and variants served."""
    import json
    model_axes, fam_model, fam_vars = {}, {}, {}
    for path in glob.glob(os.path.join(DATA, "models", "*.json")):
        d = json.loads(read(path))
        model_axes[d["id"]] = [a["id"] for a in d.get("axes", [])]
    for path in problem_paths():
        d = json.loads(read(path))
        fam_model[d["id"]] = d.get("model")
        fam_vars[d["id"]] = len(d.get("variants", []))
    special = set().union(*[f for _, _, f, _ in ASSEMBLERS if f])
    rows = []
    for rel, model, fams, what in ASSEMBLERS:
        served = sorted(f for f, m in fam_model.items()
                        if (f in fams if fams else (m == model and f not in special)))
        text = read(os.path.join(ROOT, "MobilityMatters", rel))
        covered = (set(re.findall(r"^\s*-- assembles: ([\w-]+)", text, re.M))
                   | (RETIRED_ASSEMBLES.get(rel, set()) if text else set()))
        axes = model_axes.get(model, [])
        if not text:
            st = "todo"
        elif module_of(rel) in imported:
            st = "done"
        else:
            st = "wip"
        rows.append((rel, what, st, len(covered & set(axes)), len(axes),
                     len(served), sum(fam_vars[f] for f in served)))
    return rows


def weakened_obligations():
    """Obligations whose generated statement lost the survey's bound ("could not be read off"):
    proving one of them proves less than the survey claims."""
    text = read_claims()
    out = set()
    pending = False
    for line in text.splitlines():
        if "could not be read off" in line:
            pending = True
        m = re.match(r"def (obligation_\w+)", line)
        if m:
            if pending:
                out.add(m.group(1))
            pending = False
    return out


def badge(text, kind):
    return f'<span class="pg-badge pg-{kind}">{esc(text)}</span>'


def ring_formalization_progress():
    """Show the ring checkpoint only while its checked evidence is current."""
    path = os.path.join(ROOT, "data", "ring-formalization-progress-2026-10-26.json")
    if not os.path.isfile(path):
        return ""
    checkpoint = json.loads(read(path))
    fresh = all(os.path.isfile(os.path.join(ROOT, p)) and
                hashlib.sha256(open(os.path.join(ROOT, p), "rb").read()).hexdigest() == h
                for p, h in checkpoint.get("evidence_files", {}).items())
    if not fresh or not checkpoint.get("evidence_files"):
        return '<h2>Ring formalization checkpoint</h2><p>Evidence changed; recheck required.</p>'
    items = []
    for row in checkpoint["results"]:
        link = row.get("page")
        title = f'<a href="{esc(link)}">{esc(row["title"])}</a>' if link else esc(row["title"])
        items.append(f'<li><b>{title}</b> {esc(row["detail"])}</li>')
    remaining = " ".join(checkpoint["remaining"])
    return ('<section id="ring-formalization"><h2>Ring formalization · 26 October 2026</h2>'
            '<p>' + esc(checkpoint["state_summary"]) + '</p>'
            '<p>Checked source proofs and phases. Supporting lemmas and scheduler exports '
            'are not counted as independent results.</p><ul>' + "".join(items) + '</ul>'
            '<p><b>Library check:</b> ' + esc(checkpoint["integration"]["summary"]) + '</p>'
            '<p><b>Remaining:</b> ' + esc(remaining) + '</p></section>')


def batch_progress(path=None):
    """Only count audited declarations whose recorded source hash still matches."""
    path = path or os.path.join(ROOT, "data", "formalization-batch-2026-10-24.json")
    if not os.path.isfile(path):
        return ""
    with open(path, encoding="utf-8") as f:
        batch = json.load(f)
    checked, seen, hashes = [], set(), {}
    for result in batch.get("verified", []):
        rel = result["file"]
        if rel not in hashes:
            source = read(os.path.join(ROOT, rel)).encode("utf-8")
            hashes[rel] = hashlib.sha256(source).hexdigest()
        name = result["name"]
        if name not in seen and hashes[rel] == result["source_sha256"]:
            checked.append(result)
            seen.add(name)
    headline = sum(r["kind"] == "headline" for r in checked)
    support = len(checked) - headline
    details = []
    for module in batch.get("modules", []):
        results = [r for r in checked if r["file"] == module["file"]]
        main = sum(r["kind"] == "headline" for r in results)
        details.append(f'<tr><td>{esc(module["label"])}</td><td>{len(results)}</td>'
                       f'<td>{main}</td><td>{esc(module["scope"])}</td></tr>')
    table = ('<table><thead><tr><th>Module</th><th>Checked</th><th>Principal</th>'
             '<th>Scope</th></tr></thead><tbody>' + ''.join(details) + '</tbody></table>')
    audit = batch.get("statement_audit")
    audit_note = ""
    if audit:
        audit_note = ('<section id="statement-audit"><h2>Claude’s statement audit</h2>'
                      f'<p class="muted">Snapshot reviewed {esc(audit["reviewed"])}.</p>'
                      + ''.join(f'<p>{esc(audit[key])}</p>'
                                for key in ("committed", "working_tree", "validation"))
                      + '</section>')
    panel_id = esc(batch.get("panel_id", "current-proof-batch"))
    title = esc(batch.get("title", "Current proof batch"))
    return (f'<section id="{panel_id}"><h2>{title}</h2>'
            f'<div class="pg-headline"><b>{len(checked)} / {batch["target"]}</b> additional '
            'Lean lemmas and theorems checked.</div>'
            f'<p>{headline} principal results and {support} supporting lemmas. '
            'Each counted declaration passed a module build and an axiom audit; '
            'its source still matches the checked version. Drafts and reused aliases do not count.</p>'
            f'<p>The earlier {batch["baseline_results"]} checked statements were committed as '
            f'<code>{esc(batch["baseline_commit"])}</code> and are excluded from this batch. '
            'These counts are separate from the discharged survey claims above.</p>'
            + table + '</section>' + audit_note)


def bridge_queue():
    path = os.path.join(ROOT, "data", "bridge-queue-2026-10-24.json")
    if not os.path.isfile(path):
        return ""
    report = json.loads(read(path))
    rows = []
    for row in report.get("rows", []):
        status = row["status"]
        if status == "EXECUTION ADAPTER CHECKED":
            sources = row.get("checked_sources", {})
            if not sources or not all(
                    hashlib.sha256(read(os.path.join(ROOT, rel)).encode("utf-8")).hexdigest() == digest
                    for rel, digest in sources.items()):
                status = "RECHECK REQUIRED"
        rows.append(f'<tr><td>{row["rank"]}</td><td>{esc(row["result"])}</td>'
                    f'<td>{esc(row["difficulty"])}</td><td>{esc(row["next"])} '
                    f'<span class="muted">{esc(row["claim_status"])}</span></td>'
                    f'<td>{esc(status)}</td></tr>')
    return ('<section id="bridge-queue"><h2>Remaining bridges, easiest first</h2>'
            f'<p>{esc(report["criterion"])}</p>'
            '<p>An execution adapter is an intermediate milestone. The completed-claim '
            'total changes only after the exact obligation and its witnesses pass verification.</p>'
            '<table><thead><tr><th>Rank</th><th>Result</th><th>Difficulty</th>'
            '<th>Remaining work and scope</th><th>Status</th></tr></thead><tbody>'
            + ''.join(rows) + '</tbody></table></section>')


def bridge_progress():
    path = os.path.join(ROOT, "data", "survey-bridges-2026-10-24.json")
    if not os.path.isfile(path):
        return ""
    report = json.loads(read(path))
    rows = []
    for row in report.get("rows", []):
        sources = row.get("checked_sources", {})
        current = sources and all(
            hashlib.sha256(read(os.path.join(ROOT, rel)).encode("utf-8")).hexdigest() == digest
            for rel, digest in sources.items())
        status = row["status"]
        if (status == "PROVED" or status.startswith("NATIVE PROOF CHECKED")) and not current:
            status = "RECHECK REQUIRED"
        validation = row.get("validation", {})
        checks = " · ".join(validation[key] for key in ("build", "axiom_audit", "models")
                            if key in validation)
        rows.append(f'<tr><td><code>{esc(row["claim"])}</code></td>'
                    f'<td>{esc(status)}</td><td>{esc(row["result"])}'
                    f'<p class="muted">{esc(checks)}</p></td>'
                    f'<td><code>{esc(row["theorem"])}</code></td></tr>')
    return ('<section id="bridge-progress"><h2>Bridges into the survey models</h2>'
            '<p>A bridge connects the operational proof to the generated variant model, '
            'its admitted instances, goal and resource measures. These are the discharges '
            'that advance the survey totals.</p>'
            '<table><thead><tr><th>Survey claim</th><th>Status</th><th>Result and scope</th>'
            '<th>Bridge theorem</th></tr></thead><tbody>' + ''.join(rows) + '</tbody></table></section>')


def remaining_tasks():
    """Complete generated-ID inventory; estimates remain distinct from proof checks."""
    path = os.path.join(ROOT, "data", "remaining-tasks-2026-10-25.json")
    if not os.path.isfile(path):
        return ""
    report = json.loads(read(path))
    groups = sorted(report["work_groups"], key=lambda row: row["overall_rank"])
    rows = []
    for row in groups:
        ids = "<br>".join(f'<code>{esc(key)}</code>' for key in row["obligation_keys"])
        rows.append(f'<tr><td>{row["overall_rank"]}</td>'
                    f'<td>{esc(row["family"])} / {esc(row["variant"])}</td>'
                    f'<td>{row["difficulty_tier"]} · {esc(row["readiness"])}</td>'
                    f'<td>{esc(row["evidence"])}<br>{esc(row["next_task"])}'
                    f'<details><summary>{len(row["obligation_keys"])} exact obligations</summary>'
                    f'{ids}</details></td></tr>')
    return ('<section id="remaining-tasks"><h2>All remaining tasks, ranked</h2>'
            f'<p>The inventory covers <b>{report["generated_total"]}</b> generated definitions: '
            f'<b>{report["actionable_unresolved_total"]}</b> unresolved proof obligations in '
            f'<b>{len(groups)}</b> work groups, '
            f'<b>{len(report["textual_question_tasks"])}</b> open-question statement audits, '
            f'and <b>{report["excluded_total"]}</b> entries in the two excluded families. '
            'Completed tracker rows are outside this queue.</p>'
            '<p>Tier 1 is smallest; tier 5 needs the most work. Estimates for unaudited groups '
            'use existing model and variant coverage. They are planning estimates, not verified proofs. '
            'A vacuous or weakened theorem remains unfinished here.</p>'
            f'<details><summary>Show all {len(groups)} ranked work groups</summary>'
            '<table><thead><tr><th>Rank</th><th>Family / variant</th><th>Difficulty and evidence</th>'
            '<th>Missing work and next task</th></tr></thead><tbody>'
            + ''.join(rows) + '</tbody></table></details></section>')


def dependency_queues():
    """Render the source registry; unaudited proofs receive no difficulty rank."""
    path = os.path.join(ROOT, "data", "work-registry.json")
    if not os.path.isfile(path):
        return ""
    registry = json.loads(read(path))
    counts = registry["counts"]
    queue_labels = [
        ("contract_model_repairs", "Contract and model assessment",
         "Check the source statement and enforced assumptions; includes tasks waiting on audit."),
        ("ready_proof_bridges", "Proof bridges ready to start",
         "Proof tasks enter this queue after their statement and required semantics are checked."),
        ("reviewed_frontier", "Reviewed proof work and prerequisites",
         "Explicit source-audited tasks; unresolved prerequisites remain visible."),
        ("source_audits", "Source statements awaiting review",
         "Recover precise hypotheses, quantifiers, parameter knowledge and resource meanings."),
        ("mathematical_research", "Mathematical research",
         "Record an identified missing argument before assigning a formal proof."),
        ("supporting_algorithm_counterexamples", "Counterexamples to named algorithms",
         "These address the specified program; they carry their own completion criteria."),
    ]
    queue_rows = []
    for key, label, purpose in queue_labels:
        members = registry["queues"].get(key, [])
        queue_rows.append(f'<tr><td>{esc(label)}</td><td>{len(members)}</td>'
                          f'<td>{esc(purpose)}</td></tr>')
    review_rows = []
    for source_id, review in sorted(registry.get("source_reviews", {}).items()):
        repairs = review.get("required_repairs", [])
        if not repairs:
            continue
        review_rows.append('<tr><td><code>' + esc(source_id) + '</code></td><td>'
                           + esc("; ".join(repairs)) + '</td></tr>')
    families = {}
    reviewed = registry.get("source_reviews", {})
    for record in registry["source_records"]:
        family = record["source_id"].split("/", 1)[0]
        row = families.setdefault(family, {"sources": 0, "reviewed": 0,
                                          "generated": set(), "excluded": False})
        row["sources"] += 1
        row["reviewed"] += int(record["source_id"] in reviewed)
        row["generated"].update(record["generated_declarations"])
        row["excluded"] = record["excluded_family"]
    family_rows = []
    for family, row in sorted(families.items()):
        status = "Excluded by standing instruction" if row["excluded"] else "Source and model audit"
        family_rows.append(f'<tr><td>{esc(family)}</td><td>{row["sources"]}</td>'
                           f'<td>{len(row["generated"])}</td><td>{row["reviewed"]}</td>'
                           f'<td>{esc(status)}</td></tr>')
    def format_task_status(status):
        if not isinstance(status, str) or not status.strip():
            status = "Unavailable or malformed"
        return 'Historical snapshot status: ' + esc(status) + '; current validity unverified'

    frontier_rows = []
    for task in registry["tasks"]:
        if not task["id"].startswith("frontier/"):
            continue
        detail = task.get("details", {})
        frontier_rows.append('<tr><td>' + esc(task["title"]) + '</td><td>'
                             + format_task_status(task.get("status"))
                             + ('<p class="muted">Historical snapshot text (not current verification): '
                                + esc(str(detail["draft_status"])) + '</p>'
                                if detail.get("draft_status") else '') + '</td><td>'
                             + esc(detail.get("effort_band", "unranked")) + '</td><td>'
                             + esc(detail.get("deliverable", "")) + '</td></tr>')
    frontier = ('<details id="reviewed-proof-frontier"><summary>Reviewed proof frontier: '
                + str(len(frontier_rows)) + ' tasks</summary>'
                '<p>These source-audited candidates have explicit prerequisites. Statement repair '
                'comes first; the evenly spaced ring obstruction has a shorter remaining proof '
                'chain than the two-colour gathering algorithm. Unreviewed families remain '
                'unranked as proofs. All task statuses are historical snapshot values, not current '
                'validity; revalidation is required.</p>'
                '<table><thead><tr><th>Task</th><th>Status</th><th>Remaining effort</th>'
                '<th>Deliverable</th></tr></thead><tbody>' + ''.join(frontier_rows)
                + '</tbody></table></details>') if frontier_rows else ""
    certificates = registry.get("source_result_validation")
    # The registry is a snapshot, not a runtime validation of its certificates.
    # Treat every entry as historical, regardless of status, hashes or ownership.
    certificates_valid = isinstance(certificates, dict)
    if not certificates_valid:
        certificates = {}
    certified_rows = []
    for key, entry in certificates.items():
        entry = entry if isinstance(entry, dict) else {}
        result = entry.get("result_id")
        scope = entry.get("scope")
        sources = entry.get("source_ids")
        valid = (isinstance(result, str) and bool(result.strip())
                 and isinstance(scope, str) and bool(scope.strip())
                 and isinstance(sources, list) and bool(sources)
                 and all(isinstance(s, str) and s.strip() for s in sources))
        result = result if isinstance(result, str) and result.strip() else str(key)
        scope = scope if isinstance(scope, str) and scope.strip() else "Unavailable"
        source_text = ('<br>'.join(esc(s) for s in sources if isinstance(s, str) and s.strip())
                       if isinstance(sources, list) else '') or 'Unavailable'
        certified_rows.append('<tr><td><code>' + esc(result) + '</code></td><td>'
                              + esc(scope) + '</td><td><code>' + source_text + '</code></td><td>'
                              + ('Historical record' if valid else 'Malformed entry') + '</td></tr>')
    certified = ('<details open id="verified-source-bridges"><summary>Historical source/model bridge '
                 'snapshot claims: ' + str(len(certificates)) + '</summary>'
                 '<p>These are stored snapshot claims, not current certifications; current freshness '
                 'is unverified and revalidation is required. Stale or missing evidence does not '
                 'imply the result is false. Record completeness here concerns only displayed fields, '
                 'not the presence or validity of proof evidence. Entries are separate from the '
                 'legacy generated-obligation total.</p>'
                 '<table><thead><tr><th>Result</th><th>Recorded scope</th><th>Source record</th>'
                 '<th>Entry</th></tr></thead><tbody>' + ''.join(certified_rows) + '</tbody></table></details>') if certificates_valid else (
                 '<p>Source/model bridge snapshot collection unavailable or invalid; '
                 'current verification is unknown. This does not imply any result is false.</p>')
    shared_rows = ''.join(
        '<li>' + esc(task["title"]) + ': <b>' + format_task_status(task.get("status")) + '</b></li>'
        for task in registry["tasks"] if task["id"].startswith("prereq/"))
    gaps = ('<details><summary>Reviewed source-result gaps</summary><table><thead>'
            '<tr><th>Source result</th><th>Remaining work</th></tr></thead><tbody>'
            + ''.join(review_rows) + '</tbody></table></details>') if review_rows else ""
    return (
        '<section id="bridge-queue"><h2>Work ordered by dependencies</h2>'
        f'<p>In the stored catalogue snapshot, <b>{esc(str(counts["source_records"]))}</b> source records are retained and '
        f'all <b>{esc(str(counts["generated_ids"]))}</b> generated definitions are linked. '
        f'<b>{esc(str(counts["fresh_source_reviews"]))}</b> source reviews were recorded as fresh in the snapshot; '
        f'<b>{esc(str(counts["source_audits_pending"]))}</b> active records await review. '
        f'The <b>{esc(str(counts["excluded_source_records"]))}</b> source records in the excluded '
        'families remain outside the work queues. '
        f'<b>{esc(str(counts["artifact_link_audits_pending"]))}</b> local file records await linkage audit.</p>'
        '<p>This file count is a historical, scoped snapshot, not a current inventory or theorem discovery. '
        'For a read-only comparison with that scope and a path list of Lean files under '
        '<code>MobilityMatters/</code> and <code>MobilityMatters.lean</code> outside it, run '
        '<code>python3 scripts/build_statement_catalogue.py --audit-artifacts</code>. '
        'It does not certify proof status or discover all Lean theorems.</p>'
        '<p>Source review, model correctness and theorem verification have separate gates. '
        'Historical bridge claims and task statuses do not establish current validity. '
        'New proof tasks receive '
        'a difficulty rank after their prerequisites have been inspected; the former '
        f'{esc(str(counts["legacy_work_groups"]))}-group file-coverage order is retained as historical metadata.</p>'
        '<table><thead><tr><th>Queue</th><th>Tasks</th><th>Next action</th></tr></thead><tbody>'
        + ''.join(queue_rows) + '</tbody></table>'
        '<details><summary>Shared prerequisites</summary><ul>' + shared_rows + '</ul></details>'
        + certified + frontier + gaps
        + '<details id="remaining-tasks"><summary>Coverage of all families</summary>'
        '<table><thead><tr><th>Family</th><th>Source records</th><th>Generated definitions</th>'
        '<th>Reviewed source records</th><th>Disposition</th></tr></thead><tbody>'
        + ''.join(family_rows) + '</tbody></table></details></section>')


def formalization_checkpoint():
    """A dated, scoped checkpoint; not a live certification or theorem count."""
    return ('<section id="canonical-formalization-checkpoint"><h2>Canonical formalization checkpoint</h2>'
            '<p class="muted">1 November 2026 · targeted checks plus a full library build; not a source certification.</p>'
            '<ul><li><b>Two-robot wireless disk evacuation, lower bound and optimality:</b> every admissible '
            'solving strategy of the unchanged generated model has deadline at least 1 + 2π/3 + √3 '
            '(Czyzowicz 2014, Theorem 4). The source measure lemma is replaced by a finite argument: 3N '
            'equally spaced exits forming N inscribed equilateral triangles, the packing bound, attained '
            'first hits, agreement of runs up to the earlier first hit and the chord adversary. With the '
            'existing A2 upper bound this also discharges the optimality row: two new rows, one new owner. '
            'See <code>verify/disk-two-wireless-lower.md</code>.</li>'
            '<li><b>Three-robot wireless disk evacuation:</b> the source upper bound '
            '&lt; 4.22 (Algorithm A3) is proved: two opposite scan fronts and a short-arc robot '
            'that returns through the centre, actual first discovery, an exact chord budget '
            'with a polynomial certificate, and the deadline 3 + y + 1/200 proved strictly below '
            '4.22. The same protocol solves every well-formed instance of the unchanged generated '
            'model. One new row, two backend exports, one new owner; the lower bound ≈ 4.159 '
            'remains open. See <code>verify/disk-three-wireless-upper.md</code>.</li>'
            '<li><b>Native line evacuation:</b> the deadline-unit defect is repaired: '
            'unit-speed all-robot line tasks use ratio × exit distance, while the algorithm, '
            'trajectories, admission and measured ratio stay unchanged. Existing wireless '
            'upper 3 and face-to-face upper 9 now cover every native well-formed world '
            'for each fixed k ≥ 2. Four existing upper rows gain backend exports; no new '
            'mathematical results or rows. Native wireless lower 3 and derived optimality are now also '
            'proved from two legal admitted worlds, with one canonical two-run proof and '
            'an admitted cost-two candidate. Native F2F lower-nine, distinct speeds and rays '
            'remain open. See <code>verify/line-native-upper-bridges.md</code> and '
            '<code>verify/line-native-wireless-lower.md</code>.</li>'
            '<li><b>Two-robot wireless disk evacuation:</b> the upper bound '
            '1 + 2π/3 + √3 is proved for the concrete opposite-arc/chord protocol, with actual '
            'first discovery and permanent completion. The same algorithm now solves every '
            'well-formed instance of the unchanged generated model, preserving actual exits '
            'and real cost—not just specially embedded worlds. One new row, two backend '
            'exports; the lower bound and optimality are now proved (1 November, above). See '
            '<code>verify/disk-two-wireless-upper.md</code>.</li>'
            '<li><b>Every positive team, face-to-face disk evacuation:</b> for every k ≥ 1, '
            'one fixed exact-k algorithm achieves the real bound 3 + 2π/k in the unchanged '
            'generated model. The generator and obligation now preserve this full numerical '
            'family rather than finite-time feasibility; no tracker override was used. '
            'It generalizes the same A4 owner: the old three-robot '
            'program is definitionally equal and its coverage proof now delegates to the '
            'general one. One additional upper row, no additional owner; the asymptotic '
            'lower and near-optimality remain open. See <code>verify/disk-many-f2f-upper.md</code>.</li>'
            '<li><b>Three-robot face-to-face disk evacuation:</b> the source upper bound '
            '3 + 2π/3 is now proved for a concrete sector-scan, centre-rendezvous protocol. '
            'Unit speed, disk confinement, actual discovery and communication, and permanent '
            'simultaneous completion are checked. The same protocol now covers all original '
            'well-formed generated instances, with first-world discovery and meeting witnesses '
            'for native face-to-face communication. This strengthens the existing upper row, '
            'with no additional row or owner and no optimality claim. See '
            '<code>verify/disk-three-f2f-upper.md</code>.</li>'
            '<li><b>New wireless evacuation lower bound:</b> the real competitive ratio on '
            'the line is at least 3. Parallel Sol work proved the opposite-exit argument at every '
            'radius, with a nonvacuous solver for every team of at least two. Two cited lower-bound '
            'rows and derived exactness are now discharged: <b>one independent lower-bound result, '
            'three obligation rows</b>, not three new results. The original hand-written '
            'endpoints now also have native wireless lower/optimality exports; the two-run '
            'infimum proof is shared, not repeated. See '
            '<code>verify/line-wireless-ratio-three.md</code>.</li>'
            '<li><b>Face-to-face evacuation upper bound:</b> two source rows now have a real '
            'upper-bound proof of 9, using one synchronized-doubling adapter and the existing '
            'line-search analysis. All robots reach the exit simultaneously. The normalized '
            'domain is distance at least 1; the two-robot Baeza-Yates protocol and its stronger '
            'scale-free statement are not transcribed. No new lower bound or optimality is '
            'claimed. See <code>verify/line-f2f-upper-nine.md</code>.</li>'
            '<li><b>Junction-start rays evacuation:</b> upper 3, lower 3 and derived optimality '
            'are proved for exactly m robots on m ≥ 2 intrinsic metric rays. This adds three '
            'obligation rows, not three independent proofs: the lower argument is now shared '
            'with the line result. The model-level lower export specializes the source to k=m; '
            'no full varying-team model endpoint or permanent stopping is claimed. See '
            '<code>verify/rays-junction-ratio-three.md</code>.</li>'
            '<li><b>Oriented-grid corollaries:</b> the time Ω(√k) and counted-memory Ω(log k) '
            'rows are now exported from the same two canonical grid proofs. The models already '
            'grant coordinates; this is not an inference from impossibility with fewer observations '
            'to impossibility with a compass. Two additional obligation rows, zero new independent '
            'proofs. Full compass-engine equivalence and fault-variant reductions remain unproved. '
            'See <code>verify/grid-oriented-lower-exports.md</code>.</li>'
            '<li><b>Grid total-memory lower bound:</b> Ω(log k), counting identifiers, is now '
            'proved through an explicit stronger-observation relaxation with a universal solver '
            'and admitted zero-bit candidates. An exact paper-engine bridge and separate '
            'recoverable-ID accounting support the source memory convention; full CCM '
            'cross-write simulation and the generated free-ID assembler are not certified. '
            'This is one additional memory row, not a local upper bound. See '
            '<code>verify/grid-dispersion-memory.md</code>.</li>'
            '<li><b>New source TIME lower bound:</b> square-grid dispersion needs Ω(√k) '
            'synchronous rounds in the worst case. The exact survey row is proved through a '
            'nonvacuous stronger-capability movement relaxation, with an arbitrary-port paper-engine '
            'deadline projection. This is one additional claim, not a generated-model discharge; '
            'the local grid upper-bound rows remain open. See '
            '<code>verify/grid-dispersion-time.md</code>.</li><li><b>Ring exploration:</b> the corrected three-robot program has a formal serial-event '
            'proof for rings of size at least 10 not divisible by 3, in the stated multiplicity modes. '
            'Full paper ASYNC and source-rule correspondence remain open.</li>'
            '<li><b>Known-size memory:</b> a fixed-bound cycle endpoint consolidates the formal-model '
            'lower-bound witness; its goal is positional stability, not explicit halting.</li>'
            '<li><b>Torus checker:</b> a generic intersection-based avoidance checker accepts artificial '
            'graphs with infinite node-avoiding paths. These are not executions of Q4. A replacement '
            'union-based checker has conditional soundness; its graph checks and correspondence with '
            'the paper’s rule are not established.</li>'
            '<li><b>Persistent labels:</b> scratch Lean proofs connect sorted ranks to robot labels and '
            'construct selector runs for every label-frame schedule, conditional on graph closure and '
            'safety. Perpetual visitation additionally assumes union-check acceptance. This is an encoded '
            'selector, not a certified paper algorithm.</li>'
            '<li><b>Ownership and freshness:</b> 27 explicit canonical ownership entries are validated '
            'as metadata only. The existing wireless upper now has its own owner, separate from the '
            'lower obstruction—not a new mathematical result. Thirteen source-record/obligation/backend '
            'joins across seven owners are inventory links only, not proof or source certification. '
            'The stored full work-registry snapshot remains historical; the live ownership validator '
            'has these links. A read-only source audit finds all thirteen selected payloads and explicit '
            'contexts unchanged, but all thirteen remain blocked by whole-file hash drift. No hashes or '
            'certificates were refreshed; model/default semantics were not audited. See '
            '<code>verify/linked-source-drift.md</code>. Project-wide artifact and source-correspondence audits, stale ring '
            'certificates and clean dependency rebuild remain open.</li></ul>'
            '<p>Details: <code>docs/canonical-formalization-plan.md</code> and '
            '<code>scratch/lane-torus-checker/</code>. The four grid lower-bound rows, three wireless line rows, two face-to-face line upper rows, three rays rows, four disk upper rows and two disk lower/optimality rows add to the totals below; backend exports, aliases, proof reuse and derived exactness are not independent results.</p>'
            '</section>')


# ---------------------------------------------------------------- the page, model by model

#: The survey's models, in the order of the page; the focus model comes first.
FOCUS_MODEL = "mobile-agents-on-graphs"
MODEL_ORDER = ["mobile-agents-on-graphs", "mobile-robots-in-the-plane",
               "search-in-geometric-domains", "programmable-matter"]
#: The model an assembler builds, for a family the survey data does not place.
ASSEMBLER_MODEL = {"GraphAgents": "mobile-agents-on-graphs", "GraphRobots": "mobile-agents-on-graphs",
                   "Plane": "mobile-robots-in-the-plane", "Matter": "programmable-matter",
                   "Search": "search-in-geometric-domains"}
#: Extra segments of the headline bar, after CLASSES.
EXTRA_SEGMENTS = [
    ("untracked", "no row in a tracker table", "sunk",
     "A generated obligation with no status row in verify/survey/<family>.md."),
    ("excluded", "in the two excluded families", "excl",
     "Exploration of recolourable graphs and map construction: other people work on them."),
]


def camel(fam):
    return "".join(w.capitalize() for w in fam.split("-"))


def survey_models():
    out = {}
    for path in sorted(glob.glob(os.path.join(DATA, "models", "*.json"))):
        try:
            d = json.loads(read(path))
        except Exception:
            continue
        out[d["id"]] = d
    return out


def variant_model_counts(imported=None):
    """(variants with a generated model written, variants whose model is in the library).  A
    variant counts when a file under `Survey/<Family>` defines `model_<variant>` (the name of
    `generate_models.variant_name`); it is in the library when such a file is imported by
    `MobilityMatters.lean`, directly or not.  One variant counts once, whatever the number of
    paper or backend models that sit beside its generated one."""
    imported = imported_modules() if imported is None else imported
    scripts = os.path.join(ROOT, "scripts")
    if scripts not in sys.path:
        sys.path.insert(0, scripts)
    import generate_models as gm  # noqa: E402
    written = in_library = 0
    for fam, d in survey_problems().items():
        base = os.path.join(ROOT, "MobilityMatters", "Survey", camel(fam))
        defs = {}
        for path in glob.glob(base + ".lean") + glob.glob(os.path.join(base, "**", "*.lean"),
                                                         recursive=True):
            rel = os.path.relpath(path, os.path.join(ROOT, "MobilityMatters"))
            there = module_of(rel) in imported
            for name in re.findall(r"^\s*(?:noncomputable\s+)?def (model_\w+)", read(path), re.M):
                defs[name] = defs.get(name, False) or there
        for v in d.get("variants", []):
            name = "model_" + gm.variant_name(v)
            if name in defs:
                written += 1
                in_library += defs[name]
    return written, in_library


def family_assembler(fam):
    """The assembler the generated `Survey/<Family>/Models.lean` imports, or ""."""
    text = read(os.path.join(ROOT, "MobilityMatters", "Survey", camel(fam), "Models.lean"))
    m = re.search(r"^(?:public )?import MobilityMatters\.Assemble\.(\w+)", text, re.M)
    return m.group(1) if m else ""


def model_of_family(fam, assembler=""):
    d = survey_problems().get(fam, {})
    return d.get("model") or ASSEMBLER_MODEL.get(assembler, "unassigned")


def family_records():
    """One record per family: the survey's model, the generated obligations and the classes."""
    out = []
    for fam, nv, no, st in tracker():
        counts, files = family_counts(fam)
        asm = family_assembler(fam)
        excluded = fam in EXCLUDED or "SKIPPED" in st
        lb_ids = {i for i in claim_ids(fam) if i.startswith("obligation_lb_")}
        lb_counts = {k: 0 for k in CLASS_KEYS}
        for name, cls in family_rows(fam).items():
            if name in lb_ids:
                lb_counts[cls] += 1
        tracked = sum(counts.values())
        # Open questions (user, 28 Nov 2026: "report open questions separately"): the generated `open_*`
        # definitions are the questions of the survey that can be stated in Lean (the others are comments
        # in the claims files, hub task 347; `survey_open_questions` counts them all); they are counted
        # apart from the results and bounds, which are the statements a proof can settle.
        open_ids = {i for i in claim_ids(fam) if i.startswith("open_")}
        open_proved = sum(1 for name, cls in family_rows(fam).items()
                          if name in open_ids and cls == "proved")
        out.append({
            "open_total": len(open_ids), "open_proved": open_proved,
            "fam": fam, "name": survey_problems().get(fam, {}).get("name", ""),
            "model": model_of_family(fam, asm), "assembler": asm,
            "variants": nv, "obligations": no, "counts": counts, "files": files,
            "excluded": excluded,
            "untracked": 0 if excluded else max(0, no - tracked),
            "excluded_n": no if excluded else 0,
            "optimal": derived_optimal(fam),
            "lb_total": len(lb_ids), "lb_counts": lb_counts,
        })
    return out


def totals(records):
    tot = {k: 0 for k in CLASS_KEYS + ["untracked", "excluded", "obligations", "variants",
                                       "optimal", "families", "open", "open_proved"]}
    for r in records:
        if not r["excluded"]:
            for k in CLASS_KEYS:
                tot[k] += r["counts"][k]
            tot["open_proved"] += r.get("open_proved", 0)
        tot["open"] += r.get("open_total", 0)
        tot["untracked"] += r["untracked"]
        tot["excluded"] += r["excluded_n"]
        tot["obligations"] += r["obligations"]
        tot["variants"] += r["variants"]
        tot["optimal"] += r["optimal"]
        tot["families"] += 1
    return tot


def results_figure(tot):
    """(proved, total) over the results and bounds only: the generated obligations without the survey's
    open questions (`open_*`), which are reported separately (user, 28 Nov 2026)."""
    return tot["proved"] - tot["open_proved"], tot["obligations"] - tot["open"]


def survey_open_questions():
    """All open questions of the survey, stated in Lean or not (from the coverage report)."""
    m = re.search(r"^\| open question \| (\d+) \|", read(os.path.join(ROOT, "verify/survey/00-coverage.md")), re.M)
    if not m:
        raise ValueError("verify/survey/00-coverage.md has no line for the open questions")
    return int(m.group(1))


def coverage_summary():
    """Read the machine summary embedded in the reproducible entry coverage report."""
    text = read(os.path.join(ROOT, "verify/survey/00-coverage.md"))
    match = re.search(r'<!-- coverage-summary: (.+?) -->', text)
    if not match:
        raise ValueError("Run python3 scripts/coverage_report.py before building the site")
    summary = json.loads(match.group(1))
    if summary["definitions"] != totals(family_records())["obligations"]:
        raise ValueError("Coverage report is stale: generated definition total changed")
    return summary


def coverage_sentence():
    summary = coverage_summary()
    return (f'{summary["without_definition"]} of {summary["entries"]} survey entries '
            'have no generated obligation.')


def md_inline(text):
    """Render the inline Markdown and mathematics in a plan or result."""
    return mdi(text)


def short(text, n=150):
    text = " ".join(text.split())
    if len(text) <= n:
        return text
    cut = text[:n].rsplit(" ", 1)[0]
    # do not leave a code span open
    if cut.count("`") % 2:
        cut = cut[:cut.rfind("`")].rstrip()
    return cut + " …"


# ---------------------------------------------------------------- memoisation (24 Nov 2026)
#
# The ledger asks for the same family many times (the progress page, the home page and the
# results page each walk every family two or three times), and each question used to re-read the
# trackers and all of the generated claims: a build of the progress page opened a million files.
# A builder calls `freeze()` once its inputs are settled; from then on each of the functions below
# computes its answer once per process (per value of WEAK where the answer depends on it) and
# hands out copies, so a caller that changes the result does not change the next answer.

import copy as _copy  # noqa: E402
import time as _time  # noqa: E402

_FROZEN = False
_MEMO = {}
_LIVE_MEMO = {}
_LIVE_STAMP_CACHE = [0.0, None]


def _live_stamp():
    now = _time.monotonic()
    if _LIVE_STAMP_CACHE[1] is not None and now - _LIVE_STAMP_CACHE[0] < 0.25:
        return _LIVE_STAMP_CACHE[1]
    sig = []
    for pat in (
        os.path.join(ROOT, "verify/survey/*.md"),
        os.path.join(ROOT, "MobilityMatters/Formalization/Claims/**/*.lean"),
    ):
        for p in sorted(glob.glob(pat, recursive=True)):
            try:
                st = os.stat(p)
                sig.append((p, st.st_mtime_ns, st.st_size))
            except OSError:
                pass
    for p in problem_paths():
        try:
            st = os.stat(p)
            sig.append((p, st.st_mtime_ns, st.st_size))
        except OSError:
            pass
    val = hash(tuple(sig))
    _LIVE_STAMP_CACHE[:] = [now, val]
    return val


def freeze():
    """Memoise the parsed inputs for the rest of this process (see above)."""
    global _FROZEN
    _FROZEN = True


def _memo(fn, out=lambda r: r, weak=False, live=False):
    def wrapper(*args):
        if not _FROZEN:
            if not live:
                return fn(*args)
            stamp = _live_stamp()
            key = (fn.__name__, args, frozenset(WEAK) if weak else None)
            hit = _LIVE_MEMO.get(key)
            if hit is None or hit[0] != stamp:
                hit = (stamp, fn(*args))
                _LIVE_MEMO[key] = hit
            return out(hit[1])
        key = (fn.__name__, args, frozenset(WEAK) if weak else None)
        if key not in _MEMO:
            _MEMO[key] = fn(*args)
        return out(_MEMO[key])
    wrapper.__name__, wrapper.__doc__, wrapper.__wrapped__ = fn.__name__, fn.__doc__, fn
    return wrapper


def _noted(fn):
    """`read`, memoised, telling the page cache's trace (pagecache.py) about every file it returns,
    also when the text comes from the memo."""
    memo = _memo(fn)

    def read(path):
        pc = sys.modules.get("pagecache")
        if pc is not None:
            pc.note_file(path)
        return memo(path)
    read.__doc__, read.__wrapped__ = fn.__doc__, fn
    return read


read = _noted(read)
read_claims = _memo(read_claims, live=True)
live_counts = _memo(live_counts, out=lambda r: (dict(r[0]), dict(r[1])), live=True)
tracker = _memo(tracker, out=list, live=True)
_claims_ns_map = _memo(_claims_ns_map, live=True)
_family_file_map = _memo(_family_file_map, live=True)
claim_ids = _memo(claim_ids, out=set)
family_files = _memo(family_files, out=list)
bare_complexity_questions = _memo(bare_complexity_questions, out=set, live=True)
obligation_variants = _memo(obligation_variants, out=dict)
family_rows = _memo(family_rows, out=dict, weak=True)
family_counts = _memo(family_counts, out=lambda r: (dict(r[0]), list(r[1])), weak=True)
family_records = _memo(family_records, out=_copy.deepcopy, weak=True)
