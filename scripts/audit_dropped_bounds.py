#!/usr/bin/env python3
"""Audit: which bounds the survey states does `scripts/formalize.py` drop or weaken?

For every result (and every optimality claim, and every lower bound) of the survey, and every
measure the survey records a value for (agents/team, colours, memory, time/moves), this script
reads the value with the generator's own parser (`formalize.bound_of` and the composite forms
`plus_o_of`, `approx_ratio_of`, `real_bound_of`), runs the generator's emitters, and compares
the bound with the proposition actually emitted (after the team-from-instance reshaping).

A row is listed when a stated bound is not in the emitted proposition:

*   `unparsed`: the generator could not read the value, so the slot is `Bound.finite`
    (results/optimality) or no proposition is emitted (lower bounds);
*   `reshaped`: the value was read, but the emitted proposition no longer contains it (a
    team-shape function replaced the slot);
*   `team-from-instance`: an agent bound of a family whose team is the instance's (the
    agent slot is the team *class*, so a resource bound on the agents is not a measure of the
    algorithm any more) -- deliberate, listed separately.

    python3 scripts/audit_dropped_bounds.py            # summary on stdout
    python3 scripts/audit_dropped_bounds.py --json P   # every row, as JSON, to P

The generator writes nothing: its output goes to a temporary file.
"""
import json
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import formalize as F  # noqa: E402

ROWS = []
CTX = {}
EMITTED = {}


def _wrap(fn, kind):
    def inner(prob, v, rec, j, out, *a, **kw):
        CTX.clear()
        CTX.update(kind=kind, prob=prob, family=prob["id"], variant=v["id"], record=rec, j=j,
                   args=a, kwargs=kw, names=[])
        name = fn(prob, v, rec, j, out, *a, **kw)
        ctx = dict(CTX)
        ctx["name"] = name
        ROWS.append(ctx)
        return name
    return inner


_emit_def = F.emit_def


def emit_def(out, text, name, vn, prop, notes=()):
    before = len(out)
    _emit_def(out, text, name, vn, prop, notes)
    # the emitted proposition is the last line of what emit_def appended
    final = out[-2].strip() if out[-1] == "" else out[-1].strip()
    EMITTED[(getattr(out, "family", None), name)] = {"raw": prop, "final": final}
    CTX.setdefault("names", []).append(name)


F.emit_def = emit_def
F.emit_result = _wrap(F.emit_result, "result")
F.emit_lower_bound = _wrap(F.emit_lower_bound, "lower")


_emit_opt = F.emit_optimality


def emit_optimality(prob, v, meas, info, out):
    CTX.clear()
    VARIANTS[(prob["id"], v["id"])] = v
    CTX.update(kind="optimality", prob=prob, family=prob["id"], variant=v["id"], record=info, j=meas,
               names=[])
    name = _emit_opt(prob, v, meas, info, out)
    ctx = dict(CTX)
    ctx["name"] = name
    ROWS.append(ctx)
    return name


F.emit_optimality = emit_optimality

# The causes of a bound the generator cannot state, first match wins.  Each is (key, pattern,
# what the model would need).  The search families (real measure) are classified first.
SEARCH_FAMILIES = ("evacuation", "linear-search", "patrolling", "moving-target-search",
                   "chauffeuring")
CAUSES = [
    ("prose", r"\\text\{(?:decidable|cover time|exponential|optimal|depends|partition|cyclic|"
              r"[^}]*optimal)|^\\text\{exponential\}$|\\text\{cover time\}|\\to\s*\\tfrac|\\times\\text\{(?:partition|simple)\}|"
              r"\\text\{(?:optimal|simple)\}|\\text\{(?:NP-hard|weakly NP-hard|not )",
     "the survey's value is prose or relative to another algorithm (`optimal`, `partition`, "
     "`simple`, `cover time`, `exponential`), not a size bound"),
    ("opt", r"\\(?:text|mathrm|mathit)\{opt(?:imal)?\}|\bOPT\b",
     "the offline optimum of the instance (`opt`) as a measure"),
    ("unit", r"\\text\{\s*(?:pebbles|agents|bits each|bits)\s*\}",
     "a second resource (pebbles, agents) in the same cell, and the memory measured in it"),
    ("faults", r"(?<![A-Za-z\\])f(?![A-Za-z])",
     "the fault count `f` as a parameter (the models fix the budget at 1; `FAULT_AT_BUDGET` "
     "reads `f` at that budget only where the budget and the measure were reviewed)"),
    # since 6 Nov 2026 `Model.diameter` is a field, read in the variants of
    # `formalize.DIAMETER_VARIANTS`; what is left is outside them
    ("plane-diameter", r"\\Delta_0",
     "the diameter `Δ₀` of the initial configuration of the robots in the plane, a real "
     "quantity of the start; the plane assemblers have no graph, and `Model.diameter` is a "
     "graph diameter"),
    ("spanning-degree", r"\\Delta\^\*",
     "the least maximum degree `Δ*` of a spanning tree of the graph, as a field of the instance"),
    ("diameter", r"(?:(?<![A-Za-z\\_])|(?<=[kmn]))D(?![A-Za-z])",
     "`D` outside `DIAMETER_VARIANTS` of `scripts/formalize.py`: a dynamic graph (the "
     "diameter of which snapshot?), a directed graph, the depth of a rooted tree "
     "(collaborative exploration: `measures.depth`, routed by `collaborative_team_shape`), "
     "terms `o(1)`/`γ` the parser does not read, or a family not reviewed"),
    ("directed", r"\\Delta_\{?(?:out|in)|\\phi",
     "the out-degree `Δ_out` / the deficiency `φ` of a directed graph"),
    ("labels", r"\\lambda|\\ell|(?<![A-Za-z\\])L(?:_\{?\w+\}?)?(?![A-Za-z])|\\sigma_",
     "the label space (largest label `λ`/`L`, label length `ℓ`) or the amoebot boundary lengths "
     "(`L_out`, `L_max`) as a measure"),
    ("distance", r"(?<![A-Za-z\\])d(?![A-Za-z])|\\mathrm\{dist\}|\\mathrm\{ball\}|e\(d\)|w\(s",
     "the initial distance `d` (rendezvous, treasure hunt, energy delivery) or the dimension, as "
     "a field of the instance"),
    ("temporal", r"(?:(?<![A-Za-z\\])|(?<=k))T(?![A-Za-z])|n/s\)|\\eta|\\delta(?![A-Za-z])|\\mu|\\zeta|\\nu|"
                 r"\\sigma|\\mathrm\{tw\}|\\theta|\\kappa|\\vartheta|\\tau|\\gamma|T_A",
     "a temporal, structural or algorithmic parameter (`T`, `η`, `δ`, `μ`, `ζ`, `σ`, `tw`, "
     "`θ`, `κ`, `ϑ`, `τ`, `γ`) of the instance"),
    ("undefined", r"X\(n\)|(?<![A-Za-z])N(?![A-Za-z])|(?<![A-Za-z])B\)|(?<![A-Za-z])C$|"
                  r"O\(x\)|\bg\^|\\deg\(v\)|\|B\||\{n,g",
     "a quantity the model has no field for or the survey does not define in the cell "
     "(`X(n)`, the bound `N` on `n` the agents know, `B`, `C`, `x`, `g`, `deg(v)`, `|B|`)"),
    ("relation", r"\\le|\\ge|<|>|=",
     "a value with a side condition or a range (`(u ≤ 1/3)`, `k ≥ 8`, `5 ≤ k ≤ n-3`, `c ≥ 4`)"),
    ("exponential", r"\^\{1-\\varepsilon\}|\^\{\s*O\(|\^\{\s*n|\^\{\s*k|\^\{\s*\\|2\^|\^\{-?\d+/\d+\}|\^\{1/2\^x\}",
     "an exponent the size parser does not read (`n^{O(1)}` aside: rational or "
     "parameter exponents)"),
]
SEARCH_CAUSE = ("real-parameter", "the real value is written with a parameter of the instance or "
                "of the strategy (`k`, `f`, `u`, `v`, `w`, `x`, `y`, `α`, `σ`, `ρ`, `M`, `m`), "
                "piecewise, or with `sin`/`arccos`; `RBound` would need real accessors for "
                "these parameters")


def reasons(raw, family=None):
    s = str(raw)
    for key, pat, need in CAUSES:
        if key in ("prose", "opt", "unit") and re.search(pat, s):
            return [key]
    if family in SEARCH_FAMILIES:
        return [SEARCH_CAUSE[0]]
    for key, pat, need in CAUSES:
        if re.search(pat, s):
            return [key]
    return ["syntax"]


NEEDS = {k: n for k, _, n in CAUSES}
NEEDS[SEARCH_CAUSE[0]] = SEARCH_CAUSE[1]
NEEDS["syntax"] = "a form the size parser does not read (a log power, nested fractions, ...)"
NEEDS["team-from-instance"] = ("deliberate: the team is the instance's, so a resource bound on "
                               "the agents is a team class, and this class is not expressible")


MEASURES = ("agents", "colours", "memory", "time", "moves")


def stated_bounds(record, kind):
    """The (measure, raw) pairs the survey states for a record."""
    out = []
    if kind == "result":
        for m in MEASURES:
            raw = F.result_value(record, m)
            if m == "agents" and record.get("agents") is None and record.get("team") is not None:
                pass
            if raw is None:
                continue
            out.append((m, raw))
    return out


SLOTNAME = {"agents": "agents", "team": "agents", "colours": "colours", "memory": "memory",
            "time": "time", "moves": "time"}
HEADS = re.compile(r"(?<![A-Za-z])(RClaimAt|RClaimT|RClaim|ClaimT|Claim|ThetaBoundTimeT|ThetaBoundTime|"
                   r"ThetaBoundT|ThetaBound|MeetsOn) M ")


def _args(s, n):
    """The first n arguments of an application: bare words or balanced parentheses."""
    out = []
    i = 0
    for _ in range(n):
        while i < len(s) and s[i] == " ":
            i += 1
        if i >= len(s):
            return None
        if s[i] == "(":
            depth = 0
            for j in range(i, len(s)):
                if s[j] == "(":
                    depth += 1
                elif s[j] == ")":
                    depth -= 1
                    if depth == 0:
                        break
            out.append(s[i:j + 1])
            i = j + 1
        else:
            j = i
            while j < len(s) and s[j] != " ":
                j += 1
            out.append(s[i:j])
            i = j
    return out


def slots(final):
    """The measure slots of an emitted proposition, or None for a family-specific shape."""
    m = HEADS.search(final)
    if m is None:
        if "∀ d : ℕ" in final:
            # the degree-class reading of a Δ agent bound (`degree_class`)
            return {"agents": "Δ-class", "colours": None, "memory": None,
                    "time": "Bound.bigO" if "C *" in final else "Bound.finite"}
        if "M.time alg w : ℝ) ≤" in final:
            return {"agents": None, "colours": None, "memory": None, "time": "approx"}
        return None
    head = m.group(1)
    rest = final[m.end():]
    if head == "MeetsOn":
        a = _args(rest, 4)
        if a is None:
            return None
        return {"agents": "team-predicate", "colours": a[1], "memory": a[2], "time": a[3]}
    if head.startswith("RClaim"):
        a = _args(rest, 4)
        return {"agents": a[0], "colours": a[1], "memory": a[2], "time": a[3], "real": True}
    a = _args(rest, 4)
    if a is None:
        return None
    out = {"agents": a[0], "colours": a[1], "memory": a[2], "time": a[3]}
    if final.startswith("∃ C : ℕ, Claim"):
        out["time"] = "plus-O"
    return out


VARIANTS = {}


def reviewed_not_stated(row, record):
    """The reason the reviewed table `REAL_PARAM_VARIANTS` gives for not stating a record in
    the real parameters (G7), or None."""
    if record is None:
        return None
    entry = F.REAL_PARAM_VARIANTS.get((row["family"], row["variant"]))
    if entry is None:
        return None
    return (entry.get("not_stated") or {}).get(record)


def F_variant(row):
    return VARIANTS[(row["family"], row["variant"])]


def main():
    tmp = tempfile.NamedTemporaryFile(suffix=".lean", delete=False)
    tmp.close()
    saved = sys.argv
    sys.argv = ["formalize.py", "--out", tmp.name]
    import io
    import contextlib
    with contextlib.redirect_stdout(io.StringIO()):
        F.main()
    sys.argv = saved
    os.unlink(tmp.name)
    findings = []
    for row in ROWS:
        fam = row["family"]
        kind = row["kind"]
        rec = row["record"] or {}
        names = row.get("names") or []
        team_input = fam in F.TEAM_SHAPES_ENABLED and F.TEAM_ROLE.get(fam) == "input"
        if kind in ("result", "optimality"):
            if kind == "result":
                measure_time = (row.get("kwargs") or {}).get("extra_measure") or "time"
                ms = [m for m in MEASURES if not (m in ("time", "moves") and m != measure_time)]
                src = rec
            else:
                meas = row["j"]
                src = F.best_result(F_variant(row)) or {}
                ms = [meas] if meas in MEASURES or meas == "team" else []
            for name in names or [None]:
                em = EMITTED.get((fam, name)) if name else None
                final = em["final"] if em else None
                sl = slots(final) if final else None
                for m in ms:
                    raw = F.result_value(src, "agents" if m == "team" else m)
                    if raw is None:
                        continue
                    tag, value = F.bound_of(raw, "result")
                    if tag in ("finite", "impossible"):
                        continue
                    entry = {"family": fam, "variant": row["variant"], "kind": kind,
                             "name": name, "measure": m, "raw": str(raw),
                             "ref": src.get("ref"), "final": final,
                             "slot": None if sl is None else sl.get(SLOTNAME[m])}
                    if final is None:
                        if kind == "optimality":
                            continue
                        entry["cause"] = "no proposition"
                        entry["why"] = ["record emitted as a note"]
                        findings.append(entry)
                        continue
                    if sl is None:
                        # a family-specific shape (RoundUpper, CompetitiveUpper, AgentUpper,
                        # DivisibilityRingQuestion, ...): reviewed by hand, not a slot shape
                        continue
                    slot = sl.get(SLOTNAME[m])
                    if SLOTNAME[m] == "time" and sl.get("real"):
                        continue
                    if slot is None:
                        continue
                    if slot.strip("() ") != "Bound.finite":
                        continue
                    if m in ("agents", "team") and team_input:
                        entry["cause"] = "team-from-instance"
                        entry["why"] = ["the team is the instance's; the agent slot is the team class"]
                        findings.append(entry)
                        continue
                    if tag == "none":
                        entry["cause"] = "unparsed"
                        entry["why"] = reasons(raw, fam)
                        rp = reviewed_not_stated(row, ("result", row["j"]) if kind == "result"
                                                 else None)
                        if rp:
                            entry["why"] = ["real-parameter (reviewed, not stated)"]
                            entry["reason"] = rp
                    else:
                        entry["cause"] = "reshaped"
                        entry["why"] = ["parsed as %s but the emitted slot is Bound.finite"
                                        % F.bound_lean(tag, value, m)]
                    findings.append(entry)
        elif kind == "lower":
            measure = rec.get("measure", "")
            raw = rec.get("bound", "")
            tag, value = F.bound_of(raw, "lower")
            name = row.get("name")
            if tag in ("finite", "impossible"):
                continue
            entry = {"family": fam, "variant": row["variant"], "kind": kind, "name": name,
                     "measure": measure, "raw": str(raw), "ref": rec.get("ref"),
                     "final": EMITTED.get((fam, name), {}).get("final") if name else None}
            if name is not None:
                continue
            if measure not in F.MEASURE_FIELD:
                entry["cause"] = "measure not in model"
                entry["why"] = ["measure `%s` has no field" % measure]
            elif tag == "none":
                if F.is_search_family(row["prob"]) and F.real_bound_of(raw, "lower", rec.get("note", "")):
                    continue
                entry["cause"] = "unparsed"
                entry["why"] = reasons(raw, fam)
                rp = reviewed_not_stated(row, ("lower", row["j"]))
                if rp:
                    entry["why"] = ["real-parameter (reviewed, not stated)"]
                    entry["reason"] = rp
            else:
                entry["cause"] = "no proposition"
                entry["why"] = ["parsed (%s) but not emitted (per-instance table)" % tag]
            findings.append(entry)
    if "--json" in sys.argv:
        with open(sys.argv[sys.argv.index("--json") + 1], "w") as fh:
            json.dump(findings, fh, indent=1, ensure_ascii=False)
    from collections import Counter
    print("findings:", len(findings))
    print(Counter((f["kind"], f["cause"]) for f in findings))
    print(Counter(f["family"] for f in findings))
    why = Counter()
    for f in findings:
        for w in f["why"]:
            why[w] += 1
    print(why)


if __name__ == "__main__":
    main()
