#!/usr/bin/env python3
"""How coupled the families of the library are (12 Nov 2026).

For every family directory `MobilityMatters/Survey/<Dir>/` (one that has a `Models.lean`):

* `closure`: the project files in the import closure of the family's modules (the modules
  themselves included), and their CPU-minutes from `ownscratch/bench/times.tsv` (files missing
  from the table count 0 and are reported);
* `stmt_change`: how many project files a one-statement change in that family's claims
  invalidates: the reverse import closure of its claims file (`Formalization/Claims/<Family>.lean`
  if it exists, else the single `Formalization/Claims.lean`), the file itself included;
* globally, how many files depend on the framework core (`Formalization/Framework/Core.lean` if it
  exists, else `Formalization/Framework.lean`), on `TeamFromInstance`, and on the shared engines.

Usage:
    scripts/coupling_report.py [--json OUT.json] [--compare BEFORE.json] [--markdown]
"""
import argparse
import json
import os
import re
import statistics
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(ROOT, "MobilityMatters")
TIMES = os.path.join(ROOT, "ownscratch", "bench", "times.tsv")


def module_of(path):
    rel = os.path.relpath(path, ROOT)
    return rel[:-5].replace("/", ".")


def path_of(mod):
    return os.path.join(ROOT, mod.replace(".", "/") + ".lean")


def graph():
    imports = {}
    files = [os.path.join(ROOT, "MobilityMatters.lean")]
    for d, _, fs in os.walk(PKG):
        files += [os.path.join(d, f) for f in fs if f.endswith(".lean")]
    for f in files:
        mod = module_of(f)
        deps = []
        with open(f, encoding="utf-8") as fh:
            for line in fh:
                m = re.match(r"\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.*)", line)
                if m:
                    deps += [x for x in m.group(1).split() if x.startswith("MobilityMatters")]
                elif line.strip() and not line.startswith(("--", "/-", " ", "prelude")) \
                        and not line.startswith("import"):
                    if not line.startswith(("module", "public")):
                        break
        imports[mod] = [d for d in deps if os.path.exists(path_of(d))]
    return imports


def closure(imports, roots):
    seen, stack = set(), list(roots)
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        stack += imports.get(m, [])
    return seen


def reverse(imports):
    rev = {m: [] for m in imports}
    for m, ds in imports.items():
        for d in ds:
            rev.setdefault(d, []).append(m)
    return rev


def times():
    t = {}
    if os.path.exists(TIMES):
        with open(TIMES, encoding="utf-8") as fh:
            next(fh)
            for line in fh:
                parts = line.rstrip("\n").split("\t")
                if len(parts) >= 4:
                    try:
                        t[module_of(os.path.join(ROOT, parts[0]))] = float(parts[3])
                    except ValueError:
                        pass
    return t


def families():
    out = []
    sd = os.path.join(PKG, "Survey")
    for d in sorted(os.listdir(sd)):
        if os.path.isfile(os.path.join(sd, d, "Models.lean")):
            out.append(d)
    return out


def claims_module(imports, fam_dir):
    per = "MobilityMatters.Formalization.Claims.%s" % fam_dir
    return per if per in imports else "MobilityMatters.Formalization.Claims"


def core_module(imports):
    core = "MobilityMatters.Formalization.Framework.Core"
    return core if core in imports else "MobilityMatters.Formalization.Framework"


def report():
    imports = graph()
    rev = reverse(imports)
    tm = times()
    fams = {}
    for fam in families():
        mods = [m for m in imports if m.startswith("MobilityMatters.Survey.%s." % fam)]
        cl = closure(imports, mods)
        cpu = sum(tm.get(m, 0.0) for m in cl) / 60
        missing = sum(1 for m in cl if m not in tm)
        cm = claims_module(imports, fam)
        inval = closure(rev, [cm])
        fams[fam] = {"modules": len(mods), "closure": len(cl), "cpu_min": round(cpu, 1),
                     "untimed": missing, "claims": cm, "stmt_change": len(inval)}
    core = core_module(imports)
    shared = {}
    for m in [core, "MobilityMatters.Formalization.Framework",
              "MobilityMatters.Formalization.TeamFromInstance",
              "MobilityMatters.Formalization.Claims",
              "MobilityMatters.Assemble.GraphAgents", "MobilityMatters.Assemble.GraphRobots",
              "MobilityMatters.Assemble.Plane"]:
        if m in imports:
            shared[m] = len(closure(rev, [m])) - 1
    return {"files": len(imports), "families": fams, "dependents": shared}


def variant_report(imports=None, tm=None):
    """Per variant (12 Nov 2026): files and CPU-minutes in the closure of the variant's model,
    claims and proofs (`build_family.variant_modules`), and how many files a change of its
    statements (its claims file) or of its model (its model file) invalidates."""
    import build_family
    imports = imports or graph()
    tm = tm if tm is not None else times()
    rev = reverse(imports)
    out = {}
    for fam in families():
        pre = "MobilityMatters.Survey.%s.Models." % fam
        for m in sorted(imports):
            # the checks files `Models/Assumptions/<V>.lean` (13 Nov 2026) are not variants
            if not m.startswith(pre) or m.endswith(".Common") or m.startswith(pre + "Assumptions."):
                continue
            v = m[len(pre):]
            mods = build_family.variant_modules(fam, v)
            cl = closure(imports, mods)
            claims = "MobilityMatters.Formalization.Claims.%s.%s" % (fam, v)
            out["%s/%s" % (fam, v)] = {
                "closure": len(cl), "cpu_min": round(sum(tm.get(x, 0.0) for x in cl) / 60, 1),
                "stmt_change": len(closure(rev, [claims])) if claims in imports else 0,
                "model_change": len(closure(rev, [m]))}
    return out


def variant_table(vr, families_shown, before_family=None):
    lines = ["| family (variants) | statement change: median / max | model change: median / max | "
             "closure files / CPU-min (median) | before: statement change (family) |",
             "|---|---|---|---|---|"]
    for fam in families_shown:
        rows = [r for k, r in vr.items() if k.split("/")[0] == fam]
        if not rows:
            continue
        med = lambda k: statistics.median(r[k] for r in rows)
        mx = lambda k: max(r[k] for r in rows)
        b = before_family["families"][fam]["stmt_change"] if before_family else ""
        lines.append("| %s (%d) | %s / %s | %s / %s | %s / %s | %s |" % (
            fam, len(rows), med("stmt_change"), mx("stmt_change"), med("model_change"),
            mx("model_change"), med("closure"), med("cpu_min"), b))
    allr = list(vr.values())
    lines.append("| **all %d variants** | %s / %s | %s / %s | %s / %s | %s (median per family) |" % (
        len(allr), statistics.median(r["stmt_change"] for r in allr), max(r["stmt_change"] for r in allr),
        statistics.median(r["model_change"] for r in allr), max(r["model_change"] for r in allr),
        statistics.median(r["closure"] for r in allr), statistics.median(r["cpu_min"] for r in allr),
        statistics.median(before_family["families"][f]["stmt_change"] for f in before_family["families"])
        if before_family else ""))
    return "\n".join(lines)


def table(rep, before=None):
    fams = rep["families"]
    order = sorted(fams, key=lambda f: -fams[f]["closure"])
    lines = ["| family | files (closure) | CPU-min | one-statement change invalidates |",
             "|---|---|---|---|"]
    pick = order[:5] + ["…"] + order[-5:] if len(order) > 10 else order

    def cell(f, k):
        now = fams[f][k]
        if before and f in before["families"]:
            return "%s → %s" % (before["families"][f][k], now)
        return str(now)
    for f in pick:
        if f == "…":
            lines.append("| … | | | |")
            continue
        lines.append("| %s | %s | %s | %s |" % (f, cell(f, "closure"), cell(f, "cpu_min"),
                                                cell(f, "stmt_change")))
    med = {k: statistics.median(fams[f][k] for f in fams)
           for k in ("closure", "cpu_min", "stmt_change")}
    if before:
        bmed = {k: statistics.median(before["families"][f][k] for f in before["families"])
                for k in ("closure", "cpu_min", "stmt_change")}
        lines.append("| **median** | %s → %s | %s → %s | %s → %s |" % (
            bmed["closure"], med["closure"], bmed["cpu_min"], med["cpu_min"],
            bmed["stmt_change"], med["stmt_change"]))
    else:
        lines.append("| **median** | %s | %s | %s |" % (med["closure"], med["cpu_min"],
                                                       med["stmt_change"]))
    lines.append("")
    lines.append("Dependents (files that import it, transitively), of %d files:" % rep["files"])
    for m, n in rep["dependents"].items():
        b = before["dependents"].get(m) if before else None
        lines.append("* `%s`: %s%s" % (m, "%s → " % b if b is not None else "", n))
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--json")
    ap.add_argument("--compare")
    ap.add_argument("--variants", nargs="*", metavar="FAMILY",
                    help="the per-variant table for these families (and the median of all)")
    args = ap.parse_args()
    if args.variants is not None:
        vr = variant_report()
        if args.json:
            with open(args.json, "w", encoding="utf-8") as fh:
                json.dump(vr, fh, indent=1)
        before = json.load(open(args.compare, encoding="utf-8")) if args.compare else None
        print(variant_table(vr, args.variants or sorted({k.split("/")[0] for k in vr}), before))
        return
    rep = report()
    if args.json:
        with open(args.json, "w", encoding="utf-8") as fh:
            json.dump(rep, fh, indent=1)
    before = json.load(open(args.compare, encoding="utf-8")) if args.compare else None
    print(table(rep, before))


if __name__ == "__main__":
    main()
