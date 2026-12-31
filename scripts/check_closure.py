#!/usr/bin/env python3
"""Keep the import closure of every survey proof file small (13 Nov 2026).

For every hand-written file under `MobilityMatters/Survey/<Family>/` (the generated `Models.lean`
and `Models/*.lean` are left out), the import closure inside `MobilityMatters` (the file itself
included): its number of files, its CPU-minutes from `ownscratch/bench/times.tsv` (files missing
from the table count 0), and how many of its files are other proof files of the same family.

**Counting rule (13 Nov 2026, the split of the graph-robot engine by assumption):** an engine's
assumption library -- `Assemble/<Engine>/Core.lean` and every file under
`Assemble/<Engine>/Assumptions/` -- counts as **one** file, as the monolithic engine file it
replaces did; the split makes one file per value of every axis (a few dozen lines each), and a
budget in raw files would penalise exactly the fine-grained imports it is for.  The raw count is
still shown by `--list` and `--file`.

A file whose closure exceeds the budget fails the check, unless `scripts/closure_allowlist.txt`
lists it with a count at least its present one (`path  count  # reason`): so a new file over the
budget, or a listed file that grows, fails.

Usage:
    scripts/check_closure.py                       # check every file, exit 1 on a failure
    scripts/check_closure.py --list [--family F]   # the table, largest first
    scripts/check_closure.py --file PATH           # one file, with its same-family proof files
    scripts/check_closure.py --budget N            # another budget (default BUDGET)
    scripts/check_closure.py --seed                # rewrite the allowlist with today's offenders
"""
import argparse
import os
import re
import statistics
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import coupling_report as cr  # noqa: E402

# The budget: about the median closure of the survey proof files on 13 Nov 2026 (59 files at
# `76ccb520`, counting the per-variant model and claims files one by one); a new proof file of a
# variant needs its model, its claims, the engine and a few lemma files, which fit.
BUDGET = 60
ALLOW = os.path.join(HERE, "closure_allowlist.txt")
SURVEY = "MobilityMatters.Survey."


def family_of(mod):
    parts = mod.split(".")
    return parts[2] if len(parts) > 3 else None


def is_generated(mod):
    return mod.endswith(".Models") or ".Models." in mod


def proof_files(imports):
    return sorted(m for m in imports if m.startswith(SURVEY) and family_of(m)
                  and not is_generated(m))


LEAF = re.compile(r"^MobilityMatters\.Assemble\.([A-Za-z]+)\.(?:Core$|Assumptions\.)")


def counted(cl):
    """The number of files of a closure, an engine's assumption library counting as one."""
    engines = {LEAF.match(x).group(1) for x in cl if LEAF.match(x)}
    return sum(1 for x in cl if not LEAF.match(x)) + len(engines)


def measure(imports=None, tm=None):
    imports = imports or cr.graph()
    tm = tm if tm is not None else cr.times()
    rows = {}
    for m in proof_files(imports):
        cl = cr.closure(imports, [m])
        fam = family_of(m)
        same = [x for x in cl if x != m and x.startswith(SURVEY + fam + ".") and not is_generated(x)]
        rows[m] = {"files": counted(cl), "raw_files": len(cl),
                   "cpu_min": round(sum(tm.get(x, 0.0) for x in cl) / 60, 1),
                   "same_family_proofs": len(same), "family": fam}
    return rows


def path_of(mod):
    return os.path.relpath(cr.path_of(mod), ROOT)


def read_allow():
    out = {}
    if os.path.exists(ALLOW):
        for line in open(ALLOW, encoding="utf-8"):
            line = line.split("#", 1)[0].strip()
            if line:
                p, n = line.split()[:2]
                out[p] = int(n)
    return out


def stats(vals):
    vals = sorted(vals)
    if not vals:
        return "-"
    p90 = vals[min(len(vals) - 1, int(round(0.9 * (len(vals) - 1))))]
    return "median %s, p90 %s, max %s" % (statistics.median(vals), p90, vals[-1])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--budget", type=int, default=BUDGET)
    ap.add_argument("--family")
    ap.add_argument("--file")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--seed", action="store_true")
    ap.add_argument("--summary", action="store_true", help="median / p90 / max per family")
    args = ap.parse_args()
    imports = cr.graph()
    rows = measure(imports)
    if args.file:
        mod = cr.module_of(os.path.join(ROOT, args.file))
        r = rows.get(mod)
        if r is None:
            raise SystemExit("not a survey proof file: %s" % args.file)
        cl = cr.closure(imports, [mod])
        same = sorted(x for x in cl if x != mod and x.startswith(SURVEY + r["family"] + ".")
                      and not is_generated(x))
        print("%s: %d files (%d raw), %.1f CPU-min, %d same-family proof files (budget %d)"
              % (args.file, r["files"], r["raw_files"], r["cpu_min"], len(same), args.budget))
        for x in same:
            print("  " + path_of(x))
        return
    sel = {m: r for m, r in rows.items() if not args.family or r["family"] == args.family}
    if args.summary:
        fams = sorted({r["family"] for r in sel.values()})
        print("| family | files | closure files | same-family proof files in closure |")
        print("|---|---|---|---|")
        for f in fams:
            rs = [r for r in sel.values() if r["family"] == f]
            print("| %s | %d | %s | %s |" % (f, len(rs), stats([r["files"] for r in rs]),
                                             stats([r["same_family_proofs"] for r in rs])))
        print("| **all** | %d | %s | %s |" % (len(sel), stats([r["files"] for r in sel.values()]),
                                              stats([r["same_family_proofs"] for r in sel.values()])))
        return
    if args.list:
        print("| file | closure files | raw files | CPU-min | same-family proof files |")
        print("|---|---|---|---|---|")
        for m, r in sorted(sel.items(), key=lambda x: -x[1]["files"]):
            print("| %s | %d | %d | %.1f | %d |" % (path_of(m), r["files"], r["raw_files"],
                                                   r["cpu_min"], r["same_family_proofs"]))
        return
    if args.seed:
        over = sorted((path_of(m), r) for m, r in rows.items() if r["files"] > args.budget)
        with open(ALLOW, "w", encoding="utf-8") as fh:
            fh.write("# Survey proof files whose import closure exceeds the budget of "
                     "`scripts/check_closure.py`\n# (%d files), with their closure on the day they "
                     "were listed: a listed file may shrink,\n# not grow.  Format: `path  count  "
                     "# same-family proof files in the closure`.\n" % args.budget)
            for p, r in over:
                fh.write("%s  %d  # %d same-family proof files\n" % (p, r["files"],
                                                                     r["same_family_proofs"]))
        print("allowlist: %d files over the budget %d" % (len(over), args.budget))
        return
    allow = read_allow()
    bad = []
    for m, r in sorted(sel.items()):
        p = path_of(m)
        if r["files"] > args.budget and r["files"] > allow.get(p, -1):
            bad.append((p, r["files"], allow.get(p)))
    stale = [p for p in allow if not os.path.exists(os.path.join(ROOT, p))]
    print("%d survey proof files, budget %d, %d allow-listed; closure %s"
          % (len(sel), args.budget, len(allow), stats([r["files"] for r in sel.values()])))
    for p, n, a in bad:
        print("  OVER BUDGET: %s has %d files%s" % (p, n, "" if a is None else " (listed at %d)" % a))
    for p in stale:
        print("  stale allowlist entry (no such file): %s" % p)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
