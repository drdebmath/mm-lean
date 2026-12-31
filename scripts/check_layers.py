#!/usr/bin/env python3
"""Layer check of the Lean library (17 Dec 2026).

The library is layered (`DESIGN.md`, "Dependency rules").  This script reads the `import` lines of
every module under `MobilityMatters/` and reports the imports that break a rule:

* `upward`: a foundation module (`Basic`, `Common`, `Graphs`, `Plane`, `Matter`, `Search`,
  `Problems`, `Specs`, `Results`) imports an engine, the framework, a theorem or a family;
* `theorem-on-family`: a module of `Theorems/` or `Papers/` imports a family of `Survey/`;
* `cross-family`: a module of `Survey/<A>/` imports a module of `Survey/<B>/`, `A ≠ B`.  What two
  families share belongs in a shared layer (`Common`, the engine, `Theorems`, `Techniques`);
* `mutual`: two families import each other (reported per pair, from the `cross-family` edges).

The violations known today are in `scripts/layer_baseline.json`.  The script exits with status 1
if an import breaks a rule and is not in the baseline, so the count can only go down.  An entry of
the baseline that no longer occurs is reported; `--update` rewrites the baseline to the current
state (use it after removing violations, never to admit a new one).

    python3 scripts/check_layers.py [--update] [--list]

Read-only without `--update`.  It does not compile anything.
"""
import collections
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BASELINE = os.path.join(ROOT, "scripts", "layer_baseline.json")
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", re.M)
FOUNDATION = {"Basic", "Common", "Graphs", "Plane", "Matter", "Search", "Problems", "Specs", "Results"}
ABOVE_FOUNDATION = {"Assemble", "Formalization", "Survey", "Theorems", "Papers", "Variants", "Techniques"}


def modules():
    found = {}
    for dp, _, fs in os.walk(os.path.join(ROOT, "MobilityMatters")):
        for f in fs:
            if f.endswith(".lean"):
                p = os.path.join(dp, f)
                found[os.path.relpath(p, ROOT)[:-5].replace(os.sep, ".")] = p
    return found


def top(m):
    s = m.split(".")
    return s[1] if len(s) > 1 else ""


def family(m):
    s = m.split(".")
    return s[2] if len(s) > 2 and s[1] == "Survey" else None


def violations():
    mods = modules()
    out = collections.defaultdict(list)
    for m, p in sorted(mods.items()):
        with open(p, errors="ignore") as fh:
            text = fh.read()
        for i in IMPORT.findall(text):
            if i not in mods:
                continue
            a, b = top(m), top(i)
            if a in FOUNDATION and b in ABOVE_FOUNDATION:
                out["upward"].append(f"{m} -> {i}")
            if a in ("Theorems", "Papers") and b == "Survey":
                out["theorem-on-family"].append(f"{m} -> {i}")
            fa, fb = family(m), family(i)
            if fa and fb and fa != fb:
                out["cross-family"].append(f"{m} -> {i}")
    return out


def mutual(edges):
    pairs = {(family(e.split(" -> ")[0]), family(e.split(" -> ")[1])) for e in edges}
    return sorted({" <-> ".join(sorted(p)) for p in pairs if (p[1], p[0]) in pairs})


def main():
    now = violations()
    if "--update" in sys.argv:
        with open(BASELINE, "w") as fh:
            json.dump({k: sorted(v) for k, v in sorted(now.items())}, fh, indent=1)
            fh.write("\n")
    base = json.load(open(BASELINE)) if os.path.exists(BASELINE) else {}
    bad = 0
    for rule in ("upward", "theorem-on-family", "cross-family"):
        cur, old = set(now.get(rule, [])), set(base.get(rule, []))
        new, gone = sorted(cur - old), sorted(old - cur)
        print(f"{rule}: {len(cur)} (baseline {len(old)}, new {len(new)}, removed {len(gone)})")
        for e in new:
            print(f"  NEW   {e}")
        for e in gone:
            print(f"  gone  {e}  (run --update)")
        if "--list" in sys.argv:
            for e in sorted(cur & old):
                print(f"  known {e}")
        bad += len(new)
    m = mutual(now.get("cross-family", []))
    print(f"mutual family pairs: {len(m)}" + ("".join(f"\n  {p}" for p in m)))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
