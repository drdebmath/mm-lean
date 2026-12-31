#!/usr/bin/env python3
"""Reachability check of the Lean library (12 Nov 2026).

Every module under `MobilityMatters/` should be imported, directly or not, by a root of the
library (`lakefile.toml`: `MobilityMatters`, `MobilityMatters.Representatives`); `lake build`
checks only those, so an unreachable file can stop compiling unnoticed (five such files were
removed on 12 Nov 2026).  The modules known to be unreachable are listed in
`scripts/unreachable_allowlist.txt`; this script exits with status 1 if any other module is
unreachable, or if an allowlisted module no longer exists or has become reachable (so the list
stays exact).  Usage: `python3 scripts/check_reachable.py`.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOTS = ["MobilityMatters", "MobilityMatters.Representatives"]
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)")


def modules():
    found = {"MobilityMatters": os.path.join(ROOT, "MobilityMatters.lean")}
    for dp, _, fs in os.walk(os.path.join(ROOT, "MobilityMatters")):
        for f in fs:
            if f.endswith(".lean"):
                p = os.path.join(dp, f)
                rel = os.path.relpath(p, ROOT)[:-5]
                found[rel.replace(os.sep, ".")] = p
    return found


def reachable(found):
    seen, stack = set(), list(ROOTS)
    while stack:
        m = stack.pop()
        if m in seen or m not in found:
            continue
        seen.add(m)
        with open(found[m], encoding="utf-8") as fh:
            for line in fh:
                mm = IMPORT.match(line)
                if mm and mm.group(1).startswith("MobilityMatters"):
                    stack.append(mm.group(1))
    return seen


def allowlist_entries():
    """(module, reason) for every entry; an entry without a reason is reported."""
    path = os.path.join(ROOT, "scripts", "unreachable_allowlist.txt")
    out = []
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            if not line.strip() or line.startswith("#"):
                continue
            mod, _, reason = line.partition("#")
            out.append((mod.strip(), reason.strip()))
    return out


def allowlist():
    return {m for m, _ in allowlist_entries()}


def problems():
    found = modules()
    seen = reachable(found)
    unreachable = set(found) - seen
    allowed = allowlist()
    out = []
    out += [f"unreachable and not allowlisted: {m}" for m in sorted(unreachable - allowed)]
    out += [f"allowlisted but missing: {m}" for m in sorted(allowed - set(found))]
    out += [f"allowlisted but now reachable: {m}" for m in sorted(allowed & seen)]
    out += [f"allowlisted without a reason: {m}" for m, r in allowlist_entries() if not r]
    return out


if __name__ == "__main__":
    ps = problems()
    for p in ps:
        print(p)
    print(f"{len(ps)} problem(s)")
    sys.exit(1 if ps else 0)
