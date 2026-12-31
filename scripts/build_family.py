#!/usr/bin/env python3
"""Build exactly one family of the library (12 Nov 2026).

A family is a survey problem: its directory `MobilityMatters/Survey/<Dir>/` (with its
`Models.lean`), the file `MobilityMatters/Survey/<Dir>.lean` if there is one, and its claims
`MobilityMatters/Formalization/Claims/<Dir>.lean`.  The script runs `lake build` on those modules
only, so Lake builds them and what they import, and nothing that depends on other families.

    scripts/build_family.py dispersion            # the family id, or the directory name
    scripts/build_family.py Dispersion --list     # print the modules, build nothing
    scripts/build_family.py --check-root          # every project module is imported by a root
    scripts/build_family.py exploration-luminous --variant ring_fsync_perpetual_crash
                                                  # one variant: its model, claims and proofs

Builds use `LEAN_NUM_THREADS=3` unless it is set; pass `--timeout S` to stop after S seconds (the
library's rule: a build in the foreground, under 10 minutes per call; run it again to resume).
"""
import argparse
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import coupling_report  # noqa: E402


def dir_of(name):
    """The directory name of a family given by id (`k-grouping`) or by directory (`KGrouping`)
    (the real name: the file system may ignore case)."""
    real = {d.lower(): d for d in os.listdir(os.path.join(ROOT, "MobilityMatters", "Survey"))
            if os.path.isdir(os.path.join(ROOT, "MobilityMatters", "Survey", d))}
    camel = "".join(w.capitalize() for w in name.replace("_", "-").split("-"))
    for cand in (name, camel):
        if cand.lower() in real:
            return real[cand.lower()]
    raise SystemExit("no family directory for %r (try a name from MobilityMatters/Survey/)" % name)


def modules(d):
    out = []
    base = os.path.join(ROOT, "MobilityMatters", "Survey", d)
    for dd, _, fs in os.walk(base):
        for f in sorted(fs):
            if f.endswith(".lean"):
                out.append(coupling_report.module_of(os.path.join(dd, f)))
    top = base + ".lean"
    if os.path.isfile(top):
        out.append(coupling_report.module_of(top))
    claims = os.path.join(ROOT, "MobilityMatters", "Formalization", "Claims", d + ".lean")
    if os.path.isfile(claims):
        out.append(coupling_report.module_of(claims))
    return sorted(out)


def variant_file(vn):
    """`ring_fsync_perpetual` / `ring-fsync-perpetual` -> `RingFsyncPerpetual` (the per-variant
    files of the models and the claims)."""
    return "".join(w[:1].upper() + w[1:] for w in vn.replace("-", "_").split("_"))


def variant_modules(d, vn):
    """One variant: its model file, its checks file `Models/Assumptions/<V>.lean` (the
    theorems that read the claims, 13 Nov 2026), its claims file, and the family's files that
    import any of them (the variant's proofs)."""
    v = variant_file(vn)
    model = "MobilityMatters.Survey.%s.Models.%s" % (d, v)
    checks = "MobilityMatters.Survey.%s.Models.Assumptions.%s" % (d, v)
    claims = "MobilityMatters.Formalization.Claims.%s.%s" % (d, v)
    imports = coupling_report.graph()
    if model not in imports:
        have = sorted(m.rsplit(".", 1)[1] for m in imports
                      if m.startswith("MobilityMatters.Survey.%s.Models." % d)
                      and ".Models.Assumptions." not in m)
        raise SystemExit("no variant %r in %s (variants: %s)" % (vn, d, ", ".join(have)))
    mods = [model] + [x for x in (checks, claims) if x in imports]
    # the family's files that reach the variant's files, not through the umbrellas (which
    # import every variant)
    umbrellas = {"MobilityMatters.Survey.%s.Models" % d, "MobilityMatters.Formalization.Claims.%s" % d,
                 "MobilityMatters.Formalization.Claims"}
    graph = {m: [x for x in ds if x not in umbrellas] for m, ds in imports.items() if m not in umbrellas}
    rev = coupling_report.reverse(graph)
    reach = coupling_report.closure(rev, mods)
    users = sorted(m for m in reach if m.startswith("MobilityMatters.Survey.%s." % d)
                   and ".Models." not in m and m not in mods)
    return mods + users


def check_root():
    imports = coupling_report.graph()
    roots = ["MobilityMatters", "MobilityMatters.Representatives"]  # lakefile.toml
    reach = coupling_report.closure(imports, roots)
    missing = sorted(m for m in imports if m not in reach and m not in roots)
    allow = set()
    p = os.path.join(ROOT, "scripts", "unreachable_allowlist.txt")
    if os.path.exists(p):
        allow = {l.split()[0] for l in open(p, encoding="utf-8") if l.strip() and not l.startswith("#")}
    bad = [m for m in missing if m not in allow and m.replace(".", "/") + ".lean" not in allow]
    print("%d modules, %d not imported by the root (%d allow-listed)"
          % (len(imports), len(missing), len(missing) - len(bad)))
    for m in bad:
        print("  not imported by the root: %s" % m)
    return 0 if not bad else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("family", nargs="?")
    ap.add_argument("--variant", help="one variant (`ring_fsync_perpetual`, or its file name)")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--check-root", action="store_true")
    ap.add_argument("--timeout", type=int)
    args = ap.parse_args()
    if args.check_root:
        sys.exit(check_root())
    if not args.family:
        ap.error("give a family")
    mods = (variant_modules(dir_of(args.family), args.variant) if args.variant
            else modules(dir_of(args.family)))
    if args.list:
        print("\n".join(mods))
        return
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "3")
    cmd = ["lake", "build"] + mods
    if args.timeout:
        cmd = ["timeout", str(args.timeout)] + cmd
    print("building %d modules of %s" % (len(mods), args.family), flush=True)
    sys.exit(subprocess.run(cmd, cwd=ROOT, env=env).returncode)


if __name__ == "__main__":
    main()
