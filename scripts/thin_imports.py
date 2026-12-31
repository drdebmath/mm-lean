#!/usr/bin/env python3
"""Replace an import of the `Claims` umbrella by the narrowest imports that work (12 Nov 2026).

For every project file that imports `MobilityMatters.Formalization.Claims` (the umbrella of the
claims of all families), the script replaces that import by

* the claims files of the families the file names (`Claims.<family>.…` → `Claims/<Family>.lean`),
* the framework umbrella `MobilityMatters.Formalization.TeamFromInstance` (every framework name
  the umbrella used to bring), and `RingScopes` / `CollaborativeBounds` only if needed,

compiles the file (`lake env lean`, its imports must be built), and keeps the change only if it
compiles; otherwise the file is restored byte for byte.  Files that are not ours to edit (the
students' hub files) are never touched.  `--files` restricts it to the given files; `--dry-run`
only prints the planned imports.

Downstream files that relied on the umbrella through a thinned file are found by the next full
build; `--fix LOG` reads such a build log and, for each failing file, adds the claims files of
the families it names (or, as a last resort, the umbrella back), recompiling as above.

`--siblings` tries to drop each import of another family's survey module from a family's files,
keeping the drop if the file still compiles.  A file below may have used the dropped module
through it, so run a full build afterwards and restore the drops it breaks (12 Nov 2026: of 52
such imports one was dead, `Rendezvous/TreeUpper.lean` → `Exploration.TreePolylog.NBCount`; three
others compiled without their import but broke a file below and were restored).

`--assumptions` (13 Nov 2026) repairs the imports after the generator moved the claims-reading
theorems of each model (`model_<v>_assumptions`, …) into `Models/Assumptions/<Variant>.lean`: a
file that names one of those theorems, or a name of a claims file it used to reach only through a
model file, gets an import of the checks file or of the per-variant claims file.  Files are
handled dependencies first, so a file below sees what was added above; only import lines are
added.  `--drop-unused-claims` then drops a direct import of a per-variant claims or checks file
that the file's code does not use (a full build tells which files below relied on it; repair them
with `--assumptions` again).

Usage: thin_imports.py [--dry-run] [--files F ...] | thin_imports.py --fix BUILD.LOG
       thin_imports.py --siblings [--dry-run]
       thin_imports.py --assumptions [--dry-run] | thin_imports.py --drop-unused-claims [--dry-run]
"""
import argparse
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
UMBRELLA = "MobilityMatters.Formalization.Claims"
FRAMEWORK = "MobilityMatters.Formalization.TeamFromInstance"
EXTRAS = ["MobilityMatters.Formalization.RingScopes",
          "MobilityMatters.Formalization.CollaborativeBounds"]
# The students' files (lean-hub, 12 Nov 2026): never edited here.
PROTECTED = {
    "MobilityMatters/Theorems/TreesEveryNPumping.lean",
    "MobilityMatters/Survey/Dispersion/DirectedDFS.lean",
    "MobilityMatters/Survey/Dispersion/DirectedBFS.lean",
    "MobilityMatters/Survey/GatheringObliviousGraphs/HypercubeUnsolvable.lean",
    "MobilityMatters/Survey/GatheringObliviousGraphs/HypercubeT1.lean",
    "MobilityMatters/Survey/MovingTargetSearch/ColemanAway.lean",
    "MobilityMatters/Survey/Rendezvous/GeneralDelay.lean",
    "MobilityMatters/Survey/ExplorationLuminous/DattaLower.lean",
    "MobilityMatters/Survey/Exploration/DiksLower.lean",
    "MobilityMatters/Survey/BlackHoleSearch/TokensProtocol.lean",
}
# Files that are the umbrella's purpose: they speak of all the families.
KEEP = {"MobilityMatters/Formalization/Claims.lean", "MobilityMatters.lean"}


def family_file(ns):
    return "".join(w.capitalize() for w in ns.split("_"))


def claims_dir_families():
    d = os.path.join(ROOT, "MobilityMatters", "Formalization", "Claims")
    return {f[:-5] for f in os.listdir(d) if f.endswith(".lean")}


def code_of(text):
    """The text without comments, docstrings and strings."""
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return re.sub(r'"(?:[^"\\]|\\.)*"', '""', text)


def families_named(text):
    text = code_of(text)
    fams = claims_dir_families()
    out = []
    for ns in sorted(set(re.findall(r"\bClaims\.([a-z][a-z_0-9]*)\b", text))):
        f = family_file(ns)
        if f in fams:
            out.append("MobilityMatters.Formalization.Claims.%s" % f)
    return out


def compile_ok(rel):
    env = dict(os.environ, LEAN_NUM_THREADS="3")
    # the options of `lakefile.toml` (`lake env lean` does not pass them): without
    # `relaxedAutoImplicit=false` an unknown name in a statement would be bound as a variable
    r = subprocess.run(["lake", "env", "lean", "-DrelaxedAutoImplicit=false",
                        "-DmaxSynthPendingDepth=3", rel], cwd=ROOT, env=env, capture_output=True,
                       text=True, timeout=1200)
    return r.returncode == 0 and not any(": error" in l for l in r.stdout.splitlines())


def rewrite(text, new_imports, drop=UMBRELLA):
    lines = text.split("\n")
    out, placed = [], False
    existing = {l.split()[1] for l in lines if l.startswith("import ")}
    for l in lines:
        if l.strip() == "import %s" % drop:
            if not placed:
                out += ["import %s" % m for m in new_imports if m not in existing]
                placed = True
            continue
        out.append(l)
    if not placed:  # add after the last import
        k = max(i for i, l in enumerate(out) if l.startswith("import "))
        out[k + 1:k + 1] = ["import %s" % m for m in new_imports if m not in existing]
    return "\n".join(out)


def try_variants(rel, variants, dry):
    path = os.path.join(ROOT, rel)
    orig = open(path, encoding="utf-8").read()
    for imps, drop in variants:
        if dry:
            print("%s: %s" % (rel, imps))
            return True
        new = rewrite(orig, imps, drop)
        if new == orig:
            continue
        open(path, "w", encoding="utf-8").write(new)
        if compile_ok(rel):
            print("thinned %s: %s" % (rel, ", ".join(m.split(".")[-1] for m in imps)))
            return True
    open(path, "w", encoding="utf-8").write(orig)
    print("kept %s (no narrower import compiles)" % rel)
    return False


def sibling_importers():
    """Survey files of a family directory that import another family's survey modules."""
    out = []
    sd = os.path.join(ROOT, "MobilityMatters", "Survey")
    for fam in sorted(os.listdir(sd)):
        d = os.path.join(sd, fam)
        if not os.path.isdir(d):
            continue
        for dd, _, fs in os.walk(d):
            for f in fs:
                if not f.endswith(".lean"):
                    continue
                rel = os.path.relpath(os.path.join(dd, f), ROOT)
                if rel in PROTECTED:
                    continue
                for l in open(os.path.join(dd, f), encoding="utf-8"):
                    m = re.match(r"import MobilityMatters\.Survey\.(\w+)\.", l)
                    if m and m.group(1) != fam:
                        out.append(rel)
                        break
    return sorted(out)


def variant_index():
    """For each family: its `Models` umbrella and claims umbrella modules, and maps from the
    names declared in its per-variant files (models and claims) to their modules."""
    idx = {}
    sd = os.path.join(ROOT, "MobilityMatters", "Survey")
    cd = os.path.join(ROOT, "MobilityMatters", "Formalization", "Claims")
    decl = re.compile(r"^(?:noncomputable )?(?:def|theorem|abbrev) (\S+)", re.M)
    for fam in sorted(os.listdir(sd)):
        md = os.path.join(sd, fam, "Models")
        if not os.path.isdir(md):
            continue
        models = {}
        for f in sorted(os.listdir(md)):
            if f.endswith(".lean"):
                mod = "MobilityMatters.Survey.%s.Models.%s" % (fam, f[:-5])
                for n in decl.findall(open(os.path.join(md, f), encoding="utf-8").read()):
                    models[n] = mod
        claims = {}
        cfd = os.path.join(cd, fam)
        if os.path.isdir(cfd):
            for f in sorted(os.listdir(cfd)):
                if f.endswith(".lean"):
                    mod = "MobilityMatters.Formalization.Claims.%s.%s" % (fam, f[:-5])
                    for n in decl.findall(open(os.path.join(cfd, f), encoding="utf-8").read()):
                        claims[n] = mod
        idx[fam] = {"models_umb": "MobilityMatters.Survey.%s.Models" % fam,
                    "claims_umb": "MobilityMatters.Formalization.Claims.%s" % fam,
                    "models": models, "claims": claims}
    return idx


def variant_plan(rel, idx):
    """The narrower imports of a file that imports family umbrellas: (dropped, added)."""
    text = open(os.path.join(ROOT, rel), encoding="utf-8").read()
    imps = [l.split()[1] for l in text.split("\n") if l.startswith("import ")]
    toks = set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", code_of(text)))
    short = {t.split(".")[-1] for t in toks}
    drop, add = [], []
    for fam, e in idx.items():
        for umb, table in ((e["models_umb"], e["models"]), (e["claims_umb"], e["claims"])):
            if umb in imps:
                need = sorted({table[n] for n in short if n in table})
                drop.append(umb)
                add += [m for m in need if m not in imps and m not in add]
    return drop, add


CLAIMS_PRE = "MobilityMatters.Formalization.Claims."
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:noncomputable\s+)?(?:def|theorem|abbrev|lemma)\s+(\S+)", re.M)


def claims_ns_of(fam_dir):
    """`ExplorationLuminous` -> `exploration_luminous` (the namespace of the family's claims)."""
    return re.sub(r"(?<!^)([A-Z])", r"_\1", fam_dir).lower()


def checks_tables(imports):
    """The checks files `Models/Assumptions/<V>.lean` and the per-variant claims files: for each,
    (module, the model or claims family directory, the names it declares)."""
    out = []
    for m in imports:
        parts = m.split(".")
        if ".Models.Assumptions." in m or (m.startswith(CLAIMS_PRE) and len(parts) == 5):
            fam = parts[2] if ".Models.Assumptions." in m else parts[3]
            text = open(os.path.join(ROOT, m.replace(".", "/") + ".lean"), encoding="utf-8").read()
            out.append((m, fam, set(DECL.findall(text))))
    return out


def uses(toks, fam, names):
    """Does the code (its dotted tokens) name one of `names`?  A token `Claims.<ns>.<name>` counts
    only for its own family; a bare name counts for every family that declares it."""
    ns = claims_ns_of(fam)
    for t in toks:
        last = t.split(".")[-1]
        if last not in names:
            continue
        mm = re.search(r"\bClaims\.([a-z_0-9]+)\.", t)
        if mm and mm.group(1) != ns:
            continue
        return True
    return False


def header_end(lines):
    """The index after the last `import` line of the file's header (an `import` word at the
    start of a docstring line is not an import)."""
    k = 0
    for i, l in enumerate(lines):
        if l.startswith("import "):
            k = i + 1
        elif l.strip() and not l.startswith("--"):
            break
    return k


def topo(imports, mods):
    order, seen = [], set()

    def visit(m):
        stack = [(m, iter(imports.get(m, [])))]
        seen.add(m)
        while stack:
            x, it = stack[-1]
            nxt = next(it, None)
            if nxt is None:
                stack.pop()
                order.append(x)
            elif nxt not in seen:
                seen.add(nxt)
                stack.append((nxt, iter(imports.get(nxt, []))))
    for m in sorted(mods):
        if m not in seen:
            visit(m)
    return order


def repair_assumptions(dry):
    """See `--assumptions` in the module docstring."""
    sys.path.insert(0, HERE)
    import coupling_report as cr
    imports = cr.graph()
    tables = checks_tables(imports)
    # the old graph: a model file reached its checks file (it held those theorems) and its claims
    old = {m: list(ds) for m, ds in imports.items()}
    for m, _fam, _n in tables:
        if ".Models.Assumptions." in m:
            old[m.replace(".Models.Assumptions.", ".Models.")].append(m)
    generated = lambda m: m.endswith(".Models") or ".Models." in m or m.startswith(CLAIMS_PRE) \
        or m == "MobilityMatters.Formalization.Claims"
    cur = {m: list(ds) for m, ds in imports.items()}
    added = {}
    for m in topo(imports, list(imports)):
        if generated(m):
            continue
        rel = os.path.relpath(cr.path_of(m), ROOT)
        toks = set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", code_of(open(cr.path_of(m), encoding="utf-8").read())))
        old_cl = cr.closure(old, [m])
        need = []
        # the checks files first: each brings its claims file
        for tm, fam, names in sorted(tables, key=lambda x: ".Models.Assumptions." not in x[0]):
            if tm not in old_cl or not uses(toks, fam, names):
                continue
            if tm in cr.closure(cur, [m]):
                continue
            if rel in PROTECTED:
                print("NOT TOUCHED (student file) %s needs %s" % (rel, tm))
                continue
            need.append(tm)
            cur[m] = cur[m] + [tm]
        if need:
            added[rel] = need
    for rel, need in sorted(added.items()):
        print("%s + %s" % (rel, ", ".join(x.split(".", 2)[2] for x in need)))
        if dry:
            continue
        path = os.path.join(ROOT, rel)
        lines = open(path, encoding="utf-8").read().split("\n")
        k = header_end(lines)
        open(path, "w", encoding="utf-8").write(
            "\n".join(lines[:k] + ["import " + x for x in need] + lines[k:]))
    print("%d files, %d imports added" % (len(added), sum(len(v) for v in added.values())))


def drop_unused_claims(dry, files=None):
    """See `--drop-unused-claims` in the module docstring."""
    sys.path.insert(0, HERE)
    import coupling_report as cr
    imports = cr.graph()
    tables = {m: (fam, names) for m, fam, names in checks_tables(imports)}
    n = 0
    for m in sorted(imports):
        if m.endswith(".Models") or ".Models." in m or m.startswith(CLAIMS_PRE) or \
                m in ("MobilityMatters", "MobilityMatters.Formalization.Claims"):
            continue
        rel = os.path.relpath(cr.path_of(m), ROOT)
        if rel in PROTECTED or rel in KEEP or (files and rel not in files):
            continue
        text = open(cr.path_of(m), encoding="utf-8").read()
        toks = set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", code_of(text)))
        drop = []
        for d in imports[m]:
            if d not in tables:
                continue
            fam, names = tables[d]
            used = uses(toks, fam, names)
            if not used and ".Models.Assumptions." in d:
                # a checks file also brings its claims file
                c = CLAIMS_PRE + fam + "." + d.rsplit(".", 1)[1]
                used = c in tables and uses(toks, *tables[c])
            if not used:
                drop.append(d)
        if not drop:
            continue
        n += len(drop)
        print("%s - %s" % (rel, ", ".join(x.split(".", 2)[2] for x in drop)))
        if not dry:
            lines = text.split("\n")
            open(cr.path_of(m), "w", encoding="utf-8").write(
                "\n".join(l for l in lines if not (l.startswith("import ") and l.split()[1] in drop)))
    print("%d imports dropped" % n)


def umbrella_importers():
    out = []
    for d, _, fs in os.walk(os.path.join(ROOT, "MobilityMatters")):
        for f in fs:
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(d, f), ROOT)
                if rel in PROTECTED or rel in KEEP:
                    continue
                with open(os.path.join(d, f), encoding="utf-8") as fh:
                    if any(l.strip() == "import %s" % UMBRELLA for l in fh):
                        out.append(rel)
    return sorted(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--files", nargs="*")
    ap.add_argument("--fix")
    ap.add_argument("--drop-family-proofs", metavar="FAMILY",
                    help="drop imports of the family's proof files a file compiles without")
    ap.add_argument("--fix-variants", metavar="BUILD.LOG",
                    help="add the variants' files (or the family umbrellas) a failing file uses")
    ap.add_argument("--variants", action="store_true",
                    help="replace family `Models`/claims umbrellas by the variants' files used")
    ap.add_argument("--siblings", action="store_true",
                    help="drop imports of another family's survey modules a file does not need")
    ap.add_argument("--assumptions", action="store_true",
                    help="add the checks / claims files a file used through a model file")
    ap.add_argument("--drop-unused-claims", action="store_true",
                    help="drop direct imports of per-variant claims / checks files not used")
    args = ap.parse_args()
    if args.assumptions:
        repair_assumptions(args.dry_run)
        return
    if args.drop_unused_claims:
        drop_unused_claims(args.dry_run, args.files)
        return
    if args.drop_family_proofs:
        # 13 Nov 2026: drop an import of another proof file of the same family when the file
        # compiles without it (the closure shrinks by that file and what only it brought)
        sys.path.insert(0, HERE)
        import coupling_report as cr
        import check_closure as cc
        imports = cr.graph()
        fam = args.drop_family_proofs
        pf = [m for m in cc.proof_files(imports) if cc.family_of(m) == fam]
        for m in pf:
            rel = os.path.relpath(cr.path_of(m), ROOT)
            if rel in PROTECTED or (args.files and rel not in args.files):
                continue
            for q in [x for x in imports[m] if x in pf]:
                path = os.path.join(ROOT, rel)
                orig = open(path, encoding="utf-8").read()
                new = "\n".join(l for l in orig.split("\n") if l.strip() != "import " + q)
                if new == orig:
                    continue
                open(path, "w", encoding="utf-8").write(new)
                if compile_ok(rel):
                    print("dropped from %s: %s" % (rel, q))
                else:
                    open(path, "w", encoding="utf-8").write(orig)
        return
    if args.fix_variants:
        # a file below a thinned one: add the variant files that define the names the build
        # reports unknown, choosing among the families the file itself names
        idx = variant_index()
        log = open(args.fix_variants, encoding="utf-8").read()
        failing = sorted(set(re.findall(r"^error: (MobilityMatters/[^:]+\.lean):", log, re.M)))
        for rel in failing:
            if rel in PROTECTED:
                print("NOT TOUCHED (student file): %s" % rel)
                continue
            path = os.path.join(ROOT, rel)
            orig = open(path, encoding="utf-8").read()
            fams = [f for f in idx if re.search(r"\b%s\b" % re.escape(f), orig)
                    or re.search(r"\bClaims\.%s\b" % re.escape(
                        re.sub(r"(?<!^)([A-Z])", r"_\1", f).lower()), orig)]
            added = []
            for _round in range(4):
                env = dict(os.environ, LEAN_NUM_THREADS="3")
                r = subprocess.run(["lake", "env", "lean", "-DrelaxedAutoImplicit=false",
                                    "-DmaxSynthPendingDepth=3", rel], cwd=ROOT, env=env,
                                   capture_output=True, text=True, timeout=1200)
                if r.returncode == 0 and ": error" not in r.stdout:
                    break
                unknown = set(c for n in re.findall(
                    r"Unknown (?:identifier|constant) `([^`]+)`", r.stdout) for c in n.split("."))
                new_mods = []
                for n in sorted(unknown):
                    for f in fams:
                        for table in (idx[f]["models"], idx[f]["claims"]):
                            if n in table and table[n] not in added + new_mods:
                                new_mods.append(table[n])
                if not new_mods:
                    break
                added += new_mods
                text = open(path, encoding="utf-8").read().split("\n")
                k = max(i for i, l in enumerate(text) if l.startswith("import "))
                open(path, "w", encoding="utf-8").write(
                    "\n".join(text[:k + 1] + ["import " + m for m in new_mods] + text[k + 1:]))
            if compile_ok(rel):
                print("fixed %s: + %s" % (rel, ", ".join(m.split(".", 2)[2] for m in added)))
            else:
                open(path, "w", encoding="utf-8").write(orig)
                print("NOT FIXED %s (restored)" % rel)
        return
    if args.variants:
        idx = variant_index()
        own = {os.path.join("MobilityMatters", "Survey", f, "Models.lean") for f in idx} | \
            {os.path.join("MobilityMatters", "Formalization", "Claims", f + ".lean") for f in idx}
        for d, _, fs in sorted(os.walk(os.path.join(ROOT, "MobilityMatters"))):
            for f in sorted(fs):
                rel = os.path.relpath(os.path.join(d, f), ROOT)
                if not f.endswith(".lean") or rel in PROTECTED or rel in own or "/Models/" in rel \
                        or "/Formalization/Claims/" in rel or rel in KEEP:
                    continue
                if args.files and rel not in args.files:
                    continue
                drop, add = variant_plan(rel, idx)
                if not drop:
                    continue
                if args.dry_run:
                    print("%s: drop %s add %s" % (rel, [m.split(".", 2)[2] for m in drop],
                                                  [m.split(".", 2)[2] for m in add]))
                    continue
                path = os.path.join(ROOT, rel)
                orig = open(path, encoding="utf-8").read()
                lines = orig.split("\n")
                k = max(i for i, l in enumerate(lines) if l.startswith("import "))
                kept = [l for l in lines[:k + 1] if not (l.startswith("import ") and l.split()[1] in drop)]
                new = "\n".join(kept + ["import " + m for m in add] + lines[k + 1:])
                open(path, "w", encoding="utf-8").write(new)
                if compile_ok(rel):
                    print("thinned %s: %d umbrella(s) -> %d variant file(s)" % (rel, len(drop), len(add)))
                else:
                    open(path, "w", encoding="utf-8").write(orig)
                    print("kept %s" % rel)
        return
    if args.siblings:
        for rel in sibling_importers():
            path = os.path.join(ROOT, rel)
            fam = rel.split("/")[2]
            for line in [l for l in open(path, encoding="utf-8").read().split("\n")
                         if re.match(r"import MobilityMatters\.Survey\.(\w+)\.", l)
                         and l.split(".")[2] != fam]:
                orig = open(path, encoding="utf-8").read()
                if args.dry_run:
                    print("%s: try without %s" % (rel, line)); continue
                open(path, "w", encoding="utf-8").write(
                    "\n".join(l for l in orig.split("\n") if l != line))
                if compile_ok(rel):
                    print("dropped from %s: %s" % (rel, line))
                else:
                    open(path, "w", encoding="utf-8").write(orig)
                    print("needed by %s: %s" % (rel, line))
        return
    if args.fix:
        log = open(args.fix, encoding="utf-8").read()
        failing = sorted(set(re.findall(r"^error: (MobilityMatters/[^:]+\.lean):", log, re.M)))
        for rel in failing:
            if rel in PROTECTED:
                print("NOT TOUCHED (student file): %s" % rel)
                continue
            text = open(os.path.join(ROOT, rel), encoding="utf-8").read()
            fams = families_named(text)
            variants = [(fams + [FRAMEWORK], "__none__"),
                        (fams + [FRAMEWORK] + EXTRAS, "__none__"),
                        ([UMBRELLA], "__none__")]
            try_variants(rel, variants, args.dry_run)
        return
    files = args.files or umbrella_importers()
    for rel in files:
        if rel in PROTECTED:
            continue
        text = open(os.path.join(ROOT, rel), encoding="utf-8").read()
        fams = families_named(text)
        try_variants(rel, [(fams + [FRAMEWORK], UMBRELLA),
                           (fams + [FRAMEWORK] + EXTRAS, UMBRELLA)], args.dry_run)


if __name__ == "__main__":
    main()
