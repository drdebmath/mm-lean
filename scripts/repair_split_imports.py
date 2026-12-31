#!/usr/bin/env python3
"""Repair the imports of files broken by `split_claims_readers.py` (13 Nov 2026).

    repair_split_imports.py BUILD.log [--dry-run]

For every `Unknown identifier` (or unknown constant / field) error of the log, the file gets an
import of the module that now declares the name: a file written by `split_claims_readers.py`
(those that it used through the old import), a generated checks file
`Survey/<Family>/Models/Assumptions/<V>.lean` (13 Nov 2026), or a per-variant claims file (claims
it saw through it).  Only imports are added; nothing else changes.
"""
import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import coupling_report as cr  # noqa: E402
import move_checks as mc  # noqa: E402
import move_lemmas as ml  # noqa: E402
import split_claims_readers as sc  # noqa: E402

ERR = re.compile(r"^error: (\S+\.lean):\d+:\d+: (?:Unknown identifier|Unknown constant|"
                 r"unknown identifier|unknown constant|The environment does not contain) `([^`]+)`")


def split_index():
    idx = {}
    files = glob.glob(os.path.join(ROOT, "MobilityMatters", "**", "*.lean"), recursive=True)
    for p in files:
        text = open(p, encoding="utf-8").read()
        # also the generated checks files `Models/Assumptions/<V>.lean` (13 Nov 2026), which
        # hold the theorems that read the claims, moved out of the model files
        if "scripts/split_claims_readers.py" not in text and \
                os.sep + os.path.join("Models", "Assumptions") + os.sep not in p:
            continue
        mod = cr.module_of(p)
        for ns, _c, _s, b in ml.ctx_blocks(text):
            n = mc.decl_name(b)[1]
            if n:
                full = ".".join(ns + [n])
                parts = full.split(".")
                for k in range(len(parts)):
                    idx.setdefault(".".join(parts[k:]), set()).add(mod)
    return idx


def main():
    log = open(sys.argv[1], encoding="utf-8").read().split("\n")
    dry = "--dry-run" in sys.argv
    sidx = split_index()
    cidx = sc.claims_index()
    need = {}
    for line in log:
        m = ERR.match(line)
        if not m:
            continue
        f, name = m.group(1), m.group(2)
        name = re.sub(r"^MobilityMatters\.", "", name)
        cands = set()
        parts = name.split(".")
        for k in range(len(parts), 0, -1):       # `model_x.World` -> `model_x`
            pre = ".".join(parts[:k])
            if pre in sidx:
                cands = sidx[pre]
                break
            mm = re.match(r"^(?:Formalization\.)?Claims\.([a-z_0-9]+)\.(\S+)$", pre)
            if mm and "%s.%s" % mm.groups() in cidx:
                cands = {cidx["%s.%s" % mm.groups()]}
                break
        if len(cands) == 1:
            need.setdefault(f, set()).update(cands)
        elif cands:
            print("ambiguous %s in %s: %s" % (name, f, sorted(cands)))
    for f, mods in sorted(need.items()):
        lines = open(os.path.join(ROOT, f), encoding="utf-8").read().split("\n")
        add = ["import " + x for x in sorted(mods) if "import " + x not in lines]
        if not add:
            continue
        print(f, "+", add)
        if not dry:
            k = max(i for i, l in enumerate(lines) if l.startswith("import "))
            open(os.path.join(ROOT, f), "w", encoding="utf-8").write(
                "\n".join(lines[:k + 1] + add + lines[k + 1:]))


if __name__ == "__main__":
    main()
