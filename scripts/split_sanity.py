#!/usr/bin/env python3
"""Move an engine's sanity theorems into `<Engine>/Sanity.lean`, verbatim (12 Nov 2026).

From the anchor line on, a top-level declaration of `MobilityMatters/Assemble/<Engine>.lean`
moves to `MobilityMatters/Assemble/<Engine>/Sanity.lean` (same namespace, so its full name is
unchanged) when no other project file names it and no declaration that stays in the engine uses
it; instances, attributes, sections and namespaces always stay.  The engine keeps everything
else, in its order, so no definition of a model changes.  The sanity file imports the engine and
re-opens its namespace, `open`s, `noncomputable section` and `variable`s.

Usage: split_sanity.py ENGINE "ANCHOR LINE PREFIX" [--dry-run]
"""
import os
import re
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import move_checks as mc  # noqa: E402
import thin_imports as ti  # noqa: E402

MOVABLE = ("theorem", "lemma", "def", "abbrev", "example")


def external_tokens(skip):
    toks = set()
    for d, _, fs in os.walk(os.path.join(ROOT, "MobilityMatters")):
        for f in fs:
            p = os.path.join(d, f)
            if f.endswith(".lean") and os.path.abspath(p) != os.path.abspath(skip):
                for t in re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*",
                                    ti.code_of(open(p, encoding="utf-8").read())):
                    toks.add(t)
                    toks.update(t.split("."))
    return toks


def main():
    eng, anchor = sys.argv[1], sys.argv[2]
    dry = "--dry-run" in sys.argv
    path = os.path.join(ROOT, "MobilityMatters", "Assemble", eng + ".lean")
    text = open(path, encoding="utf-8").read()
    bl = mc.blocks(text)
    first = next(i for i, b in enumerate(bl) if b[0].startswith(anchor))
    ext = external_tokens(path)
    info = []
    for i, b in enumerate(bl):
        kind, name = mc.decl_name(b)
        code = ti.code_of("\n".join(b))
        info.append((kind, name, set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", code))))
    def used_name(name, toks):
        last = name.split(".")[-1]
        return name in toks or last in toks
    keep = set(range(first))
    cand = set()
    for i in range(first, len(bl)):
        kind, name, _ = info[i]
        h = bl[i][0]
        if kind in MOVABLE and name and not used_name(name, ext):
            cand.add(i)
        elif h.startswith(("/-!", "#print")) or not h.strip():
            cand.add(i)          # placed below
        else:
            keep.add(i)
    # what a kept declaration uses stays too
    changed = True
    while changed:
        changed = False
        for k in list(keep):
            toks = info[k][2]
            for i in list(cand):
                kind, name, _ = info[i]
                if name and kind in MOVABLE and used_name(name, toks):
                    cand.discard(i); keep.add(i); changed = True
    # a section header goes with the next declaration; `#print axioms X` goes with X
    moved = set()
    for i in sorted(cand):
        kind, name, _ = info[i]
        if kind in MOVABLE:
            moved.add(i)
    names_moved = {info[i][1] for i in moved}
    for i in sorted(cand):
        h = bl[i][0]
        if h.startswith("#print"):
            if any(n and n in h for n in names_moved):
                moved.add(i)
        elif h.startswith("/-!") or not h.strip():
            j = i + 1
            while j < len(bl) and (bl[j][0].startswith("/-!") or not bl[j][0].strip()):
                j += 1
            if j < len(bl) and j in moved:
                moved.add(i)
    stay = [b for i, b in enumerate(bl) if i not in moved]
    go = [b for i, b in enumerate(bl) if i in moved]
    ns = "namespace MobilityMatters.Assemble.%s" % eng
    lines = text.split("\n")
    iNS = lines.index(ns)
    ctx = [l for l in lines[iNS + 1:] if l.startswith(("open ", "variable ", "noncomputable section"))
           and not l.startswith("open Classical in")]
    ctx = [l for l in ctx if re.match(r"^(open [A-Z][\w.]*( [A-Z][\w.]*)*|variable .*|noncomputable section)\s*$", l)]
    # only the context before the anchor
    before = "\n".join("\n".join(b) for b in bl[:first])
    ctx = [l for l in ctx if l in before.split("\n")]
    seen, ctx2 = set(), []
    for l in ctx:
        if l not in seen:
            seen.add(l); ctx2.append(l)
    san = ["import MobilityMatters.Assemble.%s" % eng, "", "/-!",
           "# `%s`: the sanity theorems" % eng, "",
           "Split from `Assemble/%s.lean` on 12 Nov 2026 (`scripts/split_sanity.py`), verbatim and in" % eng,
           "the same namespace (the full names are unchanged): the declarations after the engine that",
           "no other file names and that the engine does not use, so that an edit of them does not",
           "rebuild the files that use the engine.", "-/", "", ns, ""] + ctx2 + [""]
    for b in go:
        san += b
    if "noncomputable section" in ctx2:
        san += ["", "end"]
    san += ["", "end MobilityMatters.Assemble.%s" % eng, ""]
    new = "\n".join("\n".join(b) for b in stay)
    a = Counter(l for l in text.split("\n") if l.strip())
    c = Counter(l for l in new.split("\n") + san if l.strip())
    missing = sum(a[l] - c[l] for l in a if c[l] < a[l])
    print("%s: %d declarations move, %d stay after the anchor; missing lines %d"
          % (eng, sum(1 for i in moved if info[i][0] in MOVABLE),
             sum(1 for i in range(first, len(bl)) if i not in moved and info[i][0]), missing))
    if dry or missing:
        return
    os.makedirs(os.path.join(ROOT, "MobilityMatters", "Assemble", eng), exist_ok=True)
    open(os.path.join(ROOT, "MobilityMatters", "Assemble", eng, "Sanity.lean"), "w",
         encoding="utf-8").write("\n".join(san))
    open(path, "w", encoding="utf-8").write(new)


if __name__ == "__main__":
    main()
