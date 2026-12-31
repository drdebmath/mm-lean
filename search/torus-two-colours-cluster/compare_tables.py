#!/usr/bin/env python3
"""Compare the hand tables of proof/torus-two-colours-cluster.md with the output of
check_tables.py.  For every state, the outcome claimed in the report must be among
the outcomes that check_tables.py computes.

NOT A PROOF: this only checks that the report's tables are consistent with the
independently computed classification of the successor configurations.

Usage: python3 compare_tables.py
"""

import subprocess
import sys

# --- the tables of the report -------------------------------------------------
# straight, corner+west end the same colour (Lemma 5.5)
S2 = {
    ("tW", "towards"): "x", ("tW", "away", "towards"): "F",
    ("tW", "away", "away"): "B+", ("tW", "away", "perp"): "B+",
    ("tW", "away", "idle"): "B+", ("tW", "perp", "towards"): "C-bent",
    ("tW", "perp", "away"): "B+", ("tW", "perp", "perp"): "B+",
    ("tW", "perp", "idle"): "B+", ("tW", "idle"): "x",
    ("tE", "towards", "towards"): "x", ("tE", "towards", "away"): "F",
    ("tE", "towards", "perp"): "C-bent", ("tE", "towards", "idle"): "x",
    ("tE", "away", "towards"): "x", ("tE", "away", "away"): "B",
    ("tE", "away", "perp"): "B*", ("tE", "away", "idle"): "x",
    ("tE", "perp", "towards"): "x", ("tE", "perp", "away"): "B",
    ("tE", "perp", "perp"): "B*", ("tE", "perp", "idle"): "x",
    ("tE", "idle", "towards"): "x", ("tE", "idle", "away"): "B",
    ("tE", "idle", "perp"): "B*", ("tE", "idle", "idle"): "x",
    ("perp", "towards", "towards"): "x", ("perp", "towards", "away"): "B+",
    ("perp", "towards", "perp"): "B+", ("perp", "towards", "idle"): "C-bent",
    ("perp", "away", "towards"): "B*", ("perp", "away", "away"): "A",
    ("perp", "away", "perp"): "A", ("perp", "away", "idle"): "A",
    ("perp", "perp", "towards"): "B", ("perp", "perp", "away"): "A",
    ("perp", "perp", "perp"): "A", ("perp", "perp", "idle"): "A",
    ("perp", "idle", "towards"): "C-bent", ("perp", "idle", "away"): "A",
    ("perp", "idle", "perp"): "A", ("perp", "idle", "idle"): "A",
    ("idle", "towards"): "x", ("idle", "away", "towards"): "x",
    ("idle", "away", "away"): "A", ("idle", "away", "perp"): "A",
    ("idle", "away", "idle"): "B", ("idle", "perp", "towards"): "x",
    ("idle", "perp", "away"): "A", ("idle", "perp", "perp"): "A",
    ("idle", "perp", "idle"): "B", ("idle", "idle", "towards"): "x",
    ("idle", "idle", "away"): "B+", ("idle", "idle", "perp"): "B+",
    ("idle", "idle", "idle"): "C-straight",
}

# bent, corner+same-coloured end the same colour (Lemma 5.6)
B2 = {
    ("toA", "towards"): "x", ("toA", "away", "towards"): "C-straight",
    ("toA", "away", "away"): "B+", ("toA", "away", "perp"): "B+",
    ("toA", "away", "idle"): "B+", ("toA", "perp", "towards"): "C-bent",
    ("toA", "perp", "away"): "B+", ("toA", "perp", "perp"): "x",
    ("toA", "perp", "idle"): "B+", ("toA", "idle"): "x",
    ("toB", "towards", "towards"): "x", ("toB", "towards", "away"): "C-straight",
    ("toB", "towards", "perp"): "C-bent", ("toB", "towards", "idle"): "x",
    ("toB", "away", "towards"): "x", ("toB", "away", "away"): "B*",
    ("toB", "away", "perp"): "B", ("toB", "away", "idle"): "x",
    ("toB", "perp", "towards"): "x", ("toB", "perp", "away"): "B",
    ("toB", "perp", "perp"): "B*", ("toB", "perp", "idle"): "x",
    ("toB", "idle", "towards"): "x", ("toB", "idle", "away"): "B",
    ("toB", "idle", "perp"): "B", ("toB", "idle", "idle"): "x",
    ("fromA", "towards", "towards"): "x", ("fromA", "towards", "away"): "B+",
    ("fromA", "towards", "perp"): "B+", ("fromA", "towards", "idle"): "C-bent",
    ("fromA", "away", "towards"): "B", ("fromA", "away", "away"): "A",
    ("fromA", "away", "perp"): "A", ("fromA", "away", "idle"): "A",
    ("fromA", "perp", "towards"): "B", ("fromA", "perp", "away"): "A",
    ("fromA", "perp", "perp"): "A", ("fromA", "perp", "idle"): "A",
    ("fromA", "idle", "towards"): "C-straight", ("fromA", "idle", "away"): "A",
    ("fromA", "idle", "perp"): "B*", ("fromA", "idle", "idle"): "A",
    ("fromB", "towards", "towards"): "x", ("fromB", "towards", "away"): "B+",
    ("fromB", "towards", "perp"): "B+", ("fromB", "towards", "idle"): "C-straight",
    ("fromB", "away", "towards"): "B*", ("fromB", "away", "away"): "A",
    ("fromB", "away", "perp"): "A", ("fromB", "away", "idle"): "A",
    ("fromB", "perp", "towards"): "B", ("fromB", "perp", "away"): "A",
    ("fromB", "perp", "perp"): "A", ("fromB", "perp", "idle"): "B*",
    ("fromB", "idle", "towards"): "C-bent", ("fromB", "idle", "away"): "A",
    ("fromB", "idle", "perp"): "A", ("fromB", "idle", "idle"): "A",
    ("idle", "towards"): "x", ("idle", "away", "towards"): "x",
    ("idle", "away", "away"): "A", ("idle", "away", "perp"): "A",
    ("idle", "away", "idle"): "B*", ("idle", "perp", "towards"): "x",
    ("idle", "perp", "away"): "A", ("idle", "perp", "perp"): "A",
    ("idle", "perp", "idle"): "C-bent", ("idle", "idle", "towards"): "x",
    ("idle", "idle", "away"): "B+", ("idle", "idle", "perp"): "B+",
    ("idle", "idle", "idle"): "C-bent",
}

# the report's tags correspond to the checker's tags as follows
ALIAS = {"F": "C-straight", "C-bent": "C-bent"}


def load_checker():
    out = subprocess.run([sys.executable, "check_tables.py", "6", "6"],
                         capture_output=True, text=True).stdout
    res = {}
    for line in out.splitlines():
        parts = line.split()
        if len(parts) < 3:
            continue
        tag = parts[0]
        if tag not in ("S2", "B2"):
            continue
        key = tuple(p.split("=")[-1] for p in parts[1:4])
        res[(tag, key)] = set(parts[4:])
    return res


def check(name, table, checker):
    bad = 0
    n = 0
    for key, claim in table.items():
        # expand the "any" shorthand
        if len(key) == 2:
            keys = [(key[0], key[1], s) for s in
                    ["towards", "away", "perp", "idle"]]
        else:
            keys = [key]
        for k in keys:
            n += 1
            got = checker.get((name, k))
            if got is None:
                print("MISSING", name, k)
                bad += 1
                continue
            want = ALIAS.get(claim, claim)
            if want not in got:
                print("MISMATCH %s %s: report says %s, checker says %s"
                      % (name, k, claim, sorted(got)))
                bad += 1
    print("%s: %d states checked, %d mismatches" % (name, n, bad))
    return bad


if __name__ == "__main__":
    checker = load_checker()
    b = check("S2", S2, checker) + check("B2", B2, checker)
    print("TOTAL MISMATCHES:", b)
