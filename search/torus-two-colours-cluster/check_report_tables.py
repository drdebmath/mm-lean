#!/usr/bin/env python3
"""Parse the two hand tables of proof/torus-two-colours-cluster.md (Lemmas 5.5 and
5.6) and compare every line with the independently computed classification of the
successor configuration produced by check_tables.py.

NOT A PROOF: this only checks that the tables *as written in the report* agree with
the arithmetic re-computed by the checker.

Usage: python3 check_report_tables.py
"""

import re
import subprocess
import sys

MD = "../../proof/torus-two-colours-cluster.md"

# tag -> checker tag (the report writes "the cluster marches rigidly West: `F`" and
# "F" for a frozen cluster; the checker reports the *type* of the configuration)
ALIAS = {"F": "C-straight", "C-bent": "C-bent", "C-straight": "C-straight"}


def checker_out():
    out = subprocess.run([sys.executable, "check_tables.py", "6", "6"],
                         capture_output=True, text=True).stdout
    res = {}
    for line in out.splitlines():
        parts = line.split()
        if len(parts) < 5 or parts[0] not in ("S2", "B2"):
            continue
        key = tuple(p.split("=")[-1] for p in parts[1:4])
        res[(parts[0], key)] = set(parts[4:])
    return res


def parse_report():
    """Return {(kind, key): outcome} for the two tables of the report."""
    text = open(MD).read()
    # the two tables live in Lemma 5.5 (the straight cluster) and Lemma 5.6 (the bent
    # one); we parse them separately because the middle rule "perp"/"Idle" occurs in
    # both.
    i55 = text.index("### 5.5 Lemma 5.5")
    i56 = text.index("### 5.6 Lemma 5.6")
    i57 = text.index("### 5.7 The hand-off states")
    res = {}
    for kind, chunk in (("S2", text[i55:i56]), ("B2", text[i56:i57])):
        for line in chunk.split("\n"):
            if not line.startswith("|"):
                continue
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if len(cells) != 4:
                continue
            m, r, s, outcome = cells
            mm = re.match(r"`([^`]+)`", m)
            rr = re.match(r"`([^`]+)`", r)
            ss = re.match(r"`([^`]+)`", s)
            if not (mm and rr and ss):
                continue
            m, r, s = mm.group(1), rr.group(1), ss.group(1)
            m = {"to_W": "toA", "to_N": "toB", "from_W": "fromA",
                 "from_N": "fromB", "towards_W": "tW",
                 "towards_E": "tE"}.get(m, m)
            r = r.lower()
            s = s.lower()
            if kind == "S2" and m not in ("tW", "tE", "perp", "idle"):
                continue
            if kind == "B2" and m not in ("toA", "toB", "fromA", "fromB", "idle"):
                continue
            # the report's outcome may be a sentence; take the first tag in it
            tags = re.findall(r"`(x|A|B\+|B\*|B|F|C-bent|C-straight)`", outcome)
            if not tags:
                continue
            res[(kind, (m, r, s))] = tags[0]
    return res


def main():
    checker = checker_out()
    report = parse_report()
    print("parsed %d table rows from the report" % len(report))
    bad = 0
    for key, tag in sorted(report.items()):
        got = checker.get(key)
        if got is None:
            print("no checker entry for", key)
            bad += 1
            continue
        want = ALIAS.get(tag, tag)
        if tag == "F":
            # a frozen cluster: the configuration does not change, so the checker
            # reports the same shape
            want = None
        if want is not None and want not in got:
            print("MISMATCH %s: report says %s, checker says %s"
                  % (key, tag, sorted(got)))
            bad += 1
        elif want is None:
            if not any(g.startswith("C-") for g in got):
                print("MISMATCH %s: report says F (frozen), checker says %s"
                      % (key, sorted(got)))
                bad += 1
    # the "any" shorthand rows of the report cover all four values of the third rule
    print("mismatches:", bad)
    # also count how many checker states are covered by the report
    covered = set()
    for (kind, key) in report:
        covered.add((kind, key))
    print("checker states:", len(checker), " report rows:", len(covered))


if __name__ == "__main__":
    main()
