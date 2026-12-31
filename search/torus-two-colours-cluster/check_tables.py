#!/usr/bin/env python3
"""Checker for the hand-derived case tables of proof/torus-two-colours-cluster.md.

THIS IS NOT A PROOF AND NOT A SEARCH FOR AN ALGORITHM.  It re-computes, for each
hand-derived state of the case analysis (Sections 5.1-5.6 of the report), the
*type* of the configuration that the adversary can produce, so that the hand
tables can be checked for arithmetic slips (adjacency, distances, collisions,
swaps).  The tables in the report are the argument; this file only re-does the
arithmetic of each line of them.

Usage:  python3 check_tables.py [C R]     (default 6 6; also run with 9 9, 12 12)

Outcome tags printed here:
  A        the three robots are pairwise non-adjacent  (Type A: fatal, Thm 1)
  x        a collision or a swap (the algorithm is incorrect)
  B        Type B, the pair differently coloured, the lone robot on the pair's
           line or at perpendicular distance 1  (the travelling configuration)
  B*       Type B, the lone robot at perpendicular distance >= 2 from the
           pair's line  (fatal, Lemma 3)
  B+       Type B, the pair has two robots of the same colour  (fatal unless the
           same-colour rule is "Idle with a colour change")
"""

import sys
from itertools import product

C = int(sys.argv[1]) if len(sys.argv) > 1 else 6
R = int(sys.argv[2]) if len(sys.argv) > 2 else 6


def dist(a, b):
    dx = abs(a[0] - b[0]) % C
    dy = abs(a[1] - b[1]) % R
    return min(dx, C - dx) + min(dy, R - dy)


def adj(a, b):
    return dist(a, b) == 1


def classify(pos):
    (p, q, r) = pos
    e = [adj(p, q), adj(p, r), adj(q, r)]
    n = sum(e)
    if n == 0:
        return "A"
    if n == 1:
        return "B"
    if n == 3:
        return "TRI"
    if e[0] and e[1]:
        mid, x, y = p, q, r
    elif e[0] and e[2]:
        mid, x, y = q, p, r
    else:
        mid, x, y = r, p, q
    v = ((x[0] - mid[0]) % C, (x[1] - mid[1]) % R)
    w = ((y[0] - mid[0]) % C, (y[1] - mid[1]) % R)
    opposite = ((v[0] + w[0]) % C == 0 and (v[1] + w[1]) % R == 0)
    return "C-straight" if opposite else "C-bent"


def lone_distance(pos):
    pairs = [(i, j) for i in range(3) for j in range(i + 1, 3) if adj(pos[i], pos[j])]
    if len(pairs) != 1:
        return None
    idx = list(pairs[0])
    k = ({0, 1, 2} - set(idx)).pop()
    p, q = pos[idx[0]], pos[idx[1]]
    if p[1] == q[1]:
        d = abs(pos[k][1] - p[1]) % R
        return min(d, R - d)
    d = abs(pos[k][0] - p[0]) % C
    return min(d, C - d)


def outcome(pos, col):
    if len(set(pos)) != 3:
        return "x"
    for i in range(3):
        for j in range(3):
            if i != j and pos[i] == ORIG[j] and pos[j] == ORIG[i]:
                return "x"
    t = classify(pos)
    if t != "B":
        return t
    # Type B: which robots form the pair?
    pairs = [(i, j) for i in range(3) for j in range(i + 1, 3) if adj(pos[i], pos[j])]
    if len(pairs) != 1:
        return "B"
    i, j = pairs[0]
    if col[i] == col[j]:
        return "B+"
    dl = lone_distance(pos)
    if dl is not None and dl >= 2:
        return "B*"
    return "B"


def run(name, pos0, col0, choices):
    """choices: list (one per robot) of lists of possible new positions."""
    global ORIG
    ORIG = pos0
    res = set()
    for combo in product(*choices):
        res.add(outcome(list(combo), col0))
    # the report's claim: at most one of {A, x, B, B*, B+} is *forced*; the
    # adversary picks one; print the whole set so that the hand table can be
    # compared with it.
    print("%-34s %s" % (name, " ".join(sorted(res))))
    return res


# ------------------------------------------------------------------ straight
def straight_pos(mu, rw, se, col=(1, 1, 2)):
    W, M, E = (0, 0), (1, 0), (2, 0)
    pos = [W, M, E]
    w = {"towards": [(1, 0)], "away": [(-1, 0)],
         "perp": [(0, 1), (0, -1)], "idle": [(0, 0)]}[rw]
    m = {"tW": [(0, 0)], "tE": [(2, 0)], "perp": [(1, 1), (1, -1)],
         "idle": [(1, 0)]}[mu]
    e = {"towards": [(1, 0)], "away": [(3, 0)],
         "perp": [(2, 1), (2, -1)], "idle": [(2, 0)]}[se]
    return pos, list(col), [w, m, e]


def bent_pos(mu, ra, rb, col=(1, 1, 2)):
    A, K, B = (0, 0), (1, 0), (1, 1)
    pos = [A, K, B]
    k = {"toA": [(0, 0)], "toB": [(1, 1)], "fromA": [(2, 0)],
         "fromB": [(1, -1)], "idle": [(1, 0)]}[mu]
    a = {"towards": [(1, 0)], "away": [(-1, 0)],
         "perp": [(0, 1), (0, -1)], "idle": [(0, 0)]}[ra]
    b = {"towards": [(1, 0)], "away": [(1, 2)],
         "perp": [(2, 1), (0, 1)], "idle": [(1, 1)]}[rb]
    return pos, list(col), [a, k, b]


def main():
    print("=== torus %d x %d ===" % (C, R))
    print()
    print("--- 5.1  straight, all three the same colour (S1) ---")
    # W,M,E all colour 1.  W and E share the rule; M has rule idle or any.
    for rw in ["towards", "away", "perp", "idle"]:
        W, M, E = (0, 0), (1, 0), (2, 0)
        pos = [W, M, E]
        w = {"towards": [(1, 0)], "away": [(-1, 0)],
             "perp": [(0, 1), (0, -1)], "idle": [(0, 0)]}[rw]
        e = {"towards": [(1, 0)], "away": [(3, 0)],
             "perp": [(2, 1), (2, -1)], "idle": [(2, 0)]}[rw]
        for mu in ["idle", "any"]:
            m = [(1, 0)] if mu == "idle" else [(1, 1), (1, -1), (0, 0), (2, 0)]
            run("S1  rw=%-8s mu=%-4s" % (rw, mu), pos, [1, 1, 1], [w, m, e])

    print()
    print("--- 5.2  straight, the two ends the same colour (S3) ---")
    for rw in ["towards", "away", "perp", "idle"]:
        W, M, E = (0, 0), (1, 0), (2, 0)
        pos = [W, M, E]
        w = {"towards": [(1, 0)], "away": [(-1, 0)],
             "perp": [(0, 1), (0, -1)], "idle": [(0, 0)]}[rw]
        e = {"towards": [(1, 0)], "away": [(3, 0)],
             "perp": [(2, 1), (2, -1)], "idle": [(2, 0)]}[rw]
        for mu in ["idle", "any"]:
            m = [(1, 0)] if mu == "idle" else [(1, 1), (1, -1), (0, 0), (2, 0)]
            run("S3  rw=%-8s mu=%-4s" % (rw, mu), pos, [1, 2, 1], [w, m, e])

    print()
    print("--- 5.3  bent, all three the same colour (B1) ---")
    for ra in ["towards", "away", "perp", "idle"]:
        A, K, B = (0, 0), (1, 0), (1, 1)
        pos = [A, K, B]
        a = {"towards": [(1, 0)], "away": [(-1, 0)],
             "perp": [(0, 1), (0, -1)], "idle": [(0, 0)]}[ra]
        b = {"towards": [(1, 0)], "away": [(1, 2)],
             "perp": [(2, 1), (0, 1)], "idle": [(1, 1)]}[ra]
        for mu in ["to_any", "from_both", "idle"]:
            k = {"to_any": [(0, 0), (1, 1)],
                 "from_both": [(2, 0), (1, -1)],
                 "idle": [(1, 0)]}[mu]
            run("B1  ra=%-8s mu=%-10s" % (ra, mu), pos, [1, 1, 1], [a, k, b])

    print()
    print("--- 5.4  bent, the two ends the same colour (B3) ---")
    for ra in ["towards", "away", "perp", "idle"]:
        A, K, B = (0, 0), (1, 0), (1, 1)
        pos = [A, K, B]
        a = {"towards": [(1, 0)], "away": [(-1, 0)],
             "perp": [(0, 1), (0, -1)], "idle": [(0, 0)]}[ra]
        b = {"towards": [(1, 0)], "away": [(1, 2)],
             "perp": [(2, 1), (0, 1)], "idle": [(1, 1)]}[ra]
        for mu in ["to_any", "from_both", "idle"]:
            k = {"to_any": [(0, 0), (1, 1)],
                 "from_both": [(2, 0), (1, -1)],
                 "idle": [(1, 0)]}[mu]
            run("B3  ra=%-8s mu=%-10s" % (ra, mu), pos, [1, 2, 1], [a, k, b])

    print()
    print("--- 5.5  straight, the two adjacent the same colour (S2) ---")
    for mu in ["tW", "tE", "perp", "idle"]:
        for rw in ["towards", "away", "perp", "idle"]:
            for se in ["towards", "away", "perp", "idle"]:
                pos, col, ch = straight_pos(mu, rw, se)
                run("S2  mu=%-4s rw=%-8s se=%-8s" % (mu, rw, se), pos, col, ch)

    print()
    print("--- 5.6  bent, the two adjacent the same colour (B2) ---")
    for mu in ["toA", "toB", "fromA", "fromB", "idle"]:
        for ra in ["towards", "away", "perp", "idle"]:
            for rb in ["towards", "away", "perp", "idle"]:
                pos, col, ch = bent_pos(mu, ra, rb)
                run("B2  mu=%-6s ra=%-8s rb=%-8s" % (mu, ra, rb), pos, col, ch)


if __name__ == "__main__":
    main()
