#!/usr/bin/env python3
"""Arithmetic checker for `proof/torus-two-colours-samepair.md`.

This script does **not** search for anything and it is **not** a step of any
proof.  It only re-does the arithmetic of the hand-written traces and of the
hand-written case analysis of the report:

  (A) the two "bad sets" of the perpendicular reading (Lemma 3 of the report);
  (B) the claim that every admissible third robot has an admissible neighbour
      (Lemma 3 of the report);
  (C) the successors of the "away" reading (Lemma 4 of the report) and the
      list of the six exceptional positions;
  (D) the all-isolated successor one round later in the all-same-colour case
      (Lemma 5 of the report);
  (E) the "distant lone robot" case (Lemma 6 of the report): for each of the
      sixteen readings of the pair's two rules and for each admissible position
      of the lone robot, does the adversary have a choice that reaches the
      all-isolated configuration in one round?
  (F) the four-round staircase cycle (Lemma 6 of the report).

Run:  python3 check_samepair.py
"""

from itertools import product

E = (1, 0)
N = (0, 1)
W = (-1, 0)
S = (0, -1)
DIRS = (E, N, W, S)
OPPOSITE = {E: W, N: S, W: E, S: N}


class Torus:
    def __init__(self, C, R):
        self.C, self.R = C, R

    def add(self, p, d):
        return ((p[0] + d[0]) % self.C, (p[1] + d[1]) % self.R)

    def dist(self, p, q):
        dx = abs(p[0] - q[0])
        dy = abs(p[1] - q[1])
        dx = min(dx, self.C - dx)
        dy = min(dy, self.R - dy)
        return dx + dy

    def adjacent(self, p, q):
        return self.dist(p, q) == 1

    def all_isolated(self, ps):
        return all(self.dist(ps[i], ps[j]) >= 2
                   for i, j in product(range(3), repeat=2) if i != j)

    def nodes(self):
        return [(x, y) for x in range(self.C) for y in range(self.R)]

    def norm(self, p):
        return (p[0] % self.C, p[1] % self.R)

    def closed_nbhd(self, p):
        p = self.norm(p)
        return {p} | {self.add(p, d) for d in DIRS}

    def axis(self, p, q):
        """The direction from p to q, if p and q are on a common row/column."""
        for d in DIRS:
            if self.add(p, d) == q:
                return d
        return None


def admissible(T, A, B, Z):
    """Z is adjacent to neither A nor B."""
    return not (T.adjacent(Z, A) or T.adjacent(Z, B))


def report(name, ok):
    print(f"{name}: {'OK' if ok else 'FAILED'}")
    if not ok:
        raise SystemExit(1)


# ---------------------------------------------------------------- (A) and (B)
def check_perpendicular(C, R):
    T = Torus(C, R)
    A, B = (0, 0), (1, 0)
    F = T.closed_nbhd(A) | T.closed_nbhd(B)          # forbidden positions of Z
    opt1 = ((0, 1), (1, -1))                          # the two diverging outcomes
    opt2 = ((0, -1), (1, 1))
    bad1 = T.closed_nbhd(opt1[0]) | T.closed_nbhd(opt1[1])
    bad2 = T.closed_nbhd(opt2[0]) | T.closed_nbhd(opt2[1])
    report(f"({C}x{R}) (A) Bad1 & Bad2  subset of  F", (bad1 & bad2) <= F)
    report(f"({C}x{R}) (A) Bad1 & Bad2  =  {sorted(bad1 & bad2)}",
           sorted(bad1 & bad2) == sorted({(0, 0), (0, 1), (0, R - 1),
                                         (1, 0), (1, 1), (1, R - 1)}))
    good = all(not (Z in bad1 and Z in bad2)
               for Z in T.nodes() if admissible(T, A, B, Z))
    report(f"({C}x{R}) (A) every admissible Z has a good option", good)
    good2 = all(any(admissible(T, A, B, T.add(Z, d)) for d in DIRS)
                for Z in T.nodes() if admissible(T, A, B, Z))
    report(f"({C}x{R}) (B) every admissible Z has an admissible neighbour", good2)
    quads = {frozenset(q) for q in product(sorted(F), repeat=4) if len(set(q)) == 4
             and all(T.dist(q[i], q[j]) == 2 for i, j in product(range(4), repeat=2) if i != j)}
    centres = set()
    for q in quads:
        c = [p for p in T.nodes() if T.dist(p, sorted(q)[0]) == 1
             and all(T.dist(p, x) == 1 for x in q)]
        centres |= set(c)
    report(f"({C}x{R}) (B) the 4-subsets of F pairwise at distance 2 have centres "
           f"{sorted(centres)} (A and B only)", centres == {A, B})


# ------------------------------------------------------------------------ (C)
def check_away(C, R):
    T = Torus(C, R)
    A, B = (0, 0), (1, 0)
    F = T.closed_nbhd(A) | T.closed_nbhd(B)
    Ap, Bp = (-1, 0), (2, 0)                        # the "away" successors
    bad = (T.closed_nbhd(Ap) | T.closed_nbhd(Bp)) - F
    report(f"({C}x{R}) (C) the exceptional positions of the away reading = "
           f"{sorted(bad)}",
           sorted(bad) == sorted({(C - 2, 0), (C - 1, 1), (C - 1, R - 1),
                                  (3, 0), (2, 1), (2, R - 1)}))
    report(f"({C}x{R}) (C) distance(Ap,Bp) = 3", T.dist(Ap, Bp) == 3)
    ok = all(not (T.adjacent(Z, Ap) and T.adjacent(Z, Bp)) for Z in bad)
    report(f"({C}x{R}) (C) Z is adjacent to at most one of the two", ok)
    # (C2) from each of the six exceptional positions the adversary can move Z to a
    #      node that is admissible and adjacent to neither A' nor B'
    good = 0
    for Z in bad:
        opts = [T.add(Z, d) for d in DIRS]
        good += any(admissible(T, A, B, o) and not T.adjacent(o, Ap)
                    and not T.adjacent(o, Bp) for o in opts)
    report(f"({C}x{R}) (C2) each of the six positions has a good neighbour", good == len(bad))


# ------------------------------------------------------------------------ (D)
def check_all_same_colour(C, R):
    T = Torus(C, R)
    A, B = (0, 0), (1, 0)
    F = T.closed_nbhd(A) | T.closed_nbhd(B)
    Ap, Bp = (-1, 0), (2, 0)
    bad = sorted((T.closed_nbhd(Ap) | T.closed_nbhd(Bp)) - F)
    ok = True
    details = []
    for Z in bad:
        # the pair that survives is {Ap, Z} or {Bp, Z}; the other one is the lone robot
        if T.adjacent(Z, Ap):
            P1, P2, L = Ap, Z, Bp
        else:
            P1, P2, L = Bp, Z, Ap
        if T.adjacent(P1, L) or T.adjacent(P2, L):
            ok = False
        # the same-coloured pair {P1, P2} separates ("away") in the next round:
        # each member moves one step away from the other
        ax = T.axis(P1, P2)
        P1n = T.add(P1, OPPOSITE[ax])
        P2n = T.add(P2, ax)
        options = [L] + [T.add(L, d) for d in DIRS]
        good = [o for o in options
                if T.dist(o, P1n) >= 2 and T.dist(o, P2n) >= 2
                and T.dist(P1n, P2n) >= 2]
        details.append((Z, P1n, P2n, len(good)))
        if not good:
            ok = False
    report(f"({C}x{R}) (D) the all-same-colour successor is all-isolated "
           f"({details})", ok)


# ------------------------------------------------------------------------ (E)
def move_options(T, rule, robot, other):
    """The global moves the adversary can realise for one robot."""
    if rule == 'Idle':
        return [None]
    axis = T.axis(robot, other)
    if rule == 'towards':
        return [axis]
    if rule == 'away':
        return [OPPOSITE[axis]]
    if rule == 'perp':
        return [d for d in DIRS if d not in (axis, OPPOSITE[axis])]
    raise ValueError(rule)


def check_distant_lone(C, R):
    T = Torus(C, R)
    A, B = (0, 0), (1, 0)
    readings = list(product(['towards', 'away', 'perp', 'Idle'], repeat=2))
    summary = {}
    for reading in readings:
        reach_iso = 0
        total = 0
        for Z in T.nodes():
            if not admissible(T, A, B, Z):
                continue
            if Z[1] in (0, 1, R - 1):     # perpendicular distance >= 2 from the line y=0
                continue
            total += 1
            hit = False
            for (da, db) in product(move_options(T, reading[0], A, B),
                                    move_options(T, reading[1], B, A)):
                A2 = A if da is None else T.add(A, da)
                B2 = B if db is None else T.add(B, db)
                if A2 == B2:
                    continue
                if T.adjacent(A, B) and {A2, B2} == {A, B}:
                    continue                      # a swap: illegal
                if T.adjacent(A2, B2) and T.adjacent(A, B) and \
                   {A2, B2} == {T.add(A, da), T.add(B, db)} and da is not None and db is not None:
                    continue
                for dz in [None] + list(DIRS):
                    Z2 = Z if dz is None else T.add(Z, dz)
                    if Z2 == A2 or Z2 == B2:
                        continue
                    if T.dist(Z2, A2) < 2 or T.dist(Z2, B2) < 2:
                        continue
                    if T.dist(A2, B2) < 2:
                        continue
                    if T.all_isolated((A2, B2, Z2)):
                        hit = True
            if hit:
                reach_iso += 1
        summary[reading] = (reach_iso, total)
    for reading, (r, t) in sorted(summary.items()):
        print(f"   reading {reading}: the adversary reaches the all-isolated "
              f"configuration in {r} of {t} positions")


# ------------------------------------------------------------------------ (F)
def check_staircase(C, R):
    T = Torus(C, R)
    trace = [((0, 0), (1, 0)), ((1, 0), (1, 1)), ((1, 1), (0, 1)),
             ((0, 1), (0, 0)), ((0, 0), (1, 0))]
    report(f"({C}x{R}) (F) the four-round staircase cycle is a cycle",
           all(trace[i][1] == trace[i + 1][0] for i in range(4)))
    block = {(0, 0), (1, 0), (1, 1), (0, 1)}
    report(f"({C}x{R}) (F) the cycle stays inside one 2x2 block",
           all(p in block for pair in trace for p in pair))


if __name__ == "__main__":
    for (C, R) in [(6, 6), (6, 9), (9, 9), (6, 12), (12, 12), (8, 8), (7, 9)]:
        print(f"--- {C} x {R} ---")
        check_perpendicular(C, R)
        check_away(C, R)
        check_all_same_colour(C, R)
        check_staircase(C, R)
    print("--- the distant-lone-robot table (6 x 9) ---")
    check_distant_lone(6, 9)
    print("all checks passed")
