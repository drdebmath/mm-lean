"""Check of the hand-derived geometry of the standard travelling pattern (STP3).

This is a *check* of the hand analysis in
`proof/torus-two-colours-colours.md`, not a proof and not a search: it only
simulates the *positions* of the three robots along the pattern whose moves
were derived by hand in the earlier reports, and it prints

  * the length of each phase (sweep, transverse),
  * the number of rounds in which the lone robot is alone (this is the number
    of times the rule `pi` of the lone robot is applied),
  * the pairwise distances / adjacency in the three configurations that the
    colour-change arguments of the report use.

Run:  python3 check_geometry.py
"""

from collections import deque


def dist(a, b, C, R):
    dx = (a[0] - b[0]) % C
    dx = min(dx, C - dx)
    dy = (a[1] - b[1]) % R
    dy = min(dy, R - dy)
    return dx + dy


def adjacent(a, b, C, R):
    return dist(a, b, C, R) == 1


def neighbours(p, C, R):
    x, y = p
    return [((x + 1) % C, y), ((x - 1) % C, y), (x, (y + 1) % R), (x, (y - 1) % R)]


def alone(p, others, C, R):
    for q in others:
        if adjacent(p, q, C, R):
            return False
    return True


def run(C, R):
    x0 = 0
    out = []
    # ---- state right after round 2 of a side meeting -------------------
    # trailer T at (x0,0), lone robot Z at (x0,1), old leader L at (x0,-2)
    T = (x0, 0)
    Z = (x0, 1)
    L = (x0, (-2) % R)
    out.append(("after side meeting r2: T,Z adjacent?",
                adjacent(T, Z, C, R), "L isolated?", alone(L, [T, Z], C, R),
                "dists", dist(T, Z, C, R), dist(T, L, C, R), dist(Z, L, C, R)))

    # ---- (P3) transverse march: the pair (T,Z) marches North -----------
    alone_rounds_transverse = 0
    k = 0
    while True:
        # start of the round: the pair is at (x0,k) and (x0,k+1)
        T = (x0, k % R)
        Z = (x0, (k + 1) % R)
        if alone(L, [T, Z], C, R):
            alone_rounds_transverse += 1
        if Z == (x0, (-3) % R):          # head-on meeting: leader next to L
            break
        k += 1
        if k > 4 * max(C, R):
            raise RuntimeError("no head-on meeting")
    transverse_len = k
    out.append(("transverse length (expect R-4)", transverse_len, R - 4,
                "alone rounds of the lone robot", alone_rounds_transverse))

    # ---- (P4) head-on meeting ----------------------------------------
    T = (x0, (-4) % R)
    Z = (x0, (-3) % R)
    L = (x0, (-2) % R)
    # the leader Z moves perpendicular (East), the trailer T follows, L stays
    Z2 = ((x0 + 1) % C, (-3) % R)
    T2 = (x0, (-3) % R)
    L2 = L
    out.append(("after head-on: bent cluster? T adjacent to Z and to L",
                adjacent(T2, Z2, C, R), adjacent(T2, L2, C, R),
                "Z adjacent to L?", adjacent(Z2, L2, C, R)))

    # ---- (P5) one more round ------------------------------------------
    T3 = ((x0 + 1) % C, (-3) % R)
    Z3 = ((x0 + 2) % C, (-3) % R)
    L3 = (x0, (-2) % R)
    out.append(("after P5: T,Z adjacent?", adjacent(T3, Z3, C, R),
                "L isolated?", alone(L3, [T3, Z3], C, R),
                "dists", dist(T3, Z3, C, R), dist(T3, L3, C, R), dist(Z3, L3, C, R)))

    # ---- (P6) next sweep: the pair marches East along the row ---------
    alone_rounds_sweep = 0
    m = 0
    while True:
        T4 = ((x0 + 1 + m) % C, (-3) % R)
        Z4 = ((x0 + 2 + m) % C, (-3) % R)
        if alone(L3, [T4, Z4], C, R):
            alone_rounds_sweep += 1
        if Z4 == (x0, (-3) % R):        # side meeting: leader at the foot
            break
        m += 1
        if m > 4 * max(C, R):
            raise RuntimeError("no side meeting")
    sweep_len = m
    out.append(("sweep length (expect C-2)", sweep_len, C - 2,
                "alone rounds of the lone robot", alone_rounds_sweep))
    return out


for (C, R) in [(6, 6), (6, 9), (9, 9), (9, 12), (12, 12), (15, 9), (6, 12)]:
    print("=" * 70)
    print("C x R = %d x %d" % (C, R))
    for line in run(C, R):
        print("   ", line)
