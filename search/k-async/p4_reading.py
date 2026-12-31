"""Which reading of (P4) the referee's Algorithm B satisfies.

(P4) as amended in proof/k-async-ssync-separation.md (reading R; the original formula
tau = inf{t : D(t) != D(0)} literally means R' below, and R, R' are incomparable): D := D(C_0) is a ROBOT; tau is the first time
that robot leaves its initial position; every other robot must stay at its initial position on
[0, tau].  (Reading R.)
The referee's check (review/ec_threshold_algorithm.py) instead requires the others to stay put only
while the designation of the CURRENT configuration still equals D(C_0).  (Reading R'.)

Algorithm B (move m to the threshold rho = 1/2, and at rho = 1/2 let the far end move) satisfies
R' but violates R from every initial configuration with rho = 1/2: there D(C_0) = m, m never moves
(tau = infinity), and the far end moves.  This script runs B from (0, 1, 3) in SSYNC (any
schedule: only the far end ever has a non-nil move) and reports both readings.

Run:  .venv/bin/python p4_reading.py
"""
from fractions import Fraction as Fr


def roles(p):
    o = sorted(range(3), key=lambda i: p[i])
    lo, mid, hi = o
    g1, g2 = p[mid] - p[lo], p[hi] - p[mid]
    s, L = min(g1, g2), max(g1, g2)
    near, far = (lo, hi) if g1 <= g2 else (hi, lo)
    return mid, near, far, s, L, s / L


def designated(p):
    mid, near, far, s, L, rho = roles(p)
    if rho == 1:
        return None
    return mid if rho <= Fr(1, 2) else far


def alg_B(p, me):  # copied from the referee's description, not imported
    mid, near, far, s, L, rho = roles(p)
    if rho == 1:
        return p[me]
    if rho < Fr(1, 2):
        if me != mid:
            return p[me]
        sgn = 1 if p[far] > p[near] else -1
        return p[near] + sgn * (s + L) / 3
    if me != far:
        return p[me]
    sgn = 1 if p[mid] > p[far] else -1
    return p[far] + sgn * (L - s)


def main():
    p0 = [Fr(0), Fr(1), Fr(3)]
    D0 = designated(p0)
    p = list(p0)
    trace = []
    # FSYNC rounds, rigid moves; motion of a round sampled at 1/4, 1/2, 3/4, 1 of the way
    for _ in range(5):
        dest = [alg_B(p, i) for i in range(3)]
        for frac in (Fr(1, 4), Fr(1, 2), Fr(3, 4), Fr(1)):
            q = [p[i] + frac * (dest[i] - p[i]) for i in range(3)]
            trace.append(q)
        p = dest
    R_ok = True
    Rp_ok = True
    tau_reached = False
    for q in trace:
        if q[D0] != p0[D0]:
            tau_reached = True
        if not tau_reached and any(q[i] != p0[i] for i in range(3) if i != D0):
            R_ok = False
        if designated(q) == D0 and any(q[i] != p0[i] for i in range(3) if i != D0):
            Rp_ok = False
    print("initial (0,1,3): rho =", roles(p0)[5], " D(C_0) = robot", D0, "(the middle robot)")
    print("final configuration:", [str(x) for x in p], " rho =", roles(p)[5])
    print("robot D(C_0) ever moves:", tau_reached)
    print("(P4) amended (reading R) holds:  ", R_ok)
    print("referee's reading R' holds:     ", Rp_ok)


if __name__ == "__main__":
    main()
