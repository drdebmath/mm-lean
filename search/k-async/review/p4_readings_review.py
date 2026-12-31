"""Second-round referee checks on the two readings of (P4) in proof/k-async-ssync-separation.md.

R  : delta0 = D(C0) (a robot); every other robot stays at its initial position until delta0 has
     first moved.
R' : every other robot stays at its initial position while the designation D(C(t)) of the current
     configuration equals D(C0).

(1) R and R' are incomparable (neither implies the other): two concrete trajectories.
(2) Attempt to adapt the threshold trick to R: every oblivious policy in a finite family in which
    m's destination depends on rho (target rho' for m chosen per bin of rho in [0, 1/2], with the
    exact threshold rho = 1/2 as its own bin).  Under R, at every configuration with rho <= 1/2 only
    m may move (Lemma 3(a) under R, by obliviousness).  For each policy that leaves {rho <= 1/2}
    in the FSYNC run from several starts, check that the crossing move of m has an interior point
    with 1/2 < rho < 1 (which is what the 1-NestA adversary of Theorem 2 needs).
"""
from fractions import Fraction as Fr
from itertools import product


def rho_of(e0, m, e1):
    a, b = m - e0, e1 - m
    return min(a, b) / max(a, b)


def D(p):
    e0, m, e1 = p
    r = rho_of(e0, m, e1)
    if r == 1:
        return None
    if r <= Fr(1, 2):
        return 1
    return 2 if (e1 - m) > (m - e0) else 0


def check_R(traj):
    p0 = traj[0]
    d0 = D(p0)
    for p in traj:
        if p[d0] != p0[d0]:
            return True
        if any(p[i] != p0[i] for i in range(3) if i != d0):
            return False
    return True


def check_Rp(traj):
    p0 = traj[0]
    d0 = D(p0)
    for p in traj:
        if D(p) != d0:
            return True
        if any(p[i] != p0[i] for i in range(3) if i != d0):
            return False
    return True


def part1():
    # T1: from (0,1,3) (rho = 1/2), the far end moves first (algorithm B): R' yes, R no.
    T1 = [(Fr(0), Fr(1), Fr(3)), (Fr(0), Fr(1), Fr(29, 10)), (Fr(0), Fr(1), Fr(2))]
    # T2: from (0,1,4) (rho = 1/3), m moves a little (rho still < 1/2), then the far end moves
    #     while rho < 1/2: R yes (delta0 = m has moved), R' no.
    T2 = [(Fr(0), Fr(1), Fr(4)), (Fr(0), Fr(11, 10), Fr(4)), (Fr(0), Fr(11, 10), Fr(39, 10))]
    return [(check_R(T1), check_Rp(T1)), (check_R(T2), check_Rp(T2))]


BINS = [Fr(0), Fr(1, 8), Fr(1, 4), Fr(3, 8)]        # bins [b_i, b_{i+1}) of rho < 1/2, plus rho = 1/2
TARGETS = [Fr(1, 2), Fr(3, 5), Fr(3, 4), Fr(1), None]   # None: half-way to rho = 1/2 (stays below)


def m_target(e0, m, e1, t):
    """position of m (between e0 and e1, moving towards the far end) at which rho = t."""
    near_left = (m - e0) <= (e1 - m)
    S = e1 - e0
    s_new = t * S / (1 + t)                      # near gap with s/L = t
    return e0 + s_new if near_left else e1 - s_new


def part2():
    tested = exposed = 0
    for pol in product(TARGETS, repeat=len(BINS) + 1):
        # pol[i] for rho in bin i (rho < 1/2); pol[-1] for rho == 1/2 exactly
        def step(p):
            e0, m, e1 = p
            r = rho_of(e0, m, e1)
            if r == Fr(1, 2):
                t = pol[-1]
            else:
                i = max(i for i, b in enumerate(BINS) if r >= b)
                t = pol[i]
            if t is None:
                t = (r + Fr(1, 2)) / 2 if r < Fr(1, 2) else None
            if t is None or t <= r:
                return None
            return m_target(e0, m, e1, t)
        ok = True
        crossings = []
        for start in [(Fr(0), Fr(1), Fr(4)), (Fr(0), Fr(1), Fr(3)), (Fr(0), Fr(1), Fr(20))]:
            p = start
            for _ in range(200):
                r = rho_of(*p)
                if r > Fr(1, 2):
                    break
                nm = step(p)
                if nm is None:
                    ok = False
                    break
                q = (p[0], nm, p[2])
                if rho_of(*q) > Fr(1, 2):
                    crossings.append((p, q))
                p = q
            else:
                ok = False      # never leaves {rho <= 1/2}: violates (P3)
            if not ok:
                break
        if not ok:
            continue
        tested += 1
        all_exposed = True
        for p, q in crossings:
            # interior point with 1/2 < rho < 1: rho is continuous, rho(q) > 1/2; if rho(q) < 1,
            # points near q qualify; if rho(q) == 1, the IVT gives rho = 3/4 inside.  Verify by
            # sampling the open segment.
            found = False
            for k in range(1, 200):
                x = p[1] + (q[1] - p[1]) * Fr(k, 200)
                if Fr(1, 2) < rho_of(p[0], x, p[2]) < 1:
                    found = True
                    break
            all_exposed &= found
        exposed += all_exposed
    return tested, exposed


if __name__ == "__main__":
    (r1, rp1), (r2, rp2) = part1()
    print(f"T1 (far end first from rho = 1/2):        R holds: {r1},  R' holds: {rp1}")
    print(f"T2 (m nudges, then far end at rho < 1/2): R holds: {r2},  R' holds: {rp2}")
    print("=> R and R' are incomparable; R' is not 'weaker'.")
    t, e = part2()
    print(f"Policies for m that leave rho <= 1/2 from all test starts: {t}; "
          f"crossing move exposes a configuration with 1/2 < rho < 1 in its interior: {e}/{t}")
