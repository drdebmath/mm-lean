"""Referee replay of Theorem 2 (EC not in 1-NestA) and Remark 6 (TF geometry) of
proof/k-async-ssync-separation.md.  Independent of ../sim.py.

1. Interval-class checker: given activity intervals per robot, decide membership in k-NestA and
   k-ASYNC exactly as defined in Kirkpatrick et al., Distrib. Comput. 37 (2024), Sec. 3.3.1.
2. EC: three SSYNC-correct algorithms (the report's, and two variants with different step
   lengths).  For each: random SSYNC sanity check, then the proof's recipe (FSYNC run, round j in
   which rho crosses 1/2, point p with rho = 3/4 on m's segment, g = far end activated once at
   t_p inside m's interval), then check that the timed execution is 1-NestA (hence k-NestA and
   k-ASYNC) and that two robots move on a common open interval (P2 violated).
3. TF: alpha as defined in Def. 2 of Flocchini-Santoro-Sudo-Wada (OPODIS 2023), recomputed from
   the vectors; Lemma 6's start (alpha = pi/4, a moving down Y(A)) and the report's corrected
   instance.
"""
from fractions import Fraction as Fr
import math
import random


# ---------------------------------------------------------------- 1. interval classes
def nested_or_disjoint(I, J):
    (a, b), (c, d) = I, J
    return b < c or d < a or (a <= c and d <= b) or (c <= a and b <= d)


def in_k_nesta(ivs, k):
    robots = list(ivs)
    for x in robots:
        for y in robots:
            if x == y:
                continue
            for I in ivs[x]:
                for J in ivs[y]:
                    if not nested_or_disjoint(I, J):
                        return False
                cnt = sum(1 for J in ivs[y] if I[0] <= J[0] and J[1] <= I[1])
                if cnt > k:
                    return False
    return True


def in_k_async(ivs, k):
    for x in ivs:
        for y in ivs:
            if x == y:
                continue
            for I in ivs[x]:
                if sum(1 for J in ivs[y] if I[0] <= J[0] <= I[1]) > k:
                    return False
    return True


# ---------------------------------------------------------------- 2. EC
def roles(p):
    o = sorted(p, key=lambda n: p[n])
    lo, mid, hi = o
    g1, g2 = p[mid] - p[lo], p[hi] - p[mid]
    s, L = min(g1, g2), max(g1, g2)
    near, far = (lo, hi) if g1 <= g2 else (hi, lo)
    return mid, near, far, s, L, s / L


def make_alg(f1, f2):
    """phase 1: m moves the fraction f1 of the way to the midpoint (f1 = 1: to the midpoint);
    phase 2: far end moves the fraction f2 of L - s towards m."""
    def alg(p, me):
        mid, near, far, s, L, rho = roles(p)
        if rho == 1:
            return p[me]
        if rho <= Fr(1, 2):
            if me != mid:
                return p[me]
            target = (p[near] + p[far]) / 2
            return p[mid] + f1 * (target - p[mid])
        if me != far:
            return p[me]
        sgn = 1 if p[mid] > p[far] else -1
        return p[far] + sgn * f2 * (L - s)
    return alg


ALGS = {"report": make_alg(Fr(1), Fr(1)), "thirds": make_alg(Fr(1, 3), Fr(1, 2)),
        "quarter": make_alg(Fr(1, 4), Fr(3, 4))}


def ssync_sanity(alg, trials=300, seed=7):
    rnd = random.Random(seed)
    for _ in range(trials):
        xs = sorted(rnd.sample(range(50), 3))
        p = dict(zip("abc", map(Fr, xs)))
        if roles(p)[5] == 1:
            continue
        order = sorted(p, key=lambda n: p[n])
        mid, near, far, s, L, rho = roles(p)
        D0 = mid if rho <= Fr(1, 2) else far
        first = None
        for _r in range(400):
            act = [n for n in p if rnd.random() < .6] or [rnd.choice("abc")]
            dest = {n: alg(p, n) for n in act}
            mv = [n for n in act if dest[n] != p[n]]
            assert len(mv) <= 1
            for n in mv:
                if first is None:
                    first = n
                    assert n == D0
                frac = Fr(rnd.choice([1, 1, 2, 3]), 3)  # non-rigid stop (>= 1/3 of the way)
                p[n] = p[n] + frac * (dest[n] - p[n])
            assert sorted(p, key=lambda n: p[n]) == order
            if roles(p)[5] > Fr(999, 1000):
                break
        else:
            raise AssertionError("no progress")
    return True


def nesta_counterexample(alg):
    p = {"e": Fr(0), "m": Fr(1), "f": Fr(4)}       # rho = 1/3, D = m
    ivs = {"e": [], "m": [], "f": []}
    j = 0
    while True:                                     # FSYNC, rigid, rounds [j, j+1/2]
        dest = {n: alg(p, n) for n in p}
        movers = [n for n in p if dest[n] != p[n]]
        assert movers == ["m"], movers               # Lemma 3(a)/(b) on this algorithm
        rho0 = roles(p)[5]
        q = dict(p); q["m"] = dest["m"]
        if roles(q)[5] > Fr(1, 2):
            break
        for n in p:
            ivs[n].append((Fr(j), Fr(j) + Fr(1, 2)))
        p = q
        j += 1
        assert j < 200
    # round j: m moves from p['m'] to dest['m'] at constant speed during (j+1/8, j+1/2)
    a, b = p["m"], dest["m"]
    # find p* on the segment with rho = target in (1/2, min(1, rho_end)) (IVT; rho is monotone
    # on this segment here)
    q_end = dict(p); q_end["m"] = b
    target = (Fr(1, 2) + min(Fr(1), roles(q_end)[5])) / 2
    lo, hi = Fr(0), Fr(1)
    for _ in range(60):
        mid = (lo + hi) / 2
        r = dict(p); r["m"] = a + mid * (b - a)
        if roles(r)[5] < target:
            lo = mid
        else:
            hi = mid
    lam = lo
    r = dict(p); r["m"] = a + lam * (b - a)
    rho_p = roles(r)[5]
    assert Fr(1, 2) < rho_p < 1 and 0 < lam < 1
    g = roles(r)[2]
    other = "e" if g == "f" else "f"
    t0, t1 = Fr(j) + Fr(1, 8), Fr(j) + Fr(1, 2)
    t_p = t0 + lam * (t1 - t0)
    eta = (t1 - t_p) / 2
    ivs["m"].append((Fr(j), t1))
    ivs[other].append((Fr(j), Fr(j)))               # looks, computes nil, ends at once
    ivs[g].append((t_p, t_p + eta))
    dest_g = alg(r, g)
    assert dest_g != r[g], "g computes nil: algorithm would not solve EC from C_p"
    # g moves during (t_p + eta/2, t_p + eta), m during (t0, t1): overlap
    overlap = (max(t_p + eta / 2, t0), min(t_p + eta, t1))
    assert overlap[0] < overlap[1]
    # continuation: a few FSYNC rounds of disjoint intervals
    for i in range(1, 4):
        for n in ivs:
            ivs[n].append((Fr(j + i), Fr(j + i) + Fr(1, 2)))
    return dict(j=j, rho_p=float(rho_p), g=g, t_p=t_p, overlap=overlap,
                nesta1=in_k_nesta(ivs, 1), async1=in_k_async(ivs, 1))


# ---------------------------------------------------------------- 3. TF
def tf_alpha(A, B, C, D):
    """alpha = min(angle BAA', angle ABB'), A', B' feet of perpendiculars on line CD."""
    def foot(P):
        ux, uy = C[0] - D[0], C[1] - D[1]
        t = ((P[0] - D[0]) * ux + (P[1] - D[1]) * uy) / (ux * ux + uy * uy)
        return (D[0] + t * ux, D[1] + t * uy)

    def ang(V, P, W):
        v = (P[0] - V[0], P[1] - V[1]); w = (W[0] - V[0], W[1] - V[1])
        return math.acos((v[0] * w[0] + v[1] * w[1]) / math.hypot(*v) / math.hypot(*w))
    return min(ang(A, B, foot(A)), ang(B, A, foot(B)))


def tf_valid(A, B, C, D):
    Q = [A, B, C, D]
    cr = [(Q[(i+1) % 4][0]-Q[i][0])*(Q[(i+2) % 4][1]-Q[(i+1) % 4][1])
          - (Q[(i+1) % 4][1]-Q[i][1])*(Q[(i+2) % 4][0]-Q[(i+1) % 4][0]) for i in range(4)]
    convex = all(c > 0 for c in cr) or all(c < 0 for c in cr)
    sides = {"AB": math.dist(A, B), "BC": math.dist(B, C), "CD": math.dist(C, D), "DA": math.dist(D, A)}
    longest = all(sides["CD"] > v for k_, v in sides.items() if k_ != "CD")

    def par(P1, P2, P3, P4):
        return abs((P2[0]-P1[0])*(P4[1]-P3[1]) - (P2[1]-P1[1])*(P4[0]-P3[0])) < 1e-12
    trap = par(A, B, D, C) or par(B, C, A, D)
    return convex, longest, not trap


if __name__ == "__main__":
    # SSYNC embedding sanity: three robots, rounds with arbitrary subsets
    ivs = {n: [] for n in "abc"}
    rnd = random.Random(3)
    for i in range(30):
        for n in [n for n in "abc" if rnd.random() < .5] or ["a"]:
            ivs[n].append((Fr(i), Fr(i) + Fr(1, 2)))
    print("SSYNC embedding is 1-NestA:", in_k_nesta(ivs, 1), " and 1-ASYNC:", in_k_async(ivs, 1))
    for name, alg in ALGS.items():
        print(f"EC alg '{name}': SSYNC sanity", ssync_sanity(alg))
        res = nesta_counterexample(alg)
        print(f"   1-NestA recipe: crossing round j={res['j']}, rho(C_p)={res['rho_p']:.4f}, g={res['g']},"
              f" simultaneous motion on ({float(res['overlap'][0]):.4f}, {float(res['overlap'][1]):.4f});"
              f" schedule in 1-NestA: {res['nesta1']}, in 1-ASYNC: {res['async1']}")
        assert res["nesta1"] and res["async1"]
    # TF: Lemma 6 as printed.  CD on the x-axis; B fixed; A above B with alpha = pi/4; a moves
    # down along Y(A) (towards B's height).
    D, C = (0.0, 0.0), (10.0, 0.0)
    B = (9.0, 1.5)
    A0 = (6.5, 4.0)          # |dx| = 2.5, dy = 2.5: alpha = 45 deg
    print("TF Lemma 6 start: alpha =", round(math.degrees(tf_alpha(A0, B, C, D)), 3), "valid:", tf_valid(A0, B, C, D))
    for h in (3.9, 3.5, 3.0, 2.5, 1.6):
        A = (6.5, h)
        print(f"   a at height {h}: alpha = {math.degrees(tf_alpha(A, B, C, D)):.2f} deg (printed proof needs < 45)")
    # report's corrected instance
    D, C, A = (0.0, 0.0), (10.0, 0.0), (9.0, 4.0)
    bad = []
    for i in range(0, 301):
        h = 1 + 3 * i / 300
        if h >= 4:
            continue
        Bh = (11.0, h)
        cv, lg, nt = tf_valid(A, Bh, C, D)
        al = math.degrees(tf_alpha(A, Bh, C, D))
        if not (cv and lg and nt):
            bad.append(h)
        if abs(h - 2) < 1e-9 or abs(h - 1) < 1e-9 or abs(h - 3) < 1e-9:
            print(f"   corrected instance B=(11,{h}): alpha={al:.2f}, convex={cv}, CD unique longest={lg}, not trapezoid={nt}")
    print("   heights in [1,4) giving an invalid quadrilateral:", bad)
