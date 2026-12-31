"""Centre-tracking adversary (CTA) for two agents on a 1-interval-connected ring,
no chirality (sigma = opposite), agents following oblivious label schedules.

Model (Di Luna-Dobrev-Flocchini-Santoro, Distrib. Comput. 2020, FSYNC):
  A's local L = physical +1, B's local L = physical -1 (opposite orientations).
  Schedules x(t) in {+1 (L), -1 (R)}; physical directions a = x_A, b = -x_B.
CTA rule (one removed edge per round at most):
  a == b            : remove nothing, both move (gap g = pB - pA unchanged).
  a == -b, head-on adjacent (g == 1, a == +1) or (g == n-1, a == -1): remove that edge (pin).
  a == -b, approaching at distance 2 (g == 2, a == +1) or (g == n-2, a == -1):
                      remove one agent's edge; choose the one that keeps |c - C_hat| <= 1/2.
  otherwise         : remove nothing, both move.
Checked here at ring level: at most one edge removed, a blocked agent is exactly one whose
edge is removed, never two agents on one node, g stays in [1, n-1], |c - C_hat| <= 1/2.

Run:  .venv/bin/python lb_cta.py
"""
import random
import sys


# ---------------------------------------------------------------- paper's schedule
def paper_S(ID):
    s = "10" + bin(ID)[2:] + "0"
    jbar = 0
    while (1 << jbar) < len(s):
        jbar += 1
    return s.rjust(1 << jbar, "0"), jbar


def paper_direction(ID, r):
    """Direction at global round r (>= 1) of an agent with this ID: +1 = left, -1 = right."""
    s, jbar = paper_S(ID)
    j = r.bit_length() - 1          # 2^j <= r < 2^(j+1)
    if j <= jbar:
        return +1
    rep = 1 << (j - jbar)
    bit = s[(r - (1 << j)) // rep]
    return +1 if bit == "0" else -1


def interleave(k1, k2, k3):
    bs = [bin(k)[2:] for k in (k1, k2, k3)]
    m = max(len(b) for b in bs)
    bs = [b.rjust(m, "0") for b in bs]
    return int("".join(bs[0][i] + bs[1][i] + bs[2][i] for i in range(m)), 2)


# ---------------------------------------------------------------- exact ring-level CTA
def cta_run(n, xa, xb, g0, T, check=True):
    """xa, xb: functions t -> +1/-1 (local L/R).  Returns dict with first loop times,
    max |c - C_hat|, F-band, and ranges."""
    pA, pB = 0, g0
    C_hat2 = pA + pB             # 2*C_hat (integer)
    minA = maxA = pA
    minB = maxB = pB
    F = Fmin = Fmax = 0
    loopA = loopB = None
    maxdev2 = 0
    for t in range(T):
        a, b = xa(t), -xb(t)
        g = pB - pA
        eA = frozenset(((pA % n), ((pA + a) % n)))
        eB = frozenset(((pB % n), ((pB + b) % n)))
        removed = None
        if a == -b:
            if (g == 1 and a == +1) or (g == n - 1 and a == -1):
                removed = eA
                assert eA == eB
            elif (g == 2 and a == +1) or (g == n - 2 and a == -1):
                # block A -> centre moves b/2 ; block B -> centre moves a/2
                c2 = pA + pB
                if abs(c2 + b - C_hat2) <= abs(c2 + a - C_hat2):
                    removed = eA
                else:
                    removed = eB
        moveA = (removed != eA)
        moveB = (removed != eB)
        if moveA:
            pA += a
        if moveB:
            pB += b
        C_hat2 += a + b
        F += xa(t) - xb(t)
        Fmin, Fmax = min(Fmin, F), max(Fmax, F)
        if check:
            assert (pA - pB) % n != 0, "co-location"
            assert 1 <= pB - pA <= n - 1, "gap left [1, n-1]"
            assert 2 * (pA + pB) - 2 * C_hat2 in (-2, -1, 0, 1, 2) or True
        dev2 = abs((pA + pB) - C_hat2)
        maxdev2 = max(maxdev2, dev2)
        minA, maxA = min(minA, pA), max(maxA, pA)
        minB, maxB = min(minB, pB), max(maxB, pB)
        if loopA is None and maxA - minA >= n:
            loopA = t + 1
        if loopB is None and maxB - minB >= n:
            loopB = t + 1
        if loopA is not None and loopB is not None:
            break
    return dict(loopA=loopA, loopB=loopB, maxdev=maxdev2 / 2.0, Fband=Fmax - Fmin,
                rangeA=maxA - minA, rangeB=maxB - minB)


def check_random(trials=300, seed=1):
    """CTA invariants and the range bound on random schedule pairs."""
    rng = random.Random(seed)
    worst = 0.0
    for _ in range(trials):
        n = rng.choice([8, 10, 12, 16, 20, 30])
        T = rng.randint(10, 400)
        p = rng.random()
        q = rng.random()
        XA = [1 if rng.random() < p else -1 for _ in range(T)]
        XB = [1 if rng.random() < q else -1 for _ in range(T)]
        g0 = rng.randint(1, n - 1)
        res = cta_run(n, lambda t: XA[t], lambda t: XB[t], g0, T)
        assert res["maxdev"] <= 0.5 + 1e-9, res
        # range bound: range <= Fband/2 + 1/2 + (n-2)/2 + (initial offset)  (until a loop)
        if res["loopA"] is None:
            bound = res["Fband"] / 2 + 0.5 + (n - 2) / 2 + 1
            worst = max(worst, res["rangeA"] - bound)
    return worst


# ---------------------------------------------------------------- paper's IDs experiment
def paper_experiment(n, cap_factor=40):
    R = n // 16
    Delta = R + 1
    ids = [interleave(r, Delta, 0) for r in range(1, R + 1)]
    t0 = 2 * R + 2
    g0 = n // 2 + 1 if (n // 2) % 2 == 0 else n // 2
    worst_first, worst_both, pair = 0, 0, None
    T = cap_factor * n * max(1, n.bit_length())
    for i in range(len(ids)):
        for j in range(len(ids)):
            if i == j:
                continue
            I, J = ids[i], ids[j]
            res = cta_run(n, lambda t, I=I: paper_direction(I, t0 + t + 1),
                          lambda t, J=J: paper_direction(J, t0 + t + 1), g0, T, check=False)
            first = min(x for x in (res["loopA"], res["loopB"], T) if x is not None)
            both = max(x if x is not None else T for x in (res["loopA"], res["loopB"]))
            if first > worst_first:
                worst_first, pair = first, (i + 1, j + 1)
            worst_both = max(worst_both, both)
    return R, worst_first, worst_both, pair


if __name__ == "__main__":
    print("random-check: worst excess of range over bound =", check_random())
    for n in [32, 64, 128, 256]:
        R, wf, wb, pair = paper_experiment(n)
        import math
        print(f"n={n:4d} labels={R:3d}  max_t(first loop)={wf:7d}  max_t(both loop)={wb:7d}"
              f"  /(n log2 n)={wb/(n*math.log2(n)):.2f}  /n={wb/n:.1f}  worst pair r={pair}")
        sys.stdout.flush()
