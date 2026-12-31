# Exact pieces of the window |x| = lam * rho^g, lam in [1, rho], both sides.  On each piece, for each
# fault F, the witness j (first reliable visitor), its leg, and for each reliable robot i the leg it is
# on at the witness time tau.  All are affine in lam, so the ratio's sup on a piece is at an endpoint;
# it is evaluated with the piece's own formulas (one-sided limits).
from fractions import Fraction as Fr
from cases import L, visit, rho
def leg_at(k, T):
    for idx, (t, p, p2, gp, l) in enumerate(L[k]):
        if t <= T <= t + abs(p2 - p): return idx
def sig(sigma, lam):
    x = sigma * lam; out = []
    V = [visit(k, x) for k in range(3)]
    for F in (None, 0, 1, 2):
        rel = [k for k in range(3) if k != F]
        j = min(rel, key=lambda k: V[k][0])
        # the leg of j that visits x first
        vl = next(idx for idx, (t, p, p2, gp, l) in enumerate(L[j]) if min(p, p2) <= x <= max(p, p2))
        tau = V[j][0]
        out.append((F, j, vl, tuple((k, leg_at(k, tau)) for k in rel)))
    return tuple(out)
def ratio_piece(sigma, piece, lam):
    x = sigma * lam; best = 0
    for F, j, vl, legs in piece:
        t, p, p2, gp, l = L[j][vl]; tau = t + abs(x - p)
        for k, li in legs:
            t2, q1, q2, _, _ = L[k][li]
            pos = q1 + (tau - t2) * (1 if q2 > q1 else -1)
            best = max(best, (tau + abs(pos - x)) / lam)
    return best
for sigma, name in ((1, "same"), (-1, "opposite")):
    N = 2000
    grid = [1 + (rho - 1) * Fr(k, N) for k in range(N + 1)]
    sigs = [sig(sigma, l) for l in grid]
    # breakpoints by bisection between grid points with different signatures
    bps = [Fr(1)]
    for k in range(N):
        if sigs[k] != sigs[k+1]:
            lo, hi = grid[k], grid[k+1]
            for _ in range(60):
                mid = (lo + hi) / 2
                if sig(sigma, mid) == sigs[k]: lo = mid
                else: hi = mid
            bps.append(hi)
    bps.append(rho)
    print(f"== {name} side: {len(bps)-1} pieces")
    for a_, b_ in zip(bps, bps[1:]):
        mid = (a_ + b_) / 2; piece = sig(sigma, mid)
        R = max(ratio_piece(sigma, piece, a_), ratio_piece(sigma, piece, b_))
        desc = "; ".join(f"F={F}: j={j} leg{L[j][vl][3:]} rel " + ",".join(f"{k}:{L[k][li][3:]}" for k, li in legs)
                         for F, j, vl, legs in piece)
        print(f"[{float(a_):.6f}, {float(b_):.6f}] max ratio {float(R):.6f} :: {desc}")
