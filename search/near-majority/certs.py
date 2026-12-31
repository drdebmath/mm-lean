# Exact certificates for the window |x| = lam rho^g (group C of proof/near-majority-line-crash.md).
# For each side (sigma = +1: x on the side of e_g; -1: opposite), piece [lo, hi] and fault F
# (None or a robot 0..2, robots relative to the window: robot k owns the stages g+k+3Z), a witness leg
# of a reliable robot passing x, tau = alpha + beta*lam, and for every reliable robot its leg at tau.
# Every condition is affine in lam, so it is checked at lo and hi exactly.
from fractions import Fraction as Fr
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import cases
from cases import L, rho
R = Fr(7438, 1000)
def legdata(k, idx):
    t, p, p2, gp, l = L[k][idx]
    d = 1 if p2 > p else -1
    return dict(k=k, gp=gp, l=l, t=t, p=p, p2=p2, len=abs(p2 - p), dir=d)
def find_leg(k, gp, l):
    for idx, e in enumerate(L[k]):
        if e[3] == gp and e[4] == l: return legdata(k, idx)
# the signatures from pieces.py, by side, as (F, witness (k, gp, l), {k: (gp, l)})
PIECES = {
 1: [  # same side
   (Fr(1), None, {None: ((2,-1,2), {0:(0,0),1:(1,0),2:(-1,2)}), 0: ((2,-1,2), {1:(1,0),2:(-1,2)}),
                  1: ((2,-1,2), {0:(0,0),2:(-1,2)}), 2: ((1,1,0), {0:(0,2),1:(1,0)})}),
   (None, rho, {None: ((2,-1,2), {0:(0,1),1:(1,0),2:(-1,2)}), 0: ((2,-1,2), {1:(1,0),2:(-1,2)}),
                1: ((2,-1,2), {0:(0,1),2:(-1,2)}), 2: ((1,1,0), {0:(0,2),1:(1,0)})}),
 ],
 -1: [  # opposite side
   (Fr(1), None, {None: ((1,-2,2), {0:(0,0),1:(-2,2),2:(-1,1)}), 0: ((1,-2,2), {1:(-2,2),2:(-1,1)}),
                  1: ((0,0,0), {0:(0,0),2:(-1,2)}), 2: ((1,-2,2), {0:(0,0),1:(-2,2)})}),
   (None, None, {None: ((1,-2,2), {0:(0,0),1:(-2,2),2:(-1,2)}), 0: ((1,-2,2), {1:(-2,2),2:(-1,2)}),
                 1: ((0,0,0), {0:(0,0),2:(-1,2)}), 2: ((1,-2,2), {0:(0,0),1:(-2,2)})}),
   (None, rho, {None: ((1,-2,2), {0:(0,0),1:(-2,2),2:(-1,2)}), 0: ((1,-2,2), {1:(-2,2),2:(-1,2)}),
                1: ((0,0,2), {0:(0,2),2:(2,0)}), 2: ((1,-2,2), {0:(0,0),1:(-2,2)})}),
 ]}
def tau_of(sigma, wit):
    W = find_leg(*wit)
    # tau = t + dir*(sigma*lam - p) = (t - dir*p) + dir*sigma*lam
    return W['t'] - W['dir']*W['p'], W['dir']*sigma, W
def conds(sigma, F, wit, legs):
    """affine conditions c0 + c1*lam >= 0"""
    al, be, W = tau_of(sigma, wit)
    out = []
    # witness: x on the leg (between p and p2), tau in the leg's time window follows
    lo_p, hi_p = min(W['p'], W['p2']), max(W['p'], W['p2'])
    out.append(("wit_lo", -lo_p, sigma)); out.append(("wit_hi", hi_p, -sigma))
    for k, (gp, l) in legs.items():
        D = find_leg(k, gp, l)
        out.append((f"r{k}_start", al - D['t'], be)); out.append((f"r{k}_end", D['t'] + D['len'] - al, -be))
        # pos = p + dir (tau - t); bound tau + |pos - sigma lam| <= R lam, both signs of the abs
        pc0 = D['p'] + D['dir']*(al - D['t']); pc1 = D['dir']*be
        for sg in (1, -1):
            # R lam - tau - sg*(pos - sigma lam) >= 0
            c0 = -al - sg*pc0; c1 = R - be - sg*(pc1 - sigma)
            out.append((f"r{k}_bound{'+' if sg>0 else '-'}", c0, c1))
    return out
def solve_bp(sigma, A, B):
    """exact breakpoint between pieces A and B: a root of a condition of A or B in (1, rho)"""
    roots = set()
    for P in (A, B):
        for F, (wit, legs) in P[2].items():
            for name, c0, c1 in conds(sigma, F, wit, legs):
                if c1 != 0:
                    z = -c0 / c1
                    if 1 < z < rho: roots.add(z)
    def ok(P, lo, hi):
        return all(c0 + c1*lo >= 0 and c0 + c1*hi >= 0 for F, (w, lg) in P[2].items()
                   for _, c0, c1 in conds(sigma, F, w, lg))
    good = [z for z in sorted(roots) if ok(A, A[0], z) and ok(B, z, B[1] if B[1] is not None else rho)]
    return good
NUMBP = {1: [1.000620], -1: [1.595406, 1.7]}
def roots_near(sigma, A, B, approx):
    roots = set()
    for P in (A, B):
        for F, (wit, legs) in P[2].items():
            for name, c0, c1 in conds(sigma, F, wit, legs):
                if c1 != 0:
                    z = -c0 / c1
                    if abs(float(z) - approx) < 1e-4: roots.add(z)
    return sorted(roots)
result = {}
for sigma, plist in PIECES.items():
    plist = [list(p) for p in plist]
    for i, approx in enumerate(NUMBP[sigma]):
        rs = roots_near(sigma, plist[i], plist[i+1], approx)
        print("candidates", sigma, i, rs)
        plist[i][1] = rs[0]; plist[i+1][0] = rs[0]
    plist[-1][1] = rho
    result[sigma] = plist
    for lo, hi, sigs in plist:
        for F, (wit, legs) in sigs.items():
            for name, c0, c1 in conds(sigma, F, wit, legs):
                assert c0 + c1*lo >= 0 and c0 + c1*hi >= 0, (sigma, lo, hi, F, name, float(c0+c1*lo), float(c0+c1*hi))
        print(sigma, "piece", lo, hi, float(lo), float(hi), "OK")
