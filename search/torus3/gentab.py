"""Pattern table for the Lean proof of A2 at phi=2: the plane sets of the cycle, every
robot's occupancy pattern (colour or empty on the 12 slots), and the world moves
(offset, new colour) the scheduler can force (8 frames and 4 rotations, union)."""
from a2phi2 import *
def planeN(S, p):
    occ = {q: c for q, c in S}
    N = {}
    for o in SLOT:
        far = (abs(o[0]) == 2 or abs(o[1]) == 2)
        if far and occ.get((p[0]+o[0]//2, p[1]+o[1]//2)) is not None: N[o] = 'H'
        else: N[o] = occ.get((p[0]+o[0], p[1]+o[1]))
    return N
def pmoves(S, i, frames):
    p, col = S[i]
    Nw = planeN(S, p)
    views = {g: tuple(key(Nw[act(g, s)]) for s in SLOT) for g in frames}
    mn = min(views.values()); gs = [g for g in frames if views[g] == mn]
    vis = {s: Nw[act(gs[0], s)] for s in SLOT[:4] if Nw[act(gs[0], s)] not in (None, 'H')}
    m, nc = rule_offset(col, vis)
    return {(act(g, m), nc) for g in gs}
K = [((0,0),F),((0,1),F),((0,2),B)]
Kp = [((0,-1),F),((0,0),F),((0,1),B)]
def M(s): return [((s,0),L),((0,0),L),((0,1),B)]
def D(s,k): return [((s*k,0),L),((s*(k-1),0),F),((0,1),B)]
def A(s,j): return [((-s*j,0),L),((-s*(j+1),0),F),((0,1),B)]
def Pr(s): return [((s,0),L),((0,0),F)]
sets = [K] + [X for s in (1,-1) for X in [M(s), D(s,2), D(s,3), Pr(s)] + [A(s,j) for j in range(4)]] + [[((0,0),B)]]
tab = {}
def pat(S, p):
    occ = {q: c for q, c in S}
    return tuple(occ.get((p[0]+o[0], p[1]+o[1])) for o in SLOT)
def step(S):
    opts = []
    for i in range(len(S)):
        ms = pmoves(S, i, list(range(8))) | pmoves(S, i, [0,1,2,3])
        tab.setdefault((S[i][1], pat(S, S[i][0])), set()).update(ms)
        opts.append([((S[i][0][0]+m[0], S[i][0][1]+m[1]), c) for m, c in ms])
    return opts
for S in sets:
    o = step(S)
    print(S, '->', o)
def lc(c): return 'none' if c is None else 'some %d' % c
print(len(tab))
lines = []
for (own, pt), ms in sorted(tab.items(), key=str):
    lines.append(' ((%d, [%s]), [%s])' % (own, ', '.join(lc(c) for c in pt), ', '.join('((%d, %d), %d)' % (m[0], m[1], c) for m, c in sorted(ms))))
open('cmtab.lean.txt', 'w').write(' [' + ',\n  '.join(l.strip() for l in lines) + ']\n')
