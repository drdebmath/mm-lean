"""Pattern table for the Lean proof of c121 (3 robots, 2 colours, chirality) at phi=2:
the plane sets of its cycle, every robot's coloured occupancy pattern on the 12 slots, and the
world moves (offset, new colour) the scheduler can force under the four rotations.
Colours: A=0, B=1 (colours 1, 2 of search/torus/chiral_found.log).  Writes cmtab121.lean.txt."""
import sys
import chiral2 as Ch
import a2phi2 as M
rules, _ = Ch.ALG['c121']
M.A2[:] = Ch.parse(rules); M.RULE_FRAMES[:] = [0, 1, 2, 3]
A, B = 0, 1
FR = [0, 1, 2, 3]
def planeN(S, p):
    occ = {q: c for q, c in S}
    N = {}
    for o in M.SLOT:
        far = (abs(o[0]) == 2 or abs(o[1]) == 2)
        if far and occ.get((p[0]+o[0]//2, p[1]+o[1]//2)) is not None: N[o] = 'H'
        else: N[o] = occ.get((p[0]+o[0], p[1]+o[1]))
    return N
def pmoves(S, i):
    p, col = S[i]
    Nw = planeN(S, p)
    views = {g: tuple(M.key(Nw[M.act(g, s)]) for s in M.SLOT) for g in FR}
    mn = min(views.values()); gs = [g for g in FR if views[g] == mn]
    vis = {s: Nw[M.act(gs[0], s)] for s in M.SLOT[:4] if Nw[M.act(gs[0], s)] not in (None, 'H')}
    m, nc = M.rule_offset(col, vis)
    return {(M.act(g, m), nc) for g in gs}
K  = [((0,0),A),((0,1),B),((0,2),B)]
T1 = [((-1,0),A),((-1,1),A),((0,2),A)]
T2 = [((-1,2),A),((-1,-1),A),((0,2),B)]
def V(k):  return [((-1,k),A),((0,k),B),((-1,-1),B)]
def Va(j): return [((-1,-1-j),A),((0,-1-j),B),((-1,-1),B)]
def H(k):  return [((-k,-2),A),((-k,-1),B),((0,-1),B)]
def Ha(j): return [((j,-2),A),((j,-1),B),((0,-1),B)]
E1 = [((0,-2),A),((0,-1),A),((1,-2),B)]
E2 = [((0,0),A),((1,-2),A),((1,-1),B)]
Kp = [((x, y-2), c) for (x, y), c in K]
PV = [((0,0),A),((1,0),B)]   # the pair of the vertical travel (horizontal pair, goes north)
PH = [((0,0),A),((0,1),B)]   # the pair of the horizontal travel (vertical pair, goes west)
Bo = [((0,0),B)]
chain = [(K,T1),(T1,T2),(T2,V(3)),(Va(3),Va(2)),(Va(2),Va(1)),(Va(1),H(2)),(H(2),H(3)),
         (Ha(3),Ha(2)),(Ha(2),Ha(1)),(Ha(1),E1),(E1,E2),(E2,Kp)]
tab = {}
def pat(S, p):
    occ = {q: c for q, c in S}
    return tuple(occ.get((p[0]+o[0], p[1]+o[1])) for o in M.SLOT)
def step(S):
    opts = []
    for i in range(len(S)):
        ms = pmoves(S, i)
        tab.setdefault((S[i][1], pat(S, S[i][0])), set()).update(ms)
        opts.append([((S[i][0][0]+m[0], S[i][0][1]+m[1]), c) for m, c in ms])
    return opts
ok = True
for S, T in chain:
    o = step(S)
    succ = [x[0] for x in o] if all(len(x) == 1 for x in o) else None
    good = succ is not None and sorted(succ) == sorted(T)
    ok &= good
    print(good, S, '->', o)
for S in (PV, PH, Bo):
    print(S, step(S))
print('chain ok', ok)
def lc(c): return 'none' if c is None else 'some %d' % c
print(len(tab), 'patterns')
lines = []
for (own, pt), ms in sorted(tab.items(), key=str):
    lines.append('((%d, [%s]), [%s])' % (own, ', '.join(lc(c) for c in pt), ', '.join('((%d, %d), %d)' % (m[0], m[1], c) for m, c in sorted(ms))))
open('cmtab121.lean.txt', 'w').write(' [' + ',\n  '.join(lines) + ']\n')
