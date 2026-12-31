"""Macro dynamics in absolute coordinates; enumerates adversary choice
sequences and prints landmark positions, travel directions and band lines."""
import sys
from macro3 import run
from macro2 import S0, XAPP
from common import D4, DIRS

def gmat(g):
    a = g((1, 0)); b = g((0, 1)); return (a, b)
def compose(f, g): return lambda p: f(g(p))
def inv(g):
    for h in D4:
        if all(h(g(p)) == p for p in [(1, 0), (0, 1)]): return h

EX = {}
for dy in [0, 2, -2, 4]:
    lst = []
    for cl, c, vis, t in run(dy):
        tri = [p for p in c if p != cl[3]]
        # recover the g used by classify
        d = cl[2]
        for g in D4:
            if g(d) != (1, 0): continue
            tri2 = [g(p) for p in tri]
            mx = min(x for x, _ in tri2); my = min(y for _, y in tri2)
            if sorted((x-mx, y-my) for x, y in tri2) == sorted(S0) and g(cl[3])[1] - my == cl[1]:
                key = (cl[1], cl[3], gmat(g))
                if key not in [k for k, _ in lst]: lst.append((key, (g, tri, vis)))
                break
    EX[dy] = lst

def describe(G, L, dy, depth, path):
    if depth == 0:
        print(' '.join(path)); return
    for (nd, Lc, _), (g, tri, vis) in EX[dy]:
        # canonical coords: L at (6,dy); absolute = L + G(p - (6,dy))
        rel = lambda p: G((p[0] - XAPP, p[1] - dy))
        L2 = (L[0] + rel(Lc)[0], L[1] + rel(Lc)[1])
        G2 = compose(G, inv(g))
        dabs = G2((1, 0))
        tri_abs = [(L[0] + rel(p)[0], L[1] + rel(p)[1]) for p in tri]
        lines = sorted(set(p[1] if dabs[1] == 0 else p[0] for p in tri_abs))
        name = {(1,0):'E',(0,1):'N',(-1,0):'W',(0,-1):'S'}[dabs]
        describe(G2, L2, nd, depth - 1, path + ['[L%s %s%s %s]' % (L2, name, 'rows' if dabs[1]==0 else 'cols', lines)])

describe(D4[0], (0, 0), 0, int(sys.argv[3]) if len(sys.argv) > 3 else 6, [])
