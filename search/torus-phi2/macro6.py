"""Reachable macro automaton: states (dy, frame g) at an approach; for each
transition the landmark displacement and the band of the next lap, in the
absolute frame of the start (travel East, landmark in the band's top row)."""
import sys
from macro5 import EX, compose, inv, gmat
from macro2 import XAPP
from common import D4
start = (2, gmat(D4[0]))
frames = {gmat(g): g for g in D4}
seen = {start}; st = [start]; trans = []
while st:
    dy, gm = st.pop(); G = frames[gm]
    for (nd, Lc, _), (g, tri, vis) in EX[dy]:
        rel = lambda p: G((p[0] - XAPP, p[1] - dy))
        dL = rel(Lc)
        G2 = compose(G, inv(g)); d = G2((1, 0))
        band = sorted(set((rel(p)[1] - dL[1]) if d[1] == 0 else (rel(p)[0] - dL[0]) for p in tri))
        nxt = (nd, gmat(G2))
        trans.append(((dy, gm), nxt, dL, d, band))
        if nxt not in seen: seen.add(nxt); st.append(nxt)
print('reachable macro states', len(seen))
for t in trans:
    print('%s -> %s  L moves %s, next lap dir %s, band (rel. to new L) %s' % (t[0], t[1], t[2], t[3], t[4]))
