"""Prints the Lean table `pats` of Theorems/GridPerpetualVTwo22.lean from vtwo22canon.TABLE."""
from vtwo22canon import TABLE, OFFS
CL = {1: 0, 2: 1, 3: 2}
OWN = {'F': 0, 'L': 1}
OC = {'F': '.robF', 'L': '.robL'}
lines = []
for key in sorted(TABLE, key=lambda k: (OWN[k[0]], CL[k[1]], k[2])):
    own, c, oc = key
    for (nm, cons, nc, mv) in TABLE[key]:
        ws = sorted(i for i, v in cons.items() if v == 'W')
        es = sorted(i for i, v in cons.items() if v == 'E')
        mvs = '.stay' if mv is None else '.step %d' % mv
        lines.append('  -- %s\n  ⟨%d, %d, %s, %s, %s, %d, %s⟩' % (
            nm, OWN[own], CL[c], OC[oc], ws, es, OWN[nc], mvs))
print('def pats : List Pat := [\n' + ',\n'.join(lines) + ']')
