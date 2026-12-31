"""Exhaustive search for a TWO-colour 3x3 extension of the grid algorithm (4 Nov 2026).
Frozen: the 40 views the large grids and the strips use.  One start per symmetry class of the
square (the table is on canonical views, so symmetric starts behave alike); each start is searched
to completion (UNSAT or FOUND).  Progress is printed."""
import sys, itertools, time
sys.path.insert(0, 'search/grid2')
g = {}; exec(open('search/grid3/extend_strips.py').read().split('# 3 x 3:')[0], g)
simulate = g['simulate']; frozen = dict(g['frozen']); table = g['found'][1]; strip = g['found'][0]
used = set()
for m in range(3, 31):
    st, info, u = simulate(strip, table, m, 2, 2); assert st == 'OK'; used |= u
for v in used: frozen.setdefault(v, table[v])
g['frozen'].clear(); g['frozen'].update(frozen)
syms = [lambda r, c: (r, c), lambda r, c: (c, 2 - r), lambda r, c: (2 - r, 2 - c), lambda r, c: (2 - c, r),
        lambda r, c: (r, 2 - c), lambda r, c: (2 - r, c), lambda r, c: (c, r), lambda r, c: (2 - c, 2 - r)]
def canon(init):
    return min(tuple(sorted((*f(r, c), col) for r, c, col in init)) for f in syms)
cells = [(a, b) for a in range(3) for b in range(3)]
classes = {}
for pos in itertools.combinations_with_replacement(cells, 3):
    for cols in itertools.product([0, 1], repeat=3):
        init = [(p[0], p[1], c) for p, c in zip(pos, cols)]
        classes.setdefault(canon(init), init)
print('frozen', len(frozen), 'start classes', len(classes), flush=True)
t0 = time.time(); tally = {}; found = None
for k, init in enumerate(classes.values()):
    r = g['search'](init, [(3, 3)], maxit=10 ** 9)
    tally[r[0]] = tally.get(r[0], 0) + 1
    if r[0] == 'FOUND':
        found = (init, r[1]); print('FOUND', init, flush=True); break
    if k % 10 == 0: print(f'{k}/{len(classes)} {tally} {time.time()-t0:.0f}s', flush=True)
print('done', tally, f'{time.time()-t0:.0f}s', 'found' if found else 'no two-colour 3x3 extension', flush=True)
if found:
    print({v: a for v, a in found[1].items() if v not in frozen})
