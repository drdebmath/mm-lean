"""Search an extension of alg32 (3 robots, 2 colours) for the grids of width 2 and 3x3:
views used on the big grids keep their alg32 action; other views are free (lazy SAT).
Each small grid may use its own start (the algorithm designates the start per grid); we try
one start shape per family: the start must be inside the grid."""
import sys, itertools, time
sys.path.insert(0, 'search/grid2')
from pysat.solvers import Cadical153
from model import actions, simulate
from alg32 import Alg
C = 2
# views used by alg32 on big grids (frozen)
frozen = {}
for m in range(4, 13):
    for n in range(3, 13):
        st, info, used = simulate([(0,0,1),(2,0,0),(3,0,1)], Alg(), m, n, C)
        assert st == 'OK', (m, n, st)
        for v in used: frozen[v] = Alg().get(v)
print('frozen views', len(frozen))
def search(init, grids, maxit=20000):
    S = Cadical153(); var = {}; acts = {}
    def addview(v):
        acts[v] = [frozen[v]] if v in frozen else actions(v, C)
        ids = []
        for a in acts[v]:
            var[(v, a)] = len(var) + 1; ids.append(var[(v, a)])
        S.add_clause(ids)
        for x, y in itertools.combinations(ids, 2): S.add_clause([-x, -y])
    it = 0
    while it < maxit:
        it += 1
        if not S.solve(): return 'UNSAT', it
        mod = set(l for l in S.get_model() if l > 0)
        table = {v: next(a for a in acts[v] if var[(v, a)] in mod) for v in acts}
        class T(dict):
            def get(self, v, d=None):
                if v in table: return table[v]
                return None
        bad = None
        for (m, n) in grids:
            st, info, used = simulate(init, table, m, n, C)
            if st == 'NEW': addview(info); bad = 1; break
            if st != 'OK':
                lits = [-var[(v, table[v])] for v in used if v not in frozen]
                if not lits: return 'UNSAT-frozen', (m, n, st)
                S.add_clause(lits); bad = 1; break
        if bad is None: return 'FOUND', table
    return 'MAXIT', it
t0 = time.time()
# width-2 strips: m x 2 with m >= 3 (transpose of 2 x m); starts in the first two rows
grids = [(m, 2) for m in range(3, 9)]
cells = [(r, c) for r in range(3) for c in range(2)]
found = None
for pos in itertools.combinations_with_replacement(cells, 3):
    for cols in itertools.product([0, 1], repeat=3):
        init = [(p[0], p[1], col) for p, col in zip(pos, cols)]
        r = search(init, grids, maxit=3000)
        if r[0] == 'FOUND':
            found = (init, r[1]); break
    if found or time.time() - t0 > 400: break
print('strips:', 'FOUND' if found else 'none', found[0] if found else '', f'{time.time()-t0:.0f}s')
if found:
    init, table = found
    print('check up to 2 x 30:', all(simulate(init, table, m, 2, C)[0] == 'OK' for m in range(3, 31)))
    print('new views', len([v for v in table if v not in frozen]))

# 3 x 3: freeze the strip extension too, and search a start
for v, a in table.items(): frozen[v] = a
cells3 = [(r, c) for r in range(3) for c in range(3)]
found3 = None; t1 = time.time()
for pos in itertools.combinations_with_replacement(cells3, 3):
    for cols in itertools.product([0, 1], repeat=3):
        init3 = [(p[0], p[1], col) for p, col in zip(pos, cols)]
        r = search(init3, [(3, 3)], maxit=2000)
        if r[0] == 'FOUND':
            found3 = (init3, r[1]); break
    if found3 or time.time() - t1 > 300: break
print('3x3:', 'FOUND' if found3 else 'none', found3[0] if found3 else '', f'{time.time()-t1:.0f}s')
if found3:
    full = dict(frozen); full.update(found3[1])
    big_ok = all(simulate([(0,0,1),(2,0,0),(3,0,1)], full, m, n, C)[0]=='OK' for m in range(4,16) for n in range(3,16))
    strip_ok = all(simulate(init, full, m, 2, C)[0]=='OK' for m in range(3,31))
    print('combined table: big grids ok', big_ok, '| strips ok', strip_ok, '| 3x3 ok', simulate(found3[0], full, 3, 3, C)[0])
    print('views total', len(full))
    import json
    json.dump({'strip_start': init, 'start3': found3[0], 'table': [[list(v), list(a)] for v, a in full.items()]},
              open('(temporary folder)','w'), default=list)
