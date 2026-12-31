import sys, itertools, time
sys.path.insert(0, 'search/grid2')
from pysat.solvers import Cadical153
from model import actions, simulate, NONE_KEY
from alg32 import Alg
BIG=[(0,0,1),(2,0,0),(3,0,1)]
def pad(v):
    return tuple(x if (x == NONE_KEY or not isinstance(x, tuple)) else x + (0,) for x in v)
frozen = {}
for m in range(4, 13):
    for n in range(3, 13):
        st, info, used = simulate(BIG, Alg(), m, n, 2); assert st=='OK'
        for v in used: frozen[pad(v)] = Alg().get(v)
C = 3
print('big ok under C=3:', all(simulate(BIG, frozen, m, n, C)[0]=='OK' for m in range(4,13) for n in range(3,13)))
def search(init, grids, maxit=3000):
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
        if not S.solve(): return ('UNSAT',)
        mod = set(l for l in S.get_model() if l > 0)
        table = {v: next(a for a in acts[v] if var[(v, a)] in mod) for v in acts}
        bad = None
        for (m, n) in grids:
            st, info, used = simulate(init, table, m, n, C)
            if st == 'NEW': addview(info); bad = 1; break
            if st != 'OK':
                lits = [-var[(v, table[v])] for v in used if v not in frozen]
                if not lits: return ('UNSAT-frozen',)
                S.add_clause(lits); bad = 1; break
        if bad is None: return ('FOUND', table)
    return ('MAXIT',)
strip=[(0,0,0),(0,0,1),(0,1,0)]
# the two-colour strip extension, padded
src=open('search/grid3/extend_strips.py').read().split("# 3 x 3:")[0]
g={}; exec(src, g)
for v,a in g['found'][1].items(): frozen.setdefault(pad(v), a)
print('strips ok under C=3:', all(simulate(strip, frozen, m, 2, C)[0]=='OK' for m in range(3,31)))
cells=[(a,b) for a in range(3) for b in range(3)]
t1=time.time(); found=None
for pos in itertools.combinations_with_replacement(cells,3):
    for cols in itertools.product([0,1,2],repeat=3):
        if 2 not in cols: continue
        init=[(p[0],p[1],col) for p,col in zip(pos,cols)]
        rr=search(init,[(3,3)],maxit=2000)
        if rr[0]=='FOUND': found=(init,rr[1]); break
    if found or time.time()-t1>300: break
print('3x3 with a third colour:', found[0] if found else None, f'{time.time()-t1:.0f}s')
if found:
    full=dict(frozen); full.update(found[1])
    print('big', all(simulate(BIG, full, m, n, C)[0]=='OK' for m in range(4,16) for n in range(3,16)),
          '| strips', all(simulate(strip, full, m, 2, C)[0]=='OK' for m in range(3,31)),
          '| 3x3', simulate(found[0], full, 3, 3, C)[0], '| views', len(full))

if found:
    import json
    json.dump({'big_start':BIG,'strip_start':strip,'start3':found[0],'C':3,
               'table':[[list(map(list if False else (lambda x:x), v)), list(a)] for v,a in full.items()]},
              open('search/grid3/table_three_robots_three_colours.json','w'), default=list)
    print('saved')
