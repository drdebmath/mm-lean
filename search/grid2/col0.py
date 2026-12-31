"""Complete the 2-colour main phase (main2.py) with a start: search over initial configurations of 3 robots in
the NW a x b box (colours W/K, towers allowed) and over the actions of every view NOT used by the main phase,
by the lazy SAT loop of cegar.py.  Views used by the main phase keep their main2 actions (unit clauses).

usage: python col0.py a b maxit grids verifyH"""
import sys, itertools, time
from pysat.solvers import Cadical153
from model import actions, simulate
from main2 import rule, Table, W, K

C = 2
MINS = 4
def main_views(H=12):
    U = set()
    START = [(0, 0, W), (0, 1, W), (1, 1, K)]
    for m in range(3, H + 1):
        for n in range(2, H + 1):
            st, info, used = simulate(START, Table(rule), m, n, C)
            U |= used
    return {v: rule(v) for v in U}

def search(init, grids, fixed, maxit, verify):
    S = Cadical153(); var = {}; acts = {}
    def addview(v):
        acts[v] = actions(v, C); ids = []
        for a in acts[v]:
            var[(v, a)] = len(var) + 1; ids.append(var[(v, a)])
        S.add_clause(ids)
        for x, y in itertools.combinations(ids, 2): S.add_clause([-x, -y])
        if v in fixed: S.add_clause([var[(v, fixed[v])]])
    order = list(grids); it = 0
    while it < maxit:
        it += 1
        if not S.solve(): return ('UNSAT', it)
        mod = set(l for l in S.get_model() if l > 0)
        table = {v: next(a for a in acts[v] if var[(v, a)] in mod) for v in acts}
        bad = None
        allg = order + ([(m, n) for m in range(MINS, verify + 1) for n in range(MINS, verify + 1) if (m, n) not in order])
        for gi, (m, n) in enumerate(allg):
            if any(not (0 <= r < m and 0 <= c < n) for r, c, _ in init): continue
            st, info, used = simulate(init, table, m, n, C)
            if st == 'NEW': addview(info); bad = 'new'; break
            if st != 'OK':
                S.add_clause([-var[(v, table[v])] for v in used]); bad = (st, m, n)
                if gi >= len(order): order.append((m, n))
                break
        if bad is None: return ('FOUND', it, table)
    return ('MAXIT', it)

if __name__ == '__main__':
    a, b, maxit = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    grids = [tuple(int(x) for x in g.split('x')) for g in sys.argv[4].split(',')]
    verify = int(sys.argv[5])
    fixed = main_views()
    print('main-phase views fixed:', len(fixed), flush=True)
    cells = [(r, c) for r in range(a) for c in range(b)]
    seen = set(); t0 = time.time()
    for ps in itertools.combinations_with_replacement(cells, 3):
        for cols in itertools.product(range(C), repeat=3):
            init = tuple(sorted((p[0], p[1], k) for p, k in zip(ps, cols)))
            if init in seen: continue
            seen.add(init)
            res = search(list(init), grids, fixed, maxit, verify)
            if res[0] != 'UNSAT' or True:
                print(init, res[0], res[1], f'{time.time()-t0:.0f}s', flush=True)
            if res[0] == 'FOUND':
                tab = res[2]
                print('EXTRA RULES:')
                for v, act in sorted(tab.items()):
                    if v not in fixed: print('  ', v, '->', act)
                sys.exit(0)
