"""Lazy SAT search (counterexample-guided) for deterministic terminating grid-exploration algorithms:
k robots, C colours, FSYNC, phi = 1, no chirality, towers allowed, a fixed initial configuration placed at
the NW corner, one rule table that must work on every grid in a list.

Variables A[v,a]: the table maps canonical view v to action a (exactly one per view, created lazily).  A model
is simulated on each grid (the execution is unique: actions are deterministic).  If a run fails (loop, stop
with unvisited nodes, or too long) we add the clause  OR_{v used} not A[v, T(v)]  : every table that agrees on
the views used in that run fails in the same way.  UNSAT means: no deterministic algorithm explores all the
listed grids from this initial configuration.

usage: python cegar.py C 'r,c,col;r,c,col;...' grids [--maxit N] [--verify H]
   grids e.g. 3x3,3x4,4x3,4x4,4x5,5x4,5x5
"""
import sys, time, itertools
from pysat.solvers import Cadical153
from model import actions, simulate

def main():
    C = int(sys.argv[1])
    init = [tuple(int(x) for x in t.split(',')) for t in sys.argv[2].split(';')]
    grids = [tuple(int(x) for x in g.split('x')) for g in sys.argv[3].split(',')]
    maxit = 10 ** 9; verify = 0
    if '--maxit' in sys.argv: maxit = int(sys.argv[sys.argv.index('--maxit') + 1])
    if '--verify' in sys.argv: verify = int(sys.argv[sys.argv.index('--verify') + 1])
    res = search(C, init, grids, maxit, verify)
    print(res[0], res[1:] if res[0] != 'FOUND' else '')
    if res[0] == 'FOUND':
        for v, a in sorted(res[1].items()): print(v, '->', a)

def search(C, init, grids, maxit=10 ** 9, verify=0, log=True):
    S = Cadical153()
    var = {}; acts = {}
    def addview(v):
        acts[v] = actions(v, C)
        ids = []
        for a in acts[v]:
            var[(v, a)] = len(var) + 1; ids.append(var[(v, a)])
        S.add_clause(ids)
        for x, y in itertools.combinations(ids, 2): S.add_clause([-x, -y])
    # sanity: all initial positions inside every grid
    t0 = time.time(); it = 0; ncl = 0
    order = list(grids)
    while it < maxit:
        it += 1
        if not S.solve():
            return ('UNSAT', it, len(acts), ncl, time.time() - t0)
        mod = set(l for l in S.get_model() if l > 0)
        table = {v: next(a for a in acts[v] if var[(v, a)] in mod) for v in acts}
        bad = None
        for gi, (m, n) in enumerate(order):
            if any(not (0 <= r < m and 0 <= c < n) for r, c, _ in init):
                continue
            st, info, used = simulate(init, table, m, n, C)
            if st == 'NEW':
                addview(info); bad = 'new'; break
            if st != 'OK':
                S.add_clause([-var[(v, table[v])] for v in used]); ncl += 1
                bad = (st, m, n)
                if gi > 0:                 # move the failing grid to the front (cheaper next time)
                    order.insert(0, order.pop(gi))
                break
        if bad is None:
            if verify:
                fails = []
                for m in range(2, verify + 1):
                    for n in range(2, verify + 1):
                        if any(not (0 <= r < m and 0 <= c < n) for r, c, _ in init): continue
                        if (m, n) in order: continue
                        st, info, used = simulate(init, table, m, n, C)
                        if st == 'NEW':
                            addview(info); fails.append('new'); break
                        if st != 'OK':
                            S.add_clause([-var[(v, table[v])] for v in used]); ncl += 1
                            order.append((m, n)); fails.append((m, n)); break
                    if fails: break
                if fails:
                    continue
            return ('FOUND', table, it, time.time() - t0)
        if log and it % 2000 == 0:
            print(f'it {it} views {len(acts)} clauses {ncl} t {time.time()-t0:.0f}s last {bad}', flush=True)
    return ('MAXIT', it, len(acts), ncl, time.time() - t0)

if __name__ == '__main__':
    main()
