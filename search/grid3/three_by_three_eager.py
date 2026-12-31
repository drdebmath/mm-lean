"""Eager SAT encoding (4 Nov 2026): a two-colour 3x3 extension of the grid algorithm, the 40 views of
the large grids and strips frozen, runs of at most T rounds.  All 1140 configurations of three robots
with two colours on 3x3 are enumerated; for each, the canonical views of its robots (model.py) and,
for every combination of actions of its distinct views, the successor (model.step).  Variables: A[v,a]
(the table, exactly one action per non-frozen view), R[t,c] (the run is in configuration c at round t,
exactly one per round).  Constraints: the start at round 0; transitions; every node visited by round
T; the configuration at round T is terminal (no robot enabled).  One SAT instance per start class."""
import sys, itertools, time, ast
sys.path.insert(0, 'search/grid2')
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from model import actions, step, occ, view_of
g = {}; exec(open('search/grid3/three_by_three_full.py').read().split("t0 = time.time(); tally")[0], g)
frozen = g['frozen']
M = N = 3; C = 2
T = int(sys.argv[1]); starts = ast.literal_eval(open(sys.argv[2]).read())
cells = [(r, c) for r in range(M) for c in range(N)]
confs = sorted({tuple(sorted(x)) for x in itertools.combinations_with_replacement(
    [(r, c, k) for r, c in cells for k in range(C)], 3)})
cid = {c: i for i, c in enumerate(confs)}
# per configuration: distinct views and the successor for every action combination
info = []
allviews = set()
for conf in confs:
    Mo = occ(conf, C)
    vs = []
    for r, c, k in conf:
        v, fr = view_of(Mo, r, c, k, M, N, C)
        if v not in vs: vs.append(v)
    allviews.update(vs)
    opts = [[frozen[v]] if v in frozen else actions(v, C) for v in vs]
    trans = []
    for combo in itertools.product(*opts):
        table = dict(zip(vs, combo))
        nconf, en, _ = step(conf, table, M, N, C)
        trans.append((combo, cid[nconf], en))
    info.append((vs, trans))
free = sorted(v for v in allviews if v not in frozen)
print('confs', len(confs), 'free views', len(free), 'transitions', sum(len(t) for _, t in info), flush=True)
def solve(init):
    S = Cadical153(); nv = [0]
    def new(): nv[0] += 1; return nv[0]
    A = {}
    for v in free:
        ids = []
        for a in actions(v, C):
            A[(v, a)] = new(); ids.append(A[(v, a)])
        S.add_clause(ids)
        for x, y in itertools.combinations(ids, 2): S.add_clause([-x, -y])
    def lit(v, a):
        if v in frozen: return None if frozen[v] == a else False
        return A[(v, a)]
    R = [[new() for _ in confs] for _ in range(T + 1)]
    S.add_clause([R[0][cid[tuple(sorted(init))]]])
    for t in range(T + 1):   # at most one configuration per round
        enc = CardEnc.atmost(lits=R[t], bound=1, top_id=nv[0], encoding=EncType.seqcounter)
        nv[0] = max(nv[0], enc.nv)
        for cl in enc.clauses: S.add_clause(cl)
    for t in range(T):
        for ci, (vs, trans) in enumerate(info):
            for combo, nci, en in trans:
                cl = [-R[t][ci], R[t + 1][nci]]; ok = True
                for v, a in zip(vs, combo):
                    l = lit(v, a)
                    if l is False: ok = False; break
                    if l is not None: cl.append(-l)
                if ok: S.add_clause(cl)
    # terminal at round T: the transition of the configuration is not enabled
    for ci, (vs, trans) in enumerate(info):
        for combo, nci, en in trans:
            if en:
                cl = [-R[T][ci]]; ok = True
                for v, a in zip(vs, combo):
                    l = lit(v, a)
                    if l is False: ok = False; break
                    if l is not None: cl.append(-l)
                if ok: S.add_clause(cl)
    # every node visited
    for cell in cells:
        S.add_clause([R[t][ci] for t in range(T + 1) for ci, conf in enumerate(confs)
                      if any((r, c) == cell for r, c, _ in conf)])
    ok = S.solve()
    if not ok: return None
    mod = set(l for l in S.get_model() if l > 0)
    return {v: a for (v, a), x in A.items() if x in mod}
t0 = time.time(); tally = {}
for k, init in enumerate(starts):
    r = solve(init)
    res = 'SAT' if r is not None else 'UNSAT'
    tally[res] = tally.get(res, 0) + 1
    if r is not None:
        table = dict(frozen); table.update(r)
        from model import simulate
        st, inf, used = simulate(init, table, 3, 3, 2)
        print('FOUND', init, 'check', st, flush=True)
        import json
        json.dump({'start3': [list(x) for x in init],
                   'views3': [[list(v), list(table[v])] for v in sorted(used) if v not in frozen]},
                  open('search/grid3/two_colour_3x3.json', 'w'), default=list)
        print('3x3 run uses', len(used), 'views,', len([v for v in used if v not in frozen]), 'new', flush=True)
        break
    print(k, res, f'{time.time()-t0:.0f}s', flush=True)
print('done', tally, f'{time.time()-t0:.0f}s')
