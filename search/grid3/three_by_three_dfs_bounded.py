"""Incremental exact search (see three_by_three_dfs.py): a branch continues the run from the
configuration where it met an unassigned view, instead of re-simulating from the start."""
import sys, time
sys.path.insert(0, 'search/grid2')
g = {}; exec(open('search/grid3/three_by_three_full.py').read().split("t0 = time.time(); tally")[0], g)
frozen = g['frozen']; classes = g['classes']
from model import actions, step
CAP = float(sys.argv[1]); only = sys.argv[2] if len(sys.argv) > 2 else None
class Timeout(Exception): pass
M = N = 3; C = 2; MAXT = int(sys.argv[3]) if len(sys.argv) > 3 else 30 * M * N + 200
def go(conf, vis, seen, t, table, deadline):
    while True:
        if time.time() > deadline: raise Timeout
        if t > MAXT: return None
        res = step(conf, table, M, N, C)
        if res[0] == 'NEW':
            v = res[1]
            for a in actions(v, C):
                table[v] = a
                r = go(conf, vis, seen, t, table, deadline)
                if r is not None: return r
            del table[v]
            return None
        nconf, en, u = res
        if not en:
            return dict(table) if len(vis) == M * N else None
        if nconf in seen: return None
        vis = vis | {(r, c) for r, c, _ in nconf}
        seen = seen | {nconf}
        conf = nconf; t += 1
sys.setrecursionlimit(100000)
tally = {}; t0 = time.time(); unsettled = []; found = None
items = list(classes.values())
if only:
    import ast; items = ast.literal_eval(open(only).read())
for k, init in enumerate(items):
    conf = tuple(sorted(tuple(x) for x in init))
    try:
        r = go(conf, {(a, b) for a, b, _ in conf}, {conf}, 0, dict(frozen), time.time() + CAP)
        res = 'FOUND' if r else 'NONE'
    except Timeout:
        res = 'TIMEOUT'; unsettled.append(init)
    tally[res] = tally.get(res, 0) + 1
    if res == 'FOUND': found = (init, r); print('FOUND', init, flush=True); break
    if k % 8 == 0: print(f'{k}/{len(items)} {tally} {time.time()-t0:.0f}s', flush=True)
print('done', tally, f'{time.time()-t0:.0f}s', flush=True)
if found: print('new views:', {v: a for v, a in found[1].items() if v not in frozen})
open('search/grid3/unsettled_bounded.txt', 'w').write(repr(unsettled))
print('unsettled', len(unsettled))
