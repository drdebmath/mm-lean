"""Exact search for a TWO-colour 3x3 extension (4 Nov 2026): for each start (one per symmetry class),
depth-first over the actions of the views the run meets, the 40 views of the large grids and strips
frozen.  The run is deterministic once the table is fixed, so a branch ends in OK (found), or in a
loop / a stop with unvisited nodes (backtrack).  Complete per start; a per-start time cap reports
the starts not settled."""
import sys, itertools, time
sys.path.insert(0, 'search/grid2')
g = {}; exec(open('search/grid3/three_by_three_full.py').read().split("t0 = time.time(); tally")[0], g)
simulate = g['simulate']; frozen = g['frozen']; classes = g['classes']
from model import actions
CAP = float(sys.argv[1]) if len(sys.argv) > 1 else 20.0
class Timeout(Exception): pass
def dfs(init, table, deadline, stats):
    if time.time() > deadline: raise Timeout
    stats[0] += 1
    st, info, used = simulate(init, table, 3, 3, 2)
    if st == 'OK': return dict(table)
    if st != 'NEW': return None
    v = info
    for a in actions(v, 2):
        table[v] = a
        r = dfs(init, table, deadline, stats)
        if r is not None: return r
    del table[v]
    return None
sys.setrecursionlimit(100000)
tally = {}; t0 = time.time(); found = None; unsettled = []
for k, init in enumerate(classes.values()):
    stats = [0]
    try:
        r = dfs(init, dict(frozen), time.time() + CAP, stats)
        res = 'FOUND' if r else 'NONE'
    except Timeout:
        res = 'TIMEOUT'; unsettled.append(init)
    tally[res] = tally.get(res, 0) + 1
    if res == 'FOUND':
        found = (init, r); print('FOUND', init, flush=True); break
    if k % 16 == 0: print(f'{k}/{len(classes)} {tally} {time.time()-t0:.0f}s', flush=True)
print('done', tally, f'{time.time()-t0:.0f}s', flush=True)
if found:
    print('new views:', {v: a for v, a in found[1].items() if v not in frozen})
else:
    print('unsettled starts:', unsettled[:20])
