"""Verify the two-colour table (4 Nov 2026): the 40 frozen views, the 3 strip views used and the 18
new 3x3 views; the start chosen per grid; every grid from 2x3 to 20x20, both orientations."""
import sys, json
sys.path.insert(0, 'search/grid2')
g = {}; exec(open('search/grid3/three_by_three_full.py').read().split("t0 = time.time(); tally")[0], g)
from model import simulate
frozen = g['frozen']; strip = g['strip']
d = json.load(open('search/grid3/two_colour_3x3.json'))
def tup(x): return tuple(tup(y) for y in x) if isinstance(x, list) else x
table = dict(frozen); table.update({tup(v): tup(a) for v, a in d['views3']})
S3 = [tuple(x) for x in d['start3']]; BIG = [(0, 0, 1), (2, 0, 0), (3, 0, 1)]
tr = lambda st: [(c, r, col) for r, c, col in st]
def start(m, n):
    if m >= 4 and n >= 3: return BIG
    if n >= 4 and m == 3: return tr(BIG)
    if n == 2 and m >= 3: return strip
    if m == 2 and n >= 3: return tr(strip)
    return S3
bad = [(m, n, simulate(start(m, n), table, m, n, 2)[0]) for m in range(2, 21) for n in range(2, 21)
       if (m, n) != (2, 2) and simulate(start(m, n), table, m, n, 2)[0] != 'OK']
print('two colours, grids 2..20 x 2..20 except 2x2: failures', bad, '| views', len(table))
