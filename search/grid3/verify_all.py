import sys, json
sys.path.insert(0, 'search/grid2')
from model import simulate
d = json.load(open('search/grid3/table_three_robots_three_colours.json'))
def tup(x): return tuple(tup(y) for y in x) if isinstance(x, list) else x
table = {tup(v): tup(a) for v, a in d['table']}
BIG = [tuple(x) for x in d['big_start']]; STRIP = [tuple(x) for x in d['strip_start']]; S3 = [tuple(x) for x in d['start3']]
tr = lambda st: [(c, r, col) for r, c, col in st]
def start(m, n):
    if m >= 4 and n >= 3: return BIG, m, n, False
    if n >= 4 and m == 3: return tr(BIG), m, n, True
    if n == 2 and m >= 3: return STRIP, m, n, False
    if m == 2 and n >= 3: return tr(STRIP), m, n, True
    if (m, n) == (3, 3): return S3, 3, 3, False
    return None
bad = []
for m in range(2, 21):
    for n in range(2, 21):
        if (m, n) == (2, 2): continue
        st = start(m, n)
        r = simulate(st[0], table, m, n, 3)[0]
        if r != 'OK': bad.append((m, n, r))
print('grids 2..20 x 2..20 except 2x2: failures', bad[:10], 'count', len(bad))
