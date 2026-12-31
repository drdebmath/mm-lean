"""ASCII pictures of the meeting phases (all branches merged into distinct
paths), canonical frame: triple travelling East, landmark L at (4, dy)."""
import sys, os
os.environ.setdefault('XAPP', '4')
from macro2 import S0, XAPP, T, classify
from macro import step
def paths(dy):
    start = tuple(sorted(S0 + [(XAPP, dy)]))
    out = []; st = [[start]]
    while st:
        p = st.pop(); c = p[-1]
        if classify(c)[0] == 'EXIT': out.append(p); continue
        for n in step(T, c): st.append(p + [tuple(sorted(n))])
    return out
def draw(cfgs, L0):
    xs = [x for c in cfgs for x, _ in c]; ys = [y for c in cfgs for _, y in c]
    x0, x1, y0, y1 = min(xs), max(xs), min(ys), max(ys)
    rows = []
    for y in range(y1, y0 - 1, -1):
        rows.append('   '.join(''.join(('L' if (x, y) == Lc else 'o') if (x, y) in c else '.' for x in range(x0, x1 + 1)) for c, Lc in zip(cfgs, L0)))
    return '\n'.join(rows)
for dy in [2, 4]:
    for p in paths(dy):
        cl = classify(p[-1])
        print('approach dy=%d, exit: travel %s, next dy %d, %d rounds' % (dy, cl[2], cl[1], len(p) - 1))
        Ls = [None] * len(p); Ls[-1] = cl[3]
        print(draw(p, Ls)); print()
