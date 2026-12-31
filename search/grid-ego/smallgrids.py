import nagahama1 as N
from itertools import product
def check_start(m, n, start):
    allnodes = m * n
    stack = [(start, frozenset(p for p, _ in start), 0)]
    seen = set()
    while stack:
        conf, vis, t = stack.pop()
        if (conf, vis) in seen: continue
        seen.add((conf, vis))
        opts = [N.options(m, n, conf, i) for i in range(2)]
        if all(len(o) == 0 for o in opts):
            if len(vis) < allnodes: return False
            continue
        if t > 4 * m * n + 20: return False
        choices = [sorted(o) if o else [(None, conf[i][1], conf[i][0])] for i, o in enumerate(opts)]
        for a, b in product(*choices):
            new = ((a[2], a[1]), (b[2], b[1]))
            if any(not (0 <= q[0] < m and 0 <= q[1] < n) for q, _ in new): return False
            stack.append((new, vis | {new[0][0], new[1][0]}, t + 1))
    return True
def starts(m, n):
    out = []
    for (r0, c0) in [(0,0),(0,n-1),(m-1,0),(m-1,n-1)]:
        for d in [(0,1),(0,-1),(1,0),(-1,0)]:
            q = (r0 + d[0], c0 + d[1])
            if 0 <= q[0] < m and 0 <= q[1] < n:
                out.append(((((r0,c0)), 'G'), (q, 'W')))
    out.append((((0,0),'G'),((0,0),'W')))
    return out
for m in range(1, 9):
    row = []
    for n in range(1, 9):
        ok = [s for s in starts(m, n) if check_start(m, n, s)]
        row.append(len(ok))
        if not ok: print("NO START WORKS", m, n)
    print(m, row)
# the specific start: G (0,0), W (0,1) if n >= 2; else vertical; 1x1 tower
def mystart(m, n):
    if n >= 2: return (((0,0),'G'),((0,1),'W'))
    if m >= 2: return None
    return (((0,0),'G'),((0,0),'W'))
for m in range(1,17):
    for n in range(1,17):
        s = mystart(m, n)
        if s is not None and not check_start(m, n, s): print("H-start fails", m, n)
