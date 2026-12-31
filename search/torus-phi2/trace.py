"""Round-by-round set of reachable configurations (all adversary choices),
drawn as ASCII; usage: trace.py SOLFILE "init" C R ROUNDS"""
import sys, itertools
from pyverify import load, options
from common import SLOTS
T = load(sys.argv[1]); xs = list(map(int, sys.argv[2].split()))
C, R, N = map(int, sys.argv[3:6])
def view(cfg, p):
    v = 0
    for i, (dx, dy) in enumerate(SLOTS):
        if ((p[0] + dx) % C, (p[1] + dy) % R) in cfg: v |= 1 << i
    for d in range(4):
        if v >> d & 1: v &= ~(1 << (4 + d))
    return v
cur = {frozenset(((xs[i]) % C, (xs[i + 1]) % R) for i in range(0, len(xs), 2))}
for t in range(N):
    print('round', t, len(cur), 'configs')
    if len(cur) <= 4:
        for s in sorted(cur, key=sorted):
            print('  ', sorted(s))
            for y in range(R - 1, -1, -1):
                print('    ' + ''.join('R' if (x, y) in s else '.' for x in range(C)))
    nxt = set()
    for s in cur:
        rb = sorted(s); opts = [options(T, view(s, p)) for p in rb]
        for ch in itertools.product(*opts):
            nxt.add(frozenset(((p[0] + d[0]) % C, (p[1] + d[1]) % R) for p, d in zip(rb, ch)))
    cur = nxt
