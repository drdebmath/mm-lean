"""For every step of the E-half macros, the (own, j, oc) and the wall bits seen by each robot,
over m in 4..N, n in 2..N and every column; checks that the result is constant on the box of
bits observed."""
import sys, itertools
from vtwo22canon import *
from vtwo22 import view

def bits(m, n, p):
    return (min(p[0], 2), min(m - 1 - p[0], 2), min(p[1], 2), min(n - 1 - p[1], 2))

def inb(b, o):
    u, d, l, r = b
    return -u <= o[0] <= d and -l <= o[1] <= r

def tw(own, j, oc, b):
    g = []
    for i, o in enumerate(OFFS):
        g.append(oc if i == j else ('E' if inb(b, o) else 'W'))
    nc, d, nm = rv(own, g)
    return nc, d, nm

def rel(p, q):
    return IDX[(q[0] - p[0], q[1] - p[1])]

FACTS = {}
def record(name, m, n, conf):
    for i in range(2):
        p, own = conf[i]; q, oc = conf[1 - i]
        j = rel(p, q); b = bits(m, n, p)
        res = tw(own, j, oc, b)
        FACTS.setdefault((name, own, j, oc), {}).setdefault(res[:2], set()).add(b)

def macro_runs(m, n):
    """yields (macro name, start conf, steps)"""
    S = lambda L, F, cl='L', cf='F': ((L, cl), (F, cf))
    for c in range(1, n):
        if c <= n - 2:
            yield 'U2', S((m-3, c), (m-1, c)), m - 3
            yield 'RT', S((0, c), (2, c)), 3
            if c >= 1:
                yield 'D1', S((1, c), (0, c)), m - 2
                yield 'LB', S((m-1, c), (m-2, c)), 3
        else:
            yield 'U2last', S((m-3, c), (m-1, c)), m - 4
            yield 'C21TR', S((1, c), (3, c)), 2
            yield 'D1last', S((1, c), (0, c)), m - 3
            yield 'C19BR', S((m-2, c), (m-3, c)), 2

N = int(sys.argv[1]) if len(sys.argv) > 1 else 13
for m in range(4, N + 1):
    for n in range(2, N + 1):
        for (name, conf, k) in macro_runs(m, n):
            for t in range(k):
                record(name + (str(t) if name not in ('U2', 'D1', 'U2last', 'D1last') else ''), m, n, conf)
                conf = step(m, n, conf)
bad = 0
for key in sorted(FACTS):
    d = FACTS[key]
    allb = set().union(*d.values())
    boxes = [sorted({b[x] for b in allb}) for x in range(4)]
    box = set(itertools.product(*boxes))
    outs = {tw(key[1], key[2], key[3], b)[:2] for b in box}
    flag = '' if len(outs) == 1 else '  <-- NOT CONSTANT ON BOX ' + str(outs)
    if flag: bad += 1
    print(key, list(d.keys()), 'box u,d,l,r =', boxes, flag)
print('bad', bad)
