"""Guided adversary on a C x R torus: at each round with several possible
successors, choose by a macro policy (prefer successors whose meeting ends in
a lap of the given orientation: 'H' horizontal or 'V' vertical), following a
periodic word of choices.  Reports nodes never visited after a burn-in."""
import sys, itertools
from pyverify import load, options
from common import SLOTS
T = load(sys.argv[1]); C, R = int(sys.argv[2]), int(sys.argv[3]); word = sys.argv[4]; ROUNDS = int(sys.argv[5])
def view(cfg, p):
    v = 0
    for i, (dx, dy) in enumerate(SLOTS):
        if ((p[0] + dx) % C, (p[1] + dy) % R) in cfg: v |= 1 << i
    for d in range(4):
        if v >> d & 1: v &= ~(1 << (4 + d))
    return v
def succ(s):
    rb = sorted(s); opts = [options(T, view(s, p)) for p in rb]; out = set()
    for ch in itertools.product(*opts):
        out.add(frozenset(((p[0] + d[0]) % C, (p[1] + d[1]) % R) for p, d in zip(rb, ch)))
    return out
def lapdir(s, depth=14):
    """orientation of the lap the robots end up in (if deterministic after s): H or V"""
    for _ in range(depth):
        n = succ(s)
        if len(n) > 1: return None
        s2 = next(iter(n))
        moved = [(a, b) for a, b in zip(sorted(s), sorted(s2))]
        s = s2
    # direction of motion of the triple: compare column/row sets
    return s
cur = frozenset([(0, 0), (0, 2), (1, 1), ((-4) % C, 2)])
visit = {}; k = 0; t = 0
while t < ROUNDS:
    n = list(succ(cur))
    if len(n) > 1:
        # look ahead 14 rounds deterministically from each choice; classify by travel orientation
        want = word[k % len(word)]; k += 1
        pick = None
        for c in n:
            s = c; ok = True
            for _ in range(14):
                m = succ(s)
                if len(m) > 1: ok = False; break
                s = next(iter(m))
            if not ok: continue
            s2 = next(iter(succ(s)))
            mv = set((b[0] - a[0]) % C for a, b in zip(sorted(s), sorted(s2)))
            ori = 'H' if mv != {0} else 'V'
            if ori == want: pick = c; break
        if pick is None: pick = n[0]
        cur = pick
    else:
        cur = n[0]
    t += 1
    for p in cur: visit[p] = t
late = [(x, y) for x in range(C) for y in range(R) if visit.get((x, y), -1) < ROUNDS // 2]
print('choices', k, 'nodes not visited in 2nd half:', len(late), late[:20])
