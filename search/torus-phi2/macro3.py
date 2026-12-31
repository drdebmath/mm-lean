"""Absolute-coordinate version of the macro analysis: exits of each approach
state with the landmark's absolute position (approach: triple (0,0),(0,2),(1,1)
travelling East, landmark at (XAPP, dy)).  Also the set of nodes visited during
the meeting phase (union over all branches, and intersection over branches)."""
import sys, itertools
from pyverify import load
from macro2 import classify, S0, XAPP, T
from macro import step

def run(dy):
    start = tuple(sorted(S0 + [(XAPP, dy)]))
    # explore paths (all branches) as a tree with visited sets; small
    exits = []
    stack = [(start, frozenset(start), 0)]
    while stack:
        c, vis, t = stack.pop()
        cl = classify(c)
        if cl[0] == 'EXIT':
            exits.append((cl, c, vis, t)); continue
        if t > 60: exits.append((('LONG',), c, vis, t)); continue
        r = step(T, c)
        if r is None or isinstance(r, str): exits.append((('FAIL', r), c, vis, t)); continue
        for n in r:
            stack.append((tuple(sorted(n)), vis | frozenset(n), t + 1))
    return exits

for dy in [0, -2]:
    ex = run(dy)
    print('approach dy', dy, 'branches', len(ex))
    seen = set()
    for cl, c, vis, t in ex:
        key = (cl[0], cl[1] if cl[0] == 'EXIT' else None, cl[2] if cl[0] == 'EXIT' else None, cl[3] if cl[0] == 'EXIT' else None)
        if key in seen: continue
        seen.add(key)
        print('  ', cl[0], 'next dy', key[1], 'dir', key[2], 'L at', key[3], 'config', c, 'rounds', t)
    inter = frozenset.intersection(*[v for _, _, v, _ in ex])
    print('   nodes visited in EVERY branch:', sorted(inter))
