"""Macro graph of a rule table whose travelling unit is a rigid triple.
Approach state (canonical frame): triple S0 travelling East, landmark at
(XAPP, dy) ahead of it, out of sight.  From each approach state explore all
adversary branches on Z^2 until the configuration splits (diameter >= DSTOP);
each exit must be a travel shape (some rotation/reflection of a travelling
triple, travelling AWAY from the landmark) plus an isolated landmark; it is
mapped back to the canonical frame, giving the next approach state's dy."""
import sys
from pyverify import load, options
from common import view, D4, DIRS, tview
from macro import explore, norm

T = load(sys.argv[1]); DSTOP = int(sys.argv[2]) if len(sys.argv) > 2 else 8
S0 = [(0, 0), (0, 2), (1, 1)]
import os
XAPP = int(os.environ.get("XAPP", "6"))

def travel_dir(tri):
    """If the triple alone moves rigidly in one direction (all adversary choices), return it."""
    s = set(tri); d = None
    for p in tri:
        o = options(T, view(s, p))
        if o is None or len(o) != 1 or o[0] == (0, 0): return None
        if d is None: d = o[0]
        elif o[0] != d: return None
    return d

def classify(ex):
    for L in ex:
        tri = [p for p in ex if p != L]
        if min(abs(L[0]-p[0]) + abs(L[1]-p[1]) for p in tri) <= 3: continue
        d = travel_dir(tri)
        if d is None: return ('NOT-TRAVEL', ex)
        # moving away from L ?
        before = min(abs(L[0]-p[0]) + abs(L[1]-p[1]) for p in tri)
        after = min(abs(L[0]-p[0]-d[0]) + abs(L[1]-p[1]-d[1]) for p in tri)
        if after <= before: return ('TOWARDS', ex)
        # map to canonical frame: rotate so that d becomes East, travelling shape onto S0 (up to y-flip)
        for g in D4:
            if g(d) != (1, 0): continue
            tri2 = [g(p) for p in tri]; L2 = g(L)
            mx = min(x for x, _ in tri2); my = min(y for _, y in tri2)
            if sorted((x-mx, y-my) for x, y in tri2) == sorted(S0):
                # opposite side: after wrapping the triple approaches L from the West
                return ('EXIT', L2[1] - my, d, L, tri)
        return ('OTHER-SHAPE', ex)
    return ('NO-SPLIT', ex)

todo = list(range(-4, 7)) if len(sys.argv) < 4 else [int(a) for a in sys.argv[3:]]
for dy in todo:
    start = S0 + [(XAPP, dy)]
    res = explore(T, start, DSTOP, lambda c: classify(c)[0] == 'EXIT')
    if res[0] == 'FAIL':
        print('dy', dy, 'FAIL', res[1]); continue
    _, edges, exits = res
    out = [classify(e) for e in exits]
    print('dy', dy, 'bounded', len(edges), '->', sorted(set((o[0], o[1]) if o[0] == 'EXIT' else (o[0],) for o in out)))

if '-v' in sys.argv[0:1] or True:
    import collections
    for dy in [0, 2, -2, 4]:
        start = S0 + [(XAPP, dy)]
        _, edges, exits = explore(T, start, DSTOP, lambda c: classify(c)[0] == 'EXIT')
        indeg = collections.Counter()
        for s in edges:
            for t, _ in edges[s]:
                if t in edges: indeg[t] += 1
        q = [s for s in edges if indeg[s] == 0]; n = 0
        while q:
            s = q.pop(); n += 1
            for t, _ in edges[s]:
                if t in edges:
                    indeg[t] -= 1
                    if indeg[t] == 0: q.append(t)
        print('approach dy', dy, 'bounded part acyclic:', n == len(edges))
        for e in exits:
            c = classify(e)
            L = c[3]; tri = c[4]
            print('   exit: dir', c[2], 'triple rel. to L', sorted((x-L[0], y-L[1]) for x, y in tri), '-> next dy', c[1])
