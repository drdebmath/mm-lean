"""Enumerate 3-robot shapes that can travel rigidly East without chirality
(phi = 2, oblivious): every robot's rule must be East in every frame the
adversary may choose.  Shapes are counted up to the y-flip (which fixes East)."""
from common import *
import sys

def ok_travel(S, G=D4, d=0):
    S = set(S)
    req = {}
    for p in S:
        v = view(S, p)
        if v == 0:
            return False             # isolated robot cannot be told to travel
        if move_options(v, d, G) != [d]:
            return False
        # equivariance: other robots with views in the same orbit
        for q in S:
            w = view(S, q)
            for g in G:
                if tview(g, v) == w and DIRS.index(g(DIRS[d])) != d:
                    return False
    # visibility-connected
    S = list(S)
    return True

def shapes(n, box=5, G=D4):
    out = {}
    cells = [(x, y) for x in range(box) for y in range(box)]
    for c in itertools.combinations(cells, n):
        if (0, 0) not in c and not any(x == 0 for x, _ in c):
            continue
        mx = min(x for x, _ in c); my = min(y for _, y in c)
        c = tuple(sorted((x - mx, y - my) for x, y in c))
        # connected under 'sees' (distance <= 2, not hidden)
        S = set(c); seen = {c[0]}; st = [c[0]]
        while st:
            p = st.pop()
            for q in S:
                if q not in seen and dist(p, q) <= 2:
                    if dist(p, q) == 2 and (p[0] == q[0] or p[1] == q[1]) and ((p[0]+q[0])//2, (p[1]+q[1])//2) in S:
                        continue
                    seen.add(q); st.append(q)
        if len(seen) < n:
            continue
        if not ok_travel(c, G):
            continue
        key = min(c, tuple(sorted((x, -y + max(yy for _, yy in c)) for x, y in c)))
        out[key] = c
    return sorted(out)

if __name__ == '__main__':
    G = C4 if 'chiral' in sys.argv else D4
    n = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 3
    for s in shapes(n, G=G):
        print(s)
