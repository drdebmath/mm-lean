"""The reachable states of Algorithm 1 (f = 1, strong crash adversary) on a large ring, up to
rotation and reflection: the shape = sorted (offset from the leftmost robot, colour, crashed?)."""
import alg1, sys
n = int(sys.argv[1]) if len(sys.argv) > 1 else 12
std = ((0, 0, 1), (alg1.F(0), alg1.S1, alg1.Bc(0)), None)
seen = {std}; st = [std]
while st:
    s = st.pop()
    for t in alg1.succ(n, s):
        if t not in seen: seen.add(t); st.append(t)
def canon(s):
    pos, col, cr = s
    best = None
    for sgn in (1, -1):
        for base in range(n):
            rel = tuple(sorted((((p - base) * sgn) % n, col[i], cr == i) for i, p in enumerate(pos)))
            if max(r[0] for r in rel) <= 4 and (best is None or rel < best): best = rel
    return best
shapes = {}
for s in seen:
    c = canon(s); shapes.setdefault(c, 0); shapes[c] += 1
print("states", len(seen), "shapes", len(shapes))
for c in sorted(shapes, key=str): print(c)
