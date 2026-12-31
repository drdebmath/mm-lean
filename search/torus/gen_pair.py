"""All initial configurations of 3 robots (NC colours) on the C x R torus that
contain at least one pair of adjacent robots, up to the symmetries of the
torus (translations, the point symmetries of D4 that map the C x R torus to
itself) and colour permutations.  Prints one representative per class in
tsearch input format (coordinates in 0..C-1, 0..R-1).
Usage: gen_pair.py C R [NC] [nocolsym] [all]
With 'all' every configuration is listed (no adjacency required).
With 'nocolsym' colour permutations are not used (for the 2nd, 3rd... torus
of a joint search with independent initial configurations)."""
import sys, itertools
C, R = int(sys.argv[1]), int(sys.argv[2])
NC = int(sys.argv[3]) if len(sys.argv) > 3 else 2
pts = [(x, y) for y in range(R) for x in range(C)]
def adj(a, b):
    dx = (a[0] - b[0]) % C; dy = (a[1] - b[1]) % R
    return (dx in (1, C - 1) and dy == 0) or (dy in (1, R - 1) and dx == 0)
# point symmetries (as maps on Z^2) that preserve the lattice C Z x R Z
pg = []
for k in range(4):
    for r in (0, 1):
        def f(x, y, k=k, r=r):
            if r: y = -y
            for _ in range(k): x, y = -y, x
            return x, y
        # preserves the torus iff the images of (C,0) and (0,R) lie in the lattice
        ok = all(fx % C == 0 and fy % R == 0 for fx, fy in (f(C, 0), f(0, R)))
        if ok: pg.append(f)
perms = list(itertools.permutations(range(1, NC + 1)))
if 'nocolsym' in sys.argv[3:]: perms = [tuple(range(1, NC + 1))]
def canon(cfg):
    best = None
    for f in pg:
        img = [(f(x, y), c) for (x, y), c in cfg]
        # canonical form: some robot at the origin (translations by -robot)
        for (tx, ty) in [(-X % C, -Y % R) for (X, Y), _ in img]:
            for p in perms:
                key = tuple(sorted((((X + tx) % C, (Y + ty) % R), p[c - 1]) for (X, Y), c in img))
                if best is None or key < best: best = key
    return best
seen = set(); out = []
for trio in itertools.combinations(pts, 3):
    if 'all' not in sys.argv[3:] and not (adj(trio[0], trio[1]) or adj(trio[0], trio[2]) or adj(trio[1], trio[2])):
        continue
    if trio[0] != (0, 0) and not any(p == (0, 0) for p in trio):
        continue  # WLOG some robot at the origin (translation)
    for cols in itertools.product(range(1, NC + 1), repeat=3):
        cfg = list(zip(trio, cols))
        k = canon(cfg)
        if k not in seen:
            seen.add(k); out.append(k)
print('# %dx%d NC=%d colsym=%d point-group %d classes %d' % (C, R, NC, len(perms) > 1, len(pg), len(out)))
for k in out:
    print(' '.join('%d %d %d' % (x, y, c) for (x, y), c in k))
