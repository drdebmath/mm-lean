"""The run of c112 at phi = 1 with the four rotations, on a large torus: the configurations,
relative to the robots' bounding box, with the adversary's branching."""
import sys
sys.path.insert(0, '../torus3')
import a2phi2 as M
import chiral2 as CH
M.SLOT[:] = M.SLOT[:4]
name = sys.argv[1] if len(sys.argv) > 1 else 'c112'
rules, init = CH.ALG[name]
M.A2[:] = CH.parse(rules)
N = 40
start = tuple(((x, y), c - 1) for x, y, c in init)
def disp(a, n):
    return a - n if a > n // 2 else a
def norm(c):
    p0 = c[0][0]
    return [((disp((p[0]-p0[0]) % N, N), disp((p[1]-p0[1]) % N, N)), col) for p, col in c]
c = start
for t in range(int(sys.argv[2]) if len(sys.argv) > 2 else 60):
    out, err = M.succs(c, N, N, [0,1,2,3], {})
    print(t, c, 'branches', len(set(out)), err)
    c = out[0]
for C in range(4, 13):
    print(name, C, [CH.check(C, R, [0,1,2,3], start) for R in range(4, 13)])
