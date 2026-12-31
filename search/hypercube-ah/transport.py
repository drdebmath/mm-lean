"""Session 3 (13 Nov 2026): Task T1 on Q_d (d >= 4) against Q_3.  For every occupied set S of Q_d
with b <= 3 (2 <= |S| <= 7) and every robot node p in S, compare the destinations of the robot at p
on Q_d (Cube(d).moves) with the union, over the sub-cubes Q of dimension 3 that contain S, of the
destinations on Q_3 (Cube(3).moves on the projection of S onto Q, mapped back).  The claim checked:
the two are equal (the T1 moves of Q_d are exactly the Q_3 moves inside some Q_3 containing S).
Up to the symmetry of Q_d it is enough to take S containing the origin.  Usage: transport.py d"""
import sys, itertools
from sim import *

def check(d, mmax=7):
    c3, cd = Cube(3), Cube(d)
    n = 1 << d; bad = 0; tested = 0
    for m in range(2, mmax + 1):
        for rest in itertools.combinations(range(1, n), m - 1):
            S = (0,) + rest
            free = [i for i in range(d) if len({(v >> i) & 1 for v in S}) == 2]
            if len(free) > 3: continue
            for p in S:
                _, dd = cd.moves(set(S), p)
                union = set()
                for F in itertools.combinations(range(d), 3):
                    if not set(free) <= set(F): continue
                    proj = lambda x: sum(((x >> F[t]) & 1) << t for t in range(3))
                    fixed = S[0] & ~sum(1 << i for i in F)
                    lift = lambda y: fixed | sum(((y >> t) & 1) << F[t] for t in range(3))
                    _, d3 = c3.moves({proj(v) for v in S}, proj(p))
                    union |= {lift(y) for y in d3}
                tested += 1
                if union != dd:
                    bad += 1
                    if bad <= 5: print("DIFF", S, p, sorted(dd), sorted(union))
    print(f"d={d} (S, p) pairs tested={tested} differences={bad}")

if __name__ == "__main__":
    check(int(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 7)
