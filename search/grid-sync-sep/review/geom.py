"""Referee check 1: geometric facts of Theorem 1 (independent of check.py).

For u = (0,0) and every node p with L-inf(p) <= R:
 (a) neighbours differ by <= 1 in L-inf;
 (b) a node on ring d+1 has at most one neighbour in Q_d; corners have none;
 (b') if p is on ring d+1 and w is its neighbour in Q_d, every other neighbour lies in
      Q_{d+2} minus Q_d (the location of the helper s);
 (c) every p != u has a strictly farther neighbour;
 grid-size claim: side (2D+5)(n+3) contains (n+1)^2 > n disjoint interior (2D+5)-blocks
      whose L-inf ball Q_{D+2} around the centre is the block and avoids the border rows/cols.
"""
DIRS = [(1, 0), (0, 1), (-1, 0), (0, -1)]
L = lambda p: max(abs(p[0]), abs(p[1]))

def facts(R=60):
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            p = (x, y); d1 = L(p)
            nb = [(x + a, y + b) for a, b in DIRS]
            assert all(abs(L(q) - d1) <= 1 for q in nb)
            inner = [q for q in nb if L(q) < d1]
            assert len(inner) <= 1
            if d1 > 0 and abs(x) == abs(y):
                assert not inner                      # corners cannot enter
            if inner:
                d = d1 - 1
                for q in nb:
                    if q != inner[0]:
                        assert d < L(q) <= d + 2
            if d1 > 0:
                assert any(L(q) > d1 for q in nb)
    print("facts (a), (b), (b'), (c) hold for all nodes with L-inf <=", R)

def gridsize(nmax=12):
    for n in range(1, nmax + 1):
        D = 2 * n; B = 2 * D + 5; S = B * (n + 3)
        interior = 0
        for bi in range(n + 3):
            for bj in range(n + 3):
                x0, y0 = bi * B, bj * B
                if x0 > 0 and y0 > 0 and x0 + B - 1 < S - 1 and y0 + B - 1 < S - 1:
                    interior += 1
                    cx, cy = x0 + D + 2, y0 + D + 2
                    # Q_{D+2} around centre equals the block; its nodes have all 4 neighbours
                    assert cx - (D + 2) == x0 and cx + (D + 2) == x0 + B - 1
                    assert cx - (D + 2) - 1 >= 0 and cx + (D + 2) + 1 <= S - 1
        assert interior == (n + 1) ** 2 > n
    print("grid-size claim verified for n <=", nmax)

if __name__ == "__main__":
    facts(); gridsize()
