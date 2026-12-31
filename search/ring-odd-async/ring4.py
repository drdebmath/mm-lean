"""Common helpers: configurations of 4 robots on an n-ring and table output.

A configuration is a tuple occ of length n (number of robots per node).
A rule maps (n, occ) to a dict {node: decision}, decision in
  0 stay, 1 move to node+1, 2 move to node-1, 3 adversary chooses.
"""
from itertools import combinations_with_replacement

STAY, PLUS, MINUS, EITHER = 0, 1, 2, 3


def dirdec(d):
    """+1 -> PLUS, -1 -> MINUS"""
    return PLUS if d == 1 else MINUS


def multisets(n):
    for c in combinations_with_replacement(range(n), 4):
        occ = [0] * n
        for p in c:
            occ[p] += 1
        yield c, tuple(occ)


def write_table(n, rule, path):
    with open(path, "w") as f:
        f.write(f"{n}\n")
        for c, occ in multisets(n):
            d = rule(n, occ)
            f.write(" ".join(map(str, c)) + " " + " ".join(str(d.get(p, 0)) for p in c) + "\n")


def gaps(n, ps):
    """ps sorted distinct positions (4); gaps g[i] = ps[i+1]-ps[i] mod n"""
    return [(ps[(i + 1) % 4] - ps[i]) % n for i in range(4)]


def dist(n, u, v):
    d = (v - u) % n
    return min(d, n - d)


def view_symmetric(n, occ, p):
    return all(occ[(p + i) % n] == occ[(p - i) % n] for i in range(n))


def symmetric(n, occ):
    """True iff the configuration has a reflection axis."""
    for a in range(2 * n):  # axis through node a/2 (a even) or edge (a odd)
        if all(occ[i] == occ[(a - i) % n] for i in range(n)):
            return True
    return False


def towerless_sym_pairs(n, ps):
    """For a symmetric towerless configuration (4 distinct robots, n odd):
    returns (A, B, c) with A = (x, y, G) the twin pair across the even gap,
    B likewise across the odd gap; x -> y is the + direction across G."""
    g = gaps(n, ps)
    if g[1] == g[3]:
        P = [(ps[0], ps[1], g[0]), (ps[2], ps[3], g[2])]
        c = g[1]
    elif g[0] == g[2]:
        P = [(ps[1], ps[2], g[1]), (ps[3], ps[0], g[3])]
        c = g[0]
    else:
        return None
    A = [x for x in P if x[2] % 2 == 0][0]
    B = [x for x in P if x[2] % 2 == 1][0]
    return A, B, c
