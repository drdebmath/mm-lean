"""Exploratory: generic lexmax-mover rule for K robots, SSYNC, on gap words."""
import sys, itertools
from functools import lru_cache
K = int(sys.argv[1]) if len(sys.argv) > 1 else 7

def reading(g, s, d):
    return tuple(g[(s + d * j) % K] for j in range(K))

def lam(g):
    return max(reading(g, s, d) for s in range(K) for d in (1, -1))

def lexmax_movers(g):
    L = lam(g); out = set()
    for s in range(K):
        for d in (1, -1):
            if reading(g, s, d) == L:
                i = next(j for j in range(1, K) if L[j] >= 1)
                # c_{i-1}: for d=+1 robot s+1+(i-1) = s+i moving +1; d=-1 robot s-(i-1) moving -1
                r = (s + i) % K if d == 1 else (s - i + 1) % K
                out.add((r, d))
    return sorted(out)

def mv(g, moves):
    g = list(g)
    for r, d in moves:
        if d == 1: g[r] -= 1; g[(r - 1) % K] += 1
        else: g[(r - 1) % K] -= 1; g[r] += 1
    return tuple(g)

def target(r, d, pos):  # not needed on gaps; collision = some gap < 0 or two robots into same node
    pass

def apply(g, moves):
    """apply simultaneous moves; return None if collision (tower)."""
    # collision: two robots enter the same gap from both ends and gap size 1, or gap negative
    h = list(g)
    entering = {}
    for r, d in moves:
        gi = r if d == 1 else (r - 1) % K
        entering[gi] = entering.get(gi, 0) + 1
    for gi, c in entering.items():
        if g[gi] < c: return None   # c=1 needs >=1; c=2 needs >=2 (two ends, distinct nodes)
    return mv(g, moves)

def canon(g):
    return lam(g)

def is_block(g): return sorted(g)[:-1] == [0] * (K - 1)

def symmetric(g):
    return sum(1 for s in range(K) for d in (1, -1) if reading(g, s, d) == lam(g)) > 1
