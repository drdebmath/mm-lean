"""Try small 3-colour repairs of Algorithm 5 against the referee's checker (no halting).
Evidence only (finite adversary)."""
import sys
from fractions import Fraction as F
import alg5_check as A
S, R, C, D = A.S, A.R, A.C, A.D
orig = A.alg5
def fix_a(col, d):           # Ready branch: midpoint whenever 0 < dist <= 2 delta
    if col == R:
        if 0 < d <= 2 * D: return (C, F(1, 2))
        return (C, F(0))
    return orig(col, d)
def fix_b(col, d):           # Come seen at distance 0: write Ready instead of Come
    if col == C and d == 0: return (R, F(0))
    return orig(col, d)
def fix_ab(col, d):
    if col == C and d == 0: return (R, F(0))
    return fix_a(col, d)
for name, f in (('orig', orig), ('fix_a', fix_a), ('fix_b', fix_b), ('fix_ab', fix_ab)):
    A.alg5 = f
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    g = F(1, 2 ** K)
    inits = [(F(0), g * i, ('i',), ('i',), S, S) for i in range(1, 4 * 2 ** K + 1)]
    parent, edges, cut = A.explore(inits, K, F(4))
    bad = False
    for comp in A.sccs(edges):
        cs = set(comp); looks = set()
        for v in comp:
            for lab, w in edges[v]:
                if w in cs and lab[0] == 'L': looks.add(lab[1])
        if looks == {0, 1}: bad = True; break
    print(name, 'K', K, 'states', len(parent), 'cut', cut, 'BAD' if bad else 'no bad cycle found')
