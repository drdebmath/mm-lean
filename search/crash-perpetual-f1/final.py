"""The program of the Lean proof: Algorithm 1 (f = 1), except on the views that contain all of
S1, F1, B1, where the orientation rule with a -> b -> c (a permutation of S1, F1, B1) is used.
Start: Algorithm 1's on n != 3; a, b, c on the three nodes for n = 3.  Strong crash adversary."""
import itertools, alg1, small
ORIG = alg1.decide
TRI = {alg1.S1, alg1.F(1), alg1.Bc(1)}
def make(a, b, c):
    NEXT = {a: b, b: c, c: a}; PREV = {b: a, c: b, a: c}
    def dec(cr, Cm, C0, Cp):
        if not TRI <= (Cm | C0 | Cp): return ORIG(cr, Cm, C0, Cp)
        tow = [j for j, Cj in ((-1, Cm), (1, Cp)) if NEXT[cr] in Cj]
        if tow: return [(cr, j) for j in tow]
        awy = [-j for j, Cj in ((-1, Cm), (1, Cp)) if PREV[cr] in Cj]
        if awy: return [(cr, j) for j in awy]
        return [(cr, 0)]
    return dec
for a, b, c in itertools.permutations(sorted(TRI), 3):
    alg1.decide = make(a, b, c)
    r3 = small.check_start(3, ((0, 1, 2), (a, b, c), None))
    big = all(alg1.check(n)[0] == "ok" for n in range(4, 21))
    print((a, b, c), "n=3:", r3, "n=4..20:", big)
