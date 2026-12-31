"""Fix n = 3 without knowing n: the orientation rule of ring3.py (colours a -> b -> c) is used only
in views that never occur on rings n >= 4 from the designated start (Algorithm 1, f = 1, the
strong crash adversary); everywhere else Algorithm 1.  The n = 3 start: a, b, c on the three nodes.
Tries every choice of a, b, c among the five colours; then re-checks n = 4..16."""
import itertools, alg1, small
from freeviews import views_of, std
ORIG = alg1.decide
BIG = set()
for n in range(4, 17): BIG |= views_of(n, std)
def key(cr, Cm, C0, Cp): return (cr, frozenset([Cm, Cp]), C0)
def make(a, b, c):
    NEXT = {a: b, b: c, c: a}; PREV = {b: a, c: b, a: c}
    def dec(cr, Cm, C0, Cp):
        if key(cr, Cm, C0, Cp) in BIG or cr not in NEXT:
            return ORIG(cr, Cm, C0, Cp)
        nx, pv = NEXT[cr], PREV[cr]
        tow = [j for j, Cj in ((-1, Cm), (1, Cp)) if nx in Cj]
        if tow: return [(cr, j) for j in tow]
        awy = [-j for j, Cj in ((-1, Cm), (1, Cp)) if pv in Cj]
        if awy: return [(cr, j) for j in awy]
        return [(cr, 0)]
    return dec
good = []
for a, b, c in itertools.permutations(small.cols, 3):
    alg1.decide = make(a, b, c)
    if small.check_start(3, ((0, 1, 2), (a, b, c), None)):
        good.append((a, b, c))
print("n = 3 choices that work:", len(good), good[:5])
if good:
    alg1.decide = make(*good[0])
    print("n = 4..16 still:", all(alg1.check(n)[0] == "ok" for n in range(4, 17)),
          "| n = 2:", alg1.check(2))
