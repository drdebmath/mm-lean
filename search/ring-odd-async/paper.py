"""Transcription of Exploration-odd (Lamani, Potop-Butucaru, Tixeuil, arXiv
appendix A, Algorithms 5-8) for 4 robots on an odd ring.

Interpretation choices (see report, Section 3):
 * Algorithm 5 is read with its evident intent: tower -> Phase 3 (unless a
   tower-block or tower-sole, then stay); else (S|A)-tower-plan -> Phase 2;
   else Phase 1.
 * Distance(me, symRobot), distance(SymRobotEv/Od) = length of the hole
   between the twins (the even one contains the axis node).
 * distance(RobotAxes) = c, the gap between the two robots on one side.
 * LITERAL=True keeps line 23 of Algorithm 6 as printed ("even and > 2"),
   which also moves the even pair outward when E = 2; LITERAL=False lets only
   the odd pair move there, as the proof of Lemma 8 says.
"""
import sys
from ring4 import *


def phase1_sym(n, ps, literal):
    A, B, c = towerless_sym_pairs(n, ps)
    E, O = A[2], B[2]
    out = {}

    def toward(pair, who):  # 'in' = toward twin, 'out' = away from twin
        x, y, _ = pair
        if who == "in":
            out[x], out[y] = PLUS, MINUS
        else:
            out[x], out[y] = MINUS, PLUS

    if E == O + 1:
        if c % 2 == 0:
            toward(A, "in" if E > 2 else "out")
        else:
            if c != 1:
                toward(B, "out")
            else:
                toward(A, "in")
    else:
        if E > 2:
            if c == 1:
                toward(A, "in")
        elif literal:  # E == 2, line 27-29 for the even pair
            if c != 1:
                toward(A, "out")
        if c != 1:
            toward(B, "out")
    return out


def phase1_asym(n, ps):
    g = gaps(n, ps)
    d = min(g)
    idx = [i for i in range(4) if g[i] == d]
    out = {}
    if len(idx) == 1:
        i = idx[0]
        # block p[i], p[i+1]; isolated p[i+2] (gap g[i+1] to block), p[i+3] (gap g[i+3])
        if g[(i + 1) % 4] < g[(i + 3) % 4]:
            out[ps[(i + 2) % 4]] = MINUS
        else:
            out[ps[(i + 3) % 4]] = PLUS
    elif len(idx) == 2 and (idx[1] - idx[0]) % 4 in (1, 3):
        # consecutive d-gaps: block of 3
        i = idx[0] if (idx[0] + 1) % 4 == idx[1] else idx[1]
        e1, m, e2, iso = ps[i], ps[(i + 1) % 4], ps[(i + 2) % 4], ps[(i + 3) % 4]
        x, y = g[(i + 2) % 4], g[(i + 3) % 4]  # e2 -> iso, iso -> e1
        if d > 1:
            out[e1], out[e2] = PLUS, MINUS
        else:
            if min(x, y) >= 3:
                out[iso] = MINUS if x < y else PLUS
    return out


def a_plan(n, ps):
    g = gaps(n, ps)
    for i in range(4):
        if g[i] == 1 and g[(i + 1) % 4] == 1 and (g[(i + 2) % 4] == 2 or g[(i + 3) % 4] == 2):
            return i
    return None


def rule(n, occ, literal=True):
    ps = [p for p in range(n) if occ[p] > 0]
    out = {}
    if max(occ) >= 2:
        if len(ps) != 3:
            return out
        T = [p for p in ps if occ[p] == 2][0]
        S = [p for p in ps if occ[p] == 1]
        ds = [dist(n, T, s) for s in S]
        h = (n - 1) // 2
        # tower-block
        if sorted([(s - T) % n for s in S]) == [1, n - 1]:
            return out
        # tower-sole: symmetric and the two singles adjacent
        if ds[0] == ds[1] and dist(n, S[0], S[1]) == 1:
            return out

        def towarddir(s):  # shortest direction from s to T
            return 1 if (T - s) % n <= n // 2 else -1
        if 1 not in ds:
            guide = None
            for sgn in (1, -1):
                if occ[(T + sgn) % n] == 0 and occ[(T + 2 * sgn) % n] == 1 and occ[(T + 3 * sgn) % n] == 0 and occ[(T + 4 * sgn) % n] == 1:
                    guide = sgn
            if guide is not None:
                for s in S:
                    if dist(n, T, s) != 2:
                        # move towards the other isolated robot if an empty node between
                        o = [t for t in S if t != s][0]
                        if occ[(s - guide) % n] == 0:
                            out[s] = dirdec(-guide)
                return out
            for s, dd in zip(S, ds):
                if dd == 2:
                    inblock = occ[(s + 1) % n] or occ[(s - 1) % n]
                    out[s] = dirdec(towarddir(s) if inblock else -towarddir(s))
            if 2 not in ds:
                for s, dd in zip(S, ds):
                    isolated = not (occ[(s + 1) % n] or occ[(s - 1) % n])
                    if isolated and dd != h:
                        out[s] = dirdec(-towarddir(s))
            return out
        else:
            for s, dd in zip(S, ds):
                if dd != 1:
                    # move toward the tower through the hole we share
                    for sgn in (1, -1):
                        k = 1
                        while occ[(s + sgn * k) % n] == 0:
                            k += 1
                        if (s + sgn * k) % n == T:
                            out[s] = dirdec(sgn)
                            break
            return out
    # towerless
    sym = towerless_sym_pairs(n, ps) is not None
    if sym:
        A, B, c = towerless_sym_pairs(n, ps)
        if A[2] == 2 and c == 1:  # S-tower-plan: Phase 2
            out[A[0]], out[A[1]] = PLUS, MINUS
            return out
        return phase1_sym(n, ps, literal)
    i = a_plan(n, ps)
    if i is not None:  # A-tower-plan: middle robot to the end without a neighbour at distance 2
        g = gaps(n, ps)
        e1, m, e2 = ps[i], ps[(i + 1) % 4], ps[(i + 2) % 4]
        # e2 -> next robot gap g[i+2]; e1 <- previous gap g[i+3]
        if g[(i + 2) % 4] == 2:
            out[m] = MINUS  # e2 has neighbour at distance 2; go to e1
        else:
            out[m] = PLUS
        return out
    return phase1_asym(n, ps)


if __name__ == "__main__":
    n = int(sys.argv[1])
    literal = sys.argv[2] == "literal"
    write_table(n, lambda n, occ: rule(n, occ, literal), sys.argv[3])
