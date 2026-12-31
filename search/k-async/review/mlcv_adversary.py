"""Referee check of Theorem 4 of proof/k-async-ssync-separation.md (independent of sim.py).

Rule: on Look, move d/c towards the other robot (d = observed distance).  Two robots on a line.
Exhaustive adversary over event sequences under k-ASYNC (Kirkpatrick et al., Distrib. Comput.
2024, Sec. 3.3.1: at most k starts of one robot inside a single activity interval of the other).

The state is scale-free: after every event we divide by the current distance d.
  state = (active_r, active_q, rem_r, rem_q, cnt_r, cnt_q)
  rem_x = remaining planned displacement of x, in units of the current d;
  cnt_x = number of starts of the other robot inside x's current activity interval.
Events: look(x) [needs x idle and (other idle or cnt_other < k)], move(x, f) for f in FRACS
(moves the fraction f of the remaining displacement: f < 1 lets the other robot see x mid-move),
end(x) [rigid: only when rem_x = 0].  Non-rigid early stops only shrink pending moves, so they
cannot help the adversary and are omitted.

P = 1 - rem_r - rem_q  (= (d - R_r - R_q)/d).  A crossing is reachable iff P <= 0 is reachable
(the adversary then executes all pending moves).  We compute the minimum of P over all schedules
of at most DEPTH events, and (a) check Theorem 4's bound P >= 1 - 3/c for c = 2(k+2); (b) find,
for smaller c, whether a crossing exists (how far the constant 2(k+2) is from tight).

Also checks the Claim of the proof: whenever x looks while y is active, the distance at y's Look
is at most twice the current distance.  We track ratio = d(lambda_y)/d(now) for each active robot.
"""
from fractions import Fraction as F
import sys
from functools import lru_cache

FRACS = (F(1), F(1, 2))


def explore(k, c, depth):
    c = F(c)
    best = {"minP": F(1), "maxratio": F(1), "cross": None}
    seen = {}

    # ratio_x = d(Look of x's current cycle) / d(now)
    def rec(st, dep, path):
        ar, aq, rr, rq, cr, cq, gr, gq = st
        P = 1 - rr - rq
        if P < best["minP"]:
            best["minP"] = P
        if P <= 0 and best["cross"] is None:
            best["cross"] = list(path)
            return
        if dep == 0:
            return
        key = st
        if seen.get(key, -1) >= dep:
            return
        seen[key] = dep
        A = [ar, aq]; R = [rr, rq]; C = [cr, cq]; G = [gr, gq]
        for x in (0, 1):
            o = 1 - x
            # look
            if not A[x] and (not A[o] or C[o] < k):
                if A[o] and G[o] > best["maxratio"]:
                    best["maxratio"] = G[o]
                A2 = A[:]; R2 = R[:]; C2 = C[:]; G2 = G[:]
                A2[x] = True; R2[x] = 1 / c; C2[x] = 0; G2[x] = F(1)
                if A[o]:
                    C2[o] += 1
                rec((A2[0], A2[1], R2[0], R2[1], C2[0], C2[1], G2[0], G2[1]), dep - 1,
                    path + [f"look{'rq'[x]}"])
            if A[x] and R[x] > 0:
                for f in FRACS:
                    s = f * R[x]
                    nd = 1 - s
                    if nd <= 0:
                        best["cross"] = best["cross"] or path + [f"move{'rq'[x]}({f})"]
                        continue
                    R2 = [R[0] / nd, R[1] / nd]
                    R2[x] = (R[x] - s) / nd
                    G2 = [G[0] / nd if A[0] else G[0], G[1] / nd if A[1] else G[1]]
                    rec((A[0], A[1], R2[0], R2[1], C[0], C[1], G2[0], G2[1]), dep - 1,
                        path + [f"move{'rq'[x]}({f})"])
            if A[x] and R[x] == 0:
                A2 = A[:]; G2 = G[:]; C2 = C[:]
                A2[x] = False; G2[x] = F(1); C2[x] = 0
                rec((A2[0], A2[1], R[0], R[1], C2[0], C2[1], G2[0], G2[1]), dep - 1,
                    path + [f"end{'rq'[x]}"])

    rec((False, False, F(0), F(0), 0, 0, F(1), F(1)), depth, [])
    return best


if __name__ == "__main__":
    depth = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    for k in (1, 2, 3):
        c0 = 2 * (k + 2)
        b = explore(k, c0, depth)
        print(f"k={k} c={c0} depth={depth}: min P = {float(b['minP']):.4f} "
              f"(proof bound {1 - 3 / c0:.4f}); max d(look_y)/d(look_x) = {float(b['maxratio']):.4f} "
              f"(proof bound 2); crossing: {b['cross']}")
        assert b["cross"] is None and b["minP"] >= 1 - F(3, c0) and b["maxratio"] <= 2
        # smallest integer c with no crossing within the depth
        for c in range(2, c0 + 1):
            bc = explore(k, c, depth)
            if bc["cross"] is None:
                print(f"   smallest integer c without a crossing in {depth} events: {c} "
                      f"(min P = {float(bc['minP']):.4f}); c={c-1} crosses via "
                      f"{explore(k, c - 1, depth)['cross']}")
                break
