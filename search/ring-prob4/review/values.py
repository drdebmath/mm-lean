"""Referee check 3: worst-case (over all schedulers, fair or not) expected number of Phase I
moves, by value iteration on the independent model; and the FSYNC expected Phase I rounds
(all robots activated each instant; adversary picks only the open directions).
Totals: + 2 (Phase II worst) + (n-5) (Phase III)."""
import sys, itertools
from indep import states, actions, rules


def solve(n, fix, fsync=False):
    T = {}
    for s in states(n):
        R = rules(s, n, fix)
        if R is None:
            continue
        acts = list(actions(s, n, fix))
        if fsync:
            full = tuple(sorted(R))
            acts = [a for a in acts if tuple(a[0]) == full]
        T[s] = [outs for _, outs in acts]
    V = {s: 0.0 for s in T}
    for it in range(200000):
        ch = 0.0
        for s in T:
            best = 0.0
            for outs in T[s]:
                if fsync:   # cost = 1 round per instant
                    v = sum(p * (1 + V.get(t, 0.0)) for p, c, t in outs)
                else:
                    v = sum(p * (c + V.get(t, 0.0)) for p, c, t in outs)
                best = max(best, v)
            ch = max(ch, abs(best - V[s])); V[s] = best
        if ch < 1e-10:
            break
    w = max(V, key=V.get)
    g = tuple((w[(i + 1) % 4] - w[i] - 1) % n for i in range(4))
    return V[w], g


if __name__ == '__main__':
    fix = int(sys.argv[1])
    for n in map(int, sys.argv[2:]):
        v, g = solve(n, fix)
        vf, gf = solve(n, fix, fsync=True)
        print('n=%d fix=%d PhaseI max moves %.4f at gaps %s total %.4f (2n-1=%d) | '
              'FSYNC PhaseI rounds %.4f at %s' % (n, fix, v, g, v + 2 + n - 5, 2 * n - 1, vf, gf),
              flush=True)
