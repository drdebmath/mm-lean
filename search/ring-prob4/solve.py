"""Exact (to 1e-10) expected costs of Phase I under several schedulers, plus Phases II-III.
  worst-moves : adversary (any nonempty subset of enabled robots, any direction choice)
                maximises expected number of moves until a 4-segment.
  fsync-steps : every robot activated at every instant (rounds = instants); adversary picks
                directions (max).
  seq-steps   : random sequential scheduler (one robot chosen uniformly per instant), random
                direction choices; counts instants.
Phase II costs at most 2 moves (adversary) / 2 instants (FSYNC), Phase III exactly n-5 moves.
"""
import sys, itertools
from phase1 import *

def build(n):
    S = [g for g in states(n)]
    T = {}
    for g in S:
        en = enabled(g)
        T[g] = None if en is None else actions(g)
    return S, T

def worst_moves(n, S, T, tol=1e-11):
    V = {g: 0.0 for g in S}
    for it in range(100000):
        delta = 0
        for g in S:
            if T[g] is None: continue
            best = max(sum(p * (c + V[s]) for p, c, s in a) for a in T[g])
            delta = max(delta, abs(best - V[g])); V[g] = best
        if delta < tol: return V, it
        if max(V.values()) > 1e6: raise RuntimeError('diverges')
    raise RuntimeError('no conv')

def fsync_actions(g):
    en = enabled(g)
    acts = []
    for dirs in itertools.product(*[e[2] for e in en]):
        dist = {}
        tries = [k for k, e in enumerate(en) if e[1] == 'try']
        for coins in itertools.product((0, 1), repeat=len(tries)):
            p = 0.5 ** len(tries)
            mv = [(en[k][0], dirs[k]) for k in range(len(en)) if en[k][1] == 'det' or coins[tries.index(k)]]
            ng = canon(apply(g, mv)) if mv else canon(g)
            dist[ng] = dist.get(ng, 0) + p
        acts.append([(p, 1, s) for s, p in dist.items()])
    return acts

def seq_actions(g):
    en = {e[0]: e for e in enabled(g)}
    dist = {}
    for i in range(4):
        if i not in en:
            dist[canon(g)] = dist.get(canon(g), 0) + 0.25; continue
        _, kind, dirs = en[i]
        for d in dirs:
            p = 0.25 / len(dirs)
            if kind == 'try':
                dist[canon(g)] = dist.get(canon(g), 0) + p / 2; p /= 2
            s = canon(apply(g, [(i, d)]))
            dist[s] = dist.get(s, 0) + p
    return [[(p, 1, s) for s, p in dist.items()]]

def solve_with(S, actfun, tol=1e-11):
    A = {g: (None if enabled(g) is None else actfun(g)) for g in S}
    V = {g: 0.0 for g in S}
    for it in range(1000000):
        delta = 0
        for g in S:
            if A[g] is None: continue
            best = max(sum(p * (c + V[s]) for p, c, s in a) for a in A[g])
            delta = max(delta, abs(best - V[g])); V[g] = best
        if delta < tol: return V
    raise RuntimeError

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    print('n  states  worstPhaseI argmax  | total worst moves  /n | fsync PhaseI max, total rounds /n | seq PhaseI max instants')
    for n in range(lo, hi + 1):
        S, T = build(n)
        V, it = worst_moves(n, S, T)
        gm = max(S, key=lambda g: V[g])
        F = solve_with(S, fsync_actions)
        gf = max(S, key=lambda g: F[g])
        Q = solve_with(S, seq_actions)
        tot = V[gm] + 2 + n - 5
        totf = F[gf] + 2 + n - 5
        print(n, len(S), round(V[gm], 6), gm, '|', round(tot, 4), round(tot / n, 4), '|',
              round(F[gf], 6), gf, round(totf, 4), round(totf / n, 4), '|', round(max(Q.values()), 4), flush=True)
