"""Mutation tests: the checker in med_adversary.py must catch broken variants of MED.

  M1  no free-path check (move to target regardless)          -> expect order/collision or I1
  M2  mean residue instead of median (ASYNC)                   -> expect 'target set changed'
  M3  even n, lower median                                     -> expect 'target set changed'
  M4  free path checked only up to (not including) the target  -> expect a violation
"""
import random
from fractions import Fraction as F
import med_adversary as M

orig = M.med_local


def m1(rel, Lloc, n):
    d = Lloc / n
    rho = [rel[k] - k * d for k in range(n)]
    m = sorted(rho)[n // 2]
    return m, m, [m + k * d for k in range(n)]


def m2(rel, Lloc, n):
    d = Lloc / n
    rho = [rel[k] - k * d for k in range(n)]
    m = sum(rho) / n
    targets = [m + k * d for k in range(n)]
    delta = m
    if delta == 0:
        return F(0), m, targets
    free = rel[1] > delta if delta > 0 else (Lloc - rel[n - 1]) > -delta
    return (delta if free else F(0)), m, targets


def m4(rel, Lloc, n):
    d = Lloc / n
    rho = [rel[k] - k * d for k in range(n)]
    m = sorted(rho)[n // 2]
    targets = [m + k * d for k in range(n)]
    delta = m
    if delta == 0:
        return F(0), m, targets
    free = rel[1] >= delta if delta > 0 else (Lloc - rel[n - 1]) >= -delta
    return (delta if free else F(0)), m, targets


def trial(fn, ns, label, runs=60):
    M.med_local = fn
    rng = random.Random(7)
    caught = {}
    for r in range(runs):
        n = rng.choice(ns)
        gen = rng.choice([M.rand_start, M.mirror_start, M.half_ring_start, M.cluster_start]) \
            if n % 2 else M.rand_start
        pos = gen(n, rng)
        sim = M.Sim(pos, rng, variable_frames=False)
        try:
            M.run(sim, rng.choice(['random', 'look_while_moving', 'look_then_move']), rng,
                  max_events=20000)
            if not sim.uniform():
                caught['not uniform'] = caught.get('not uniform', 0) + 1
        except AssertionError as e:
            k = str(e.args[0][0] if e.args and isinstance(e.args[0], tuple) else e)
            caught[k] = caught.get(k, 0) + 1
    M.med_local = orig
    print(f'{label}: {runs} runs, failures caught: {caught}')


if __name__ == '__main__':
    trial(m1, [5, 7, 9], 'M1 no free-path check')
    trial(m2, [5, 7, 9], 'M2 mean residue (ASYNC)')
    trial(orig, [4, 6, 8], 'M3 even n, lower median')
    trial(m4, [3, 5, 7], 'M4 target not required free (ties at target)')
    trial(orig, [3, 5, 7, 9], 'control: MED itself')
