"""Adversarial local search with the referee's evaluator.  Lanes are random cyclic waypoint
lists (positions in [0,1], unit speed, optional waits), mixing deep and shallow bounces.
mode 'full': minimise max_b mu_b over a level grid;  mode 'g3': minimise max over {1/8,1/2,7/8}
(the only levels Theorem G's certificate uses)."""
import sys, random, time
import numpy as np
from rev import waypoints, mu_level

def period(l): return sum(dt for _, dt in l)

def mk(pos_list, waits):
    out = []; prev = pos_list[-1]
    for p, w in zip(pos_list, waits):
        out.append((p, abs(p - prev) + w)); prev = p
    return out

def evalpair(A, B, phi, levels, K=5):
    l1 = mk(*A); l2 = mk(*B)
    P1, P2 = period(l1), period(l2)
    if P2 < P1: l2 = l2[:-1] + [(l2[-1][0], l2[-1][1] + P1 - P2)]
    elif P1 < P2: l1 = l1[:-1] + [(l1[-1][0], l1[-1][1] + P2 - P1)]
    P = max(P1, P2)
    if P < 1e-9: return 1e9
    w1 = waypoints(l1, 5, 0.0); w2 = waypoints(l2, 5, -P + (phi % P))
    worst = 0
    for b in levels:
        m = mu_level([w1, w2], b, K, P, 2 * P)
        worst = max(worst, m)
        if worst > 50: break
    return worst

def rand_lane(rng):
    n = rng.randint(4, 10)
    pos = []; cur = 0.0
    for _ in range(n):
        r = rng.random()
        if r < 0.35: p = 1.0 - cur if cur in (0.0, 1.0) else rng.choice([0.0, 1.0])
        elif r < 0.55: p = cur if cur in (0.0,1.0) else rng.choice([0.0,1.0])  # becomes wait / boundary
        else: p = rng.random()
        pos.append(p); cur = p
    pos[-1] = 0.0
    waits = [0.0 if rng.random() < 0.8 else rng.random() * 0.3 for _ in pos]
    return [pos, waits]

def mutate(L, rng):
    pos, waits = list(L[0]), list(L[1])
    r = rng.random(); i = rng.randrange(len(pos))
    if r < 0.4 and 0 < pos[i] < 1: pos[i] = min(max(pos[i] + rng.gauss(0, 0.05), 0.001), 0.999)
    elif r < 0.55: waits[i] = max(0.0, waits[i] + rng.gauss(0, 0.05))
    elif r < 0.7 and len(pos) < 14: pos.insert(i, rng.random()); waits.insert(i, 0.0)
    elif r < 0.8 and len(pos) > 3: del pos[i]; del waits[i]
    elif r < 0.9: pos[i] = rng.choice([0.0, 1.0, rng.random()])
    else: waits[i] = 0.0
    pos[-1] = pos[-1] if pos[-1] in (0.0, 1.0) else 0.0
    return [pos, waits]

def run(seed, secs, mode):
    rng = random.Random(seed)
    if mode == 'g3': levels = [0.125, 0.5, 0.875]
    else: levels = list((np.arange(48) + 0.5) / 48 + 1e-7) + [0.5, 0.01, 0.99]
    best = (1e9, None); t0 = time.time(); n = 0
    while time.time() - t0 < secs:
        A = rand_lane(rng); tie = rng.random()
        B = rand_lane(rng) if tie < 0.5 else [[1 - p for p in A[0]], list(A[1])] if tie < 0.75 else [list(A[0]), list(A[1])]
        phi = rng.random() * 6
        cur = evalpair(A, B, phi, levels); n += 1
        for it in range(150):
            if time.time() - t0 > secs: break
            A2, B2, phi2 = A, B, phi
            r = rng.random()
            if r < 0.4: A2 = mutate(A, rng)
            elif r < 0.8: B2 = mutate(B, rng)
            else: phi2 = phi + rng.gauss(0, 0.1)
            v = evalpair(A2, B2, phi2, levels); n += 1
            if v <= cur: A, B, phi, cur = A2, B2, phi2, v
            if cur < 2.5: print('LOW', cur, A, B, phi, flush=True)
        if cur < best[0]:
            best = (cur, (A, B, phi)); print('new best', round(cur, 5), flush=True)
    print('evaluations', n)
    return best

if __name__ == '__main__':
    seed, secs, mode = int(sys.argv[1]), float(sys.argv[2]), sys.argv[3]
    v, (A, B, phi) = run(seed, secs, mode)
    print('BEST', v); print('A', A); print('B', B); print('phi', phi)
    fine = list((np.arange(400) + 0.5) / 400 + 1e-7) + [0.5]
    print('re-evaluated on 401 levels:', evalpair(A, B, phi, fine))
    print('three levels:', evalpair(A, B, phi, [0.125, 0.5, 0.875]))
