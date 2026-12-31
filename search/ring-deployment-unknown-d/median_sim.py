"""ASYNC simulation of the median algorithm (odd n, unoriented ring, unlimited visibility).

Exact rational arithmetic. Each robot has a private chirality (+1/-1) and computes its move
in its own frame (positions relative to itself, mirrored if chirality = -1). The scheduler
interleaves Look and Move events at random; a Move may be split into several partial steps
(robots are seen mid-move) and may be stopped early (non-rigid, but at least DELTA).
Checks: robots never meet or pass each other, all robots compute the same global targets,
and the run ends in an exact uniform configuration with no robot wanting to move.
"""
import random, sys
from fractions import Fraction as F

def local_move(rel, n, L):
    """rel: sorted clockwise offsets (in the robot's own frame) of all robots, rel[0] = 0 (itself).
    Returns the signed displacement (own frame) of the robot at offset 0, or 0 if blocked."""
    d = L / n
    rho = [rel[i] - i * d for i in range(n)]
    med = sorted(rho)[n // 2]
    delta = med - rho[0]
    if delta == 0:
        return F(0)
    # clear-path check: successor (offset rel[1]) if moving forward, predecessor (rel[n-1]-L) if backward
    if delta > 0 and rel[1] <= delta:
        return F(0)
    if delta < 0 and rel[n - 1] - L >= delta:
        return F(0)
    return delta

def view(pos, i, chir, L):
    n = len(pos)
    rel = sorted(((chir * (p - pos[i])) % L) for p in pos)
    return rel

def run(n, seed, steps=20000):
    rng = random.Random(seed)
    L = F(rng.randint(n, 10 * n))
    pos = sorted(F(rng.randint(0, 10**6), 10**6) * L for _ in range(n))
    if len(set(pos)) < n:
        return None
    chir = [rng.choice([1, -1]) for _ in range(n)]
    DELTA = L / (n * rng.randint(5, 50))
    pending = [None] * n   # remaining global displacement of an ongoing move
    for step in range(steps):
        i = rng.randrange(n)
        if pending[i] is None:
            v = view(pos, i, chir[i], L)
            m = chir[i] * local_move(v, n, L)
            pending[i] = (m, F(0)) if m != 0 else None  # (total, done); a null move ends the cycle
        else:
            tot, done = pending[i]
            rem = tot - done
            if rem == 0:
                pending[i] = None
                continue
            # move a random part of the remaining distance; may stop early if done >= DELTA
            frac = F(rng.randint(1, 4), 4)
            stepd = rem * frac
            old = pos[i]
            pos[i] = (pos[i] + stepd) % L
            done += stepd
            if done != tot and abs(done) >= DELTA and rng.random() < 0.3:
                pending[i] = None  # adversary stops the robot
            else:
                pending[i] = (tot, done) if done != tot else None
            # order / collision check: cyclic order of robots must not change
            # (robots move by less than the gap to the next robot in the direction of motion)
            others = [p for j, p in enumerate(pos) if j != i]
            if pos[i] in others:
                return ('collision', step)
        # check order preservation via labels
        order = sorted(range(n), key=lambda j: pos[j])
        k = order.index(0)
        cyc = order[k:] + order[:k]
        if step == 0:
            base = cyc
        elif cyc != base:
            return ('order changed', step)
        if step % 25 == 0 and all(p is None for p in pending):
            d = L / n
            ps = sorted(pos)
            if all(ps[j + 1] - ps[j] == d for j in range(n - 1)):
                # everyone frozen?
                if all(local_move(view(pos, j, chir[j], L), n, L) == 0 for j in range(n)):
                    return ('uniform', step)
    return ('timeout', steps)

def target_set(pos, n, L):
    """Global target positions computed from the true configuration (frame-free check)."""
    i0 = min(range(n), key=lambda j: pos[j])
    rel = sorted((p - pos[i0]) % L for p in pos)
    d = L / n
    rho = [rel[i] - i * d for i in range(n)]
    med = sorted(rho)[n // 2]
    return sorted(((pos[i0] + med + i * d) % L) for i in range(n))

def run_from(pos, L, seed, steps=20000):
    """Like run(), from a given start; also checks that the target set never changes."""
    rng = random.Random(seed)
    n = len(pos)
    chir = [rng.choice([1, -1]) for _ in range(n)]
    DELTA = L / (n * rng.randint(5, 50))
    T0 = target_set(pos, n, L)
    order = sorted(range(n), key=lambda j: pos[j])
    k = order.index(0)
    base = order[k:] + order[:k]
    pending = [None] * n
    for step in range(steps):
        i = rng.randrange(n)
        if pending[i] is None:
            m = chir[i] * local_move(view(pos, i, chir[i], L), n, L)
            if target_set(pos, n, L) != T0:
                return ('target changed', step)
            pending[i] = (m, F(0)) if m != 0 else None
        else:
            tot, done = pending[i]
            stepd = (tot - done) * F(rng.randint(1, 4), 4)
            pos[i] = (pos[i] + stepd) % L
            done += stepd
            if done != tot and abs(done) >= DELTA and rng.random() < 0.3:
                pending[i] = None
            else:
                pending[i] = (tot, done) if done != tot else None
            if len(set(pos)) < n:
                return ('collision', step)
            order = sorted(range(n), key=lambda j: pos[j])
            k = order.index(0)
            if order[k:] + order[:k] != base:
                return ('order changed', step)
        if all(p is None for p in pending) and sorted(pos) == T0:
            return ('uniform', step)
    return ('timeout', steps)

def symmetric_starts(n, rng):
    L = F(n * 12)
    starts = []
    # one line of symmetry through robot 0 (n odd): robot at 0, pairs at +-x
    xs = sorted(set(F(rng.randint(1, 10**4 - 1), 10**4) * (L / 2) for _ in range((n - 1) // 2)))
    if len(xs) == (n - 1) // 2:
        starts.append(sorted([F(0)] + xs + [L - x for x in xs]))
    # rotational symmetry of order p (p | n) with random pattern
    for p in [q for q in range(3, n + 1, 2) if n % q == 0 and q < n]:
        k = n // p
        pat = sorted(set(F(rng.randint(0, 10**4 - 1), 10**4) * (L / p) for _ in range(k)))
        if len(pat) == k:
            starts.append(sorted(x + j * L / p for j in range(p) for x in pat))
    return L, starts

def symmetric_tests(trials=20):
    stats = {}
    for n in [3, 5, 7, 9, 15]:
        rng = random.Random(n)
        for t in range(trials):
            L, starts = symmetric_starts(n, rng)
            for s in starts:
                r = run_from(list(s), L, 7 * t + n)
                stats[(n, r[0])] = stats.get((n, r[0]), 0) + 1
    for k in sorted(stats):
        print('symmetric', k, stats[k])

def random_target_tests(runs=100):
    st = {}
    for n in [3, 5, 7, 9, 11, 13]:
        for sd in range(runs):
            rng = random.Random(sd * 31 + n)
            L = F(rng.randint(n, 10 * n))
            pos = sorted(set(F(rng.randint(0, 10**6), 10**6) * L for _ in range(n)))
            if len(pos) < n:
                continue
            r = run_from(pos, L, sd)
            st[(n, r[0])] = st.get((n, r[0]), 0) + 1
    for k in sorted(st):
        print('random+target-check', k, st[k])

if __name__ == '__main__':
    stats = {}
    for n in [3, 5, 7, 9, 11]:
        for seed in range(int(sys.argv[1]) if len(sys.argv) > 1 else 40):
            r = run(n, 1000 * n + seed)
            if r is None:
                continue
            stats.setdefault((n, r[0]), 0)
            stats[(n, r[0])] += 1
    for k in sorted(stats):
        print('random', k, stats[k])
    random_target_tests(100)
    symmetric_tests(20)
