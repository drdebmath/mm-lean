"""Referee's independent adversarial ASYNC simulation of the median algorithm MED.

Written from the report's description only (median_sim.py was not reused).
Exact rational arithmetic throughout.

Model simulated
  * ring of length L, n robots at distinct points, odd n;
  * each robot has its own frame: chirality chi in {+1,-1} and unit scale s > 0
    (optionally both re-drawn at every Look: "variable frames");
    it sees the offsets s * ((chi * (p - p_self)) mod L) of all robots, and the ring length s*L;
  * ASYNC: a Look takes an instantaneous snapshot and fixes a destination; the Move is
    executed later, possibly in many partial steps interleaved with other robots' Looks and
    steps (so robots are seen mid-move and act on stale snapshots); it may be cut short by the
    adversary once it has covered DELTA (non-rigid).
Adversaries: random, all-look-then-move (maximal staleness), starve-one (one robot keeps a
stale decision for a long time), min-step (every move cut at exactly DELTA), and
look-while-moving (Looks are preferentially taken while neighbours are mid-move).
Checks after every event
  * lifted order y_0 < y_1 < ... < y_{n-1} < y_0 + L (no collision, no passing, no wrap);
  * (I1) y_i stays between y_i(0) and tau_i and moves monotonically towards tau_i;
  * (I3) every Look computes, for the looking robot, the target tau_i fixed at time 0,
    and the whole target set it computes equals T(C(0));
  * at the end: all robots idle, configuration uniform, every robot's computed move null.
"""
import random, sys, time
from fractions import Fraction as F


def med_local(rel, Lloc, n):
    """MED in the robot's own frame. rel: sorted offsets (rel[0] = 0 is the robot itself).
    Returns (signed displacement in own frame, median m, local target set)."""
    d = Lloc / n
    rho = [rel[k] - k * d for k in range(n)]
    m = sorted(rho)[n // 2]
    targets = [m + k * d for k in range(n)]
    delta = m - rho[0]                       # rho[0] = 0
    if delta == 0:
        return F(0), m, targets
    if delta > 0:
        free = rel[1] > delta                # first robot ahead is beyond the target
    else:
        free = (Lloc - rel[n - 1]) > -delta  # first robot behind is beyond the target
    return (delta if free else F(0)), m, targets


class Sim:
    def __init__(self, pos, rng, variable_frames=False, delta_min=None):
        self.rng = rng
        self.n = n = len(pos)
        self.L = F(1)
        L = self.L
        # global labelling: sort positions, robot k = k-th in clockwise order
        pos = sorted(pos)
        self.y = list(pos)                    # lifted positions, y_0 < ... < y_{n-1} < y_0 + L
        self.y0 = list(pos)
        d = L / n
        rho = [self.y[k] - k * d for k in range(n)]
        m = sorted(rho)[n // 2]
        self.tau = [m + k * d for k in range(n)]
        self.T0 = sorted((t % L) for t in self.tau)
        self.chi = [rng.choice([1, -1]) for _ in range(n)]
        self.s = [F(rng.randint(1, 9), rng.randint(1, 9)) for _ in range(n)]
        self.variable = variable_frames
        self.DELTA = delta_min if delta_min is not None else d / rng.randint(3, 40)
        self.pending = [None] * n             # [signed global displacement, done]
        self.looks = 0
        self.max_stale = 0
        self.look_time = [0] * n
        self.t = 0
        self.midmove_looks = 0

    def check(self):
        n, L, y = self.n, self.L, self.y
        for k in range(n - 1):
            assert y[k] < y[k + 1], ('order/collision', k)
        assert y[n - 1] < y[0] + L, ('order/collision wrap',)
        for k in range(n):
            lo, hi = min(self.y0[k], self.tau[k]), max(self.y0[k], self.tau[k])
            assert lo <= y[k] <= hi, ('I1 violated', k)

    def look(self, i):
        n, L = self.n, self.L
        if self.variable:
            self.chi[i] = self.rng.choice([1, -1])
            self.s[i] = F(self.rng.randint(1, 9), self.rng.randint(1, 9))
        chi, s = self.chi[i], self.s[i]
        me = self.y[i] % L
        rel = sorted(s * ((chi * ((p % L) - me)) % L) for p in self.y)
        assert rel[0] == 0 and len(set(rel)) == n
        disp, m, targets = med_local(rel, s * L, n)
        # convert the computed target set to global points and compare with T(C(0))
        glob = sorted(((me + chi * t / s) % L) for t in targets)
        assert glob == self.T0, ('target set changed', i)
        # own target: the point at local offset m, must be tau_i
        assert (me + chi * m / s) % L == self.tau[i] % L, ('own target changed', i)
        if any(self.pending[j] is not None and self.pending[j][1] != 0 for j in range(n) if j != i):
            self.midmove_looks += 1
        gdisp = chi * disp / s
        self.looks += 1
        self.look_time[i] = self.t
        self.pending[i] = [gdisp, F(0)] if gdisp != 0 else None
        return gdisp

    def step(self, i, mode):
        """Advance robot i's pending move. mode: 'full', 'rand', 'min'."""
        tot, done = self.pending[i]
        rem = tot - done
        if mode == 'full':
            amt = rem
        elif mode == 'min':
            # creep: small pieces, stop as soon as allowed
            amt = rem if abs(rem) <= self.DELTA / 3 else (self.DELTA / 3) * (1 if rem > 0 else -1)
        else:
            amt = rem * F(self.rng.randint(1, 5), 5)
        self.y[i] += amt
        done += amt
        self.max_stale = max(self.max_stale, self.t - self.look_time[i])
        if done == tot:
            self.pending[i] = None
        else:
            can_stop = abs(done) >= self.DELTA
            stop = can_stop and (mode == 'min' or self.rng.random() < 0.4)
            self.pending[i] = None if stop else [tot, done]
        self.check()

    def quiescent(self):
        if any(p is not None for p in self.pending):
            return False
        n, L = self.n, self.L
        for i in range(n):
            me = self.y[i] % L
            rel = sorted(((p % L) - me) % L for p in self.y)
            if med_local(rel, L, n)[0] != 0:
                return False
        return True

    def uniform(self):
        n, L = self.n, self.L
        ps = sorted(p % L for p in self.y)
        return all((ps[(k + 1) % n] - ps[k]) % L == L / n for k in range(n)) and ps == self.T0


def run(sim, adversary, rng, max_events=200000):
    n = sim.n
    sim.check()
    starve = rng.randrange(n)
    for ev in range(max_events):
        sim.t = ev
        if sim.quiescent():
            return ev
        idle = [i for i in range(n) if sim.pending[i] is None]
        busy = [i for i in range(n) if sim.pending[i] is not None]
        if adversary == 'random':
            i = rng.randrange(n)
            if sim.pending[i] is None:
                sim.look(i)
            else:
                sim.step(i, 'rand')
        elif adversary == 'look_then_move':
            # every idle robot Looks at the same snapshot, then moves run in tiny random steps
            if idle and (not busy or rng.random() < 0.05):
                for i in idle:
                    sim.look(i)
            elif busy:
                sim.step(rng.choice(busy), rng.choice(['rand', 'min']))
            else:
                for i in idle:
                    sim.look(i)
        elif adversary == 'starve':
            # robot `starve` looks once and then keeps its stale decision for ~500 events
            if sim.pending[starve] is not None and ev % 500 != 0 and len(busy) + len(idle) > 1:
                others = [i for i in range(n) if i != starve]
                i = rng.choice(others)
            else:
                i = starve if sim.pending[starve] is not None else rng.randrange(n)
            if sim.pending[i] is None:
                sim.look(i)
                if i != starve and rng.random() < 0.02:
                    starve = i
            else:
                sim.step(i, 'rand')
        elif adversary == 'min_step':
            i = rng.randrange(n)
            if sim.pending[i] is None:
                sim.look(i)
            else:
                sim.step(i, 'min')
        elif adversary == 'look_while_moving':
            # prefer Looks of idle robots whose neighbour is mid-move
            cand = [i for i in idle if sim.pending[(i + 1) % n] is not None
                    or sim.pending[(i - 1) % n] is not None]
            if cand and rng.random() < 0.7:
                sim.look(rng.choice(cand))
            elif busy:
                sim.step(rng.choice(busy), 'min' if rng.random() < 0.5 else 'rand')
            else:
                sim.look(rng.randrange(n))
        else:
            raise ValueError(adversary)
    raise AssertionError('no quiescence within budget')


# ---------- starting configurations (on [0,1)) ----------
def rand_start(n, rng, den=10**6):
    while True:
        pts = sorted({F(rng.randrange(den), den) for _ in range(n)})
        if len(pts) == n:
            return pts


def mirror_start(n, rng):
    """odd n, axis through robot at 0: pairs at +-a_k."""
    while True:
        a = sorted({F(rng.randrange(1, 10**5), 2 * 10**5 + 1) for _ in range((n - 1) // 2)})
        if len(a) == (n - 1) // 2:
            return sorted([F(0)] + a + [1 - x for x in a])


def rotational_start(n, p, rng):
    """rotational symmetry of order p | n."""
    q = n // p
    while True:
        base = sorted({F(rng.randrange(10**5), 10**5 * p) for _ in range(q)})
        if len(base) == q:
            return sorted(b + F(k, p) for b in base for k in range(p))


def cluster_start(n, rng):
    """all robots inside a tiny arc: residues spread close to L - d."""
    eps = F(1, 10**4)
    return sorted({eps * F(k, n) + F(rng.randrange(10), 10**7) * 0 for k in range(n)})


def near_uniform_start(n, rng):
    pts = [F(k, n) for k in range(n)]
    j = rng.randrange(n)
    pts[j] += F(rng.choice([-1, 1]) * rng.randint(1, 99), 100 * n)
    return sorted(p % 1 for p in pts)


def ties_start(n, rng):
    """many equal residues: blocks of uniform spacing with different offsets."""
    d = F(1, n)
    k = rng.randint(1, n - 1)
    off = F(rng.randint(1, 99), 100) * d
    pts = [i * d for i in range(k)] + [i * d + off for i in range(k, n)]
    return sorted(set(p % 1 for p in pts))


def half_ring_start(n, rng):
    """robots crowded on one half, with a median robot far from many targets."""
    return sorted({F(k, 2 * n) + F(rng.randrange(1, 100), 10**6) for k in range(n)})


def main():
    rng = random.Random(20261021)
    t0 = time.time()
    adversaries = ['random', 'look_then_move', 'starve', 'min_step', 'look_while_moving']
    stats = {}
    total = 0
    for n in [3, 5, 7, 9, 11]:
        gens = [('random', lambda: rand_start(n, rng)),
                ('mirror', lambda: mirror_start(n, rng)),
                ('cluster', lambda: cluster_start(n, rng)),
                ('near_uniform', lambda: near_uniform_start(n, rng)),
                ('ties', lambda: ties_start(n, rng)),
                ('half_ring', lambda: half_ring_start(n, rng))]
        for p in [3, 5]:
            if n % p == 0 and n != p:
                gens.append((f'rot{p}', lambda p=p: rotational_start(n, p, rng)))
        reps = 6 if n <= 7 else 3
        for gname, g in gens:
            for adv in adversaries:
                for var in (False, True):
                    for _ in range(reps):
                        pos = g()
                        if len(pos) != n:
                            continue
                        sim = Sim(pos, rng, variable_frames=var)
                        ev = run(sim, adv, rng)
                        assert sim.uniform(), ('not uniform at quiescence', n, gname, adv)
                        key = (n, gname)
                        s = stats.setdefault(key, [0, 0, 0, 0])
                        s[0] += 1
                        s[1] = max(s[1], ev)
                        s[2] += sim.midmove_looks
                        s[3] = max(s[3], sim.max_stale)
                        total += 1
    for (n, g), (runs, mx, mid, stale) in sorted(stats.items()):
        print(f'n={n:2d} start={g:12s} runs={runs:3d} max_events={mx:6d} '
              f'mid-move Looks={mid:6d} max staleness={stale}')
    print(f'TOTAL runs={total}, all uniform, no violation; {time.time() - t0:.1f}s')


if __name__ == '__main__':
    main()
