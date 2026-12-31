"""Referee's independent re-implementation of Measure-and-Assign (MA) in the full
synchronous Communicate-Compute-Move model, one state machine per agent.

Each agent's rule is the pure function `step(state, colocated_states, ports)`; the
engine only (a) groups agents by node, (b) tells each agent which of N/E/S/W exist
at its node, (c) applies moves and rejects a move through a missing port.  Agents
never see W, H, v, n or absolute coordinates.

Checks per instance: every agent terminated; final configuration dispersed; no
illegal move; T >= r*(v,k) and T <= 9 r*(v,k), r* computed by brute force on the
grid (independent of the agents' formula); every stored integer <= 9k (ids <= k^2),
i.e. O(log k) bits.
"""
import sys, random, functools, time

DV = {'N': (0, 1), 'E': (1, 0), 'S': (0, -1), 'W': (-1, 0)}
OPP = {'N': 'S', 'S': 'N', 'E': 'W', 'W': 'E'}
ORDER = ['E', 'W', 'N', 'S']


def ball_count(c, t):
    """|{(a,b): |a|+|b|<=t, -cW<=a<=cE, -cS<=b<=cN}|, by columns (closed form)."""
    tot = 0
    for a in range(-min(c['W'], t), min(c['E'], t) + 1):
        h = t - abs(a)
        tot += min(c['N'], h) + min(c['S'], h) + 1
    return tot


@functools.lru_cache(maxsize=None)
def decide(cE, cW, cN, cS, r, k):
    """Pure local computation at a decision: None, or (t*, list of target offsets)."""
    c = {'E': cE, 'W': cW, 'N': cN, 'S': cS}
    if ball_count(c, r) < k:
        return None
    t = 0
    while ball_count(c, t) < k:
        t += 1
    lst = []
    for d in range(t + 1):
        for a in range(-d, d + 1):
            for b in sorted({d - abs(a), abs(a) - d}):
                if -cW <= a <= cE and -cS <= b <= cN:
                    lst.append((a, b))
    return t, tuple(lst)


def step(s, others, ports):
    """One CCM cycle of one agent. s: dict (own state). others: states on node
    (including own). ports: set of existing ports. Returns (new_state, move|None)."""
    s = dict(s)
    if s['mode'] == 'done':
        return s, None
    s['rnd'] += 1
    if s['mode'] == 'init':                     # round 0: count and rank
        ids = sorted(o['id'] for o in others)
        s['k'] = len(ids); s['rank'] = ids.index(s['id']) + 1
        if s['k'] == 1:
            s['mode'] = 'done'; return s, None
        s['team'] = ORDER[s['rank'] % 4] if s['k'] >= 4 else None
        s['i'] = 0; s['c'] = {}
        return start_phase(s, ports)
    if s['mode'] == 'walk':
        return walk(s)
    if s['mode'] == 'phase':
        return phase(s, others, ports)
    raise RuntimeError


def start_phase(s, ports):
    r = 2 ** s['i']
    s['mode'] = 'phase'; s['out'] = 0; s['dirs'] = [s['team']] if s['team'] else list(ORDER)
    s['back'] = False; s['c'] = {}; s['left'] = 2 * r   # rounds left in phase (k>=4)
    return phase_move(s, ports)


def phase_move(s, ports):
    r = 2 ** s['i']
    D = s['dirs'][0] if s['dirs'] else None
    if D is not None:
        if not s['back'] and s['out'] < r and D in ports:
            s['out'] += 1; mv = D
        else:
            if not s['back']:
                s['back'] = True; s['c'][D] = s['out']
            if s['out'] > 0:
                s['out'] -= 1; mv = OPP[D]
                if s['out'] == 0:               # back on v at the end of this round
                    s['dirs'] = s['dirs'][1:]; s['back'] = False
            else:
                mv = None
                s['dirs'] = s['dirs'][1:]; s['back'] = False
                if s['team'] is None:           # small group: next direction now
                    return phase_move(s, ports)
    else:
        mv = None
    if s['team'] is not None:
        s['left'] -= 1
    return s, mv


def phase(s, others, ports):
    finished = (s['left'] == 0) if s['team'] else (not s['dirs'])
    if not finished:
        return phase_move(s, ports)
    # decision round: everybody is on v; read the four measurements
    c = {}
    for o in others:
        c.update(o['c'])
    assert set(c) == set(ORDER), "a team's measurement is missing"
    r = 2 ** s['i']
    res = decide(c['E'], c['W'], c['N'], c['S'], r, s['k'])
    if res is None:
        s['i'] += 1
        return start_phase(s, ports)
    t, lst = res
    s['tgt'] = list(lst[s['rank'] - 1]); s['mode'] = 'walk'; s['c'] = {}
    return walk(s)


def walk(s):
    a, b = s['tgt']
    if a:
        mv = 'E' if a > 0 else 'W'; s['tgt'][0] -= 1 if a > 0 else -1
    elif b:
        mv = 'N' if b > 0 else 'S'; s['tgt'][1] -= 1 if b > 0 else -1
    else:
        s['mode'] = 'done'; return s, None
    if s['tgt'] == [0, 0]:
        s['mode'] = 'done'                       # knows it arrives this round
    return s, mv


def rstar(W, H, v, k):
    cnt = {}
    for x in range(W):
        for y in range(H):
            d = abs(x - v[0]) + abs(y - v[1]); cnt[d] = cnt.get(d, 0) + 1
    t = acc = 0
    while True:
        acc += cnt.get(t, 0)
        if acc >= k:
            return t
        t += 1


def run(W, H, v, k, rng):
    ids = rng.sample(range(1, k * k + 2), k)
    S = [dict(id=x, mode='init', rnd=0, c={}) for x in ids]
    P = [v] * k
    T = 0; rnd = 0; maxint = 0
    while any(s['mode'] != 'done' for s in S):
        groups = {}
        for j, p in enumerate(P):
            groups.setdefault(p, []).append(S[j])
        newS, newP = [], []
        for j, s in enumerate(S):
            p = P[j]
            ports = {D for D, (dx, dy) in DV.items() if 0 <= p[0] + dx < W and 0 <= p[1] + dy < H}
            ns, mv = step(s, groups[p], ports)
            if mv is not None:
                assert mv in ports, "move through a missing port"
                p = (p[0] + DV[mv][0], p[1] + DV[mv][1]); T = rnd + 1
            newS.append(ns); newP.append(p)
            for key in ('rnd', 'out', 'left', 'i', 'k', 'rank'):
                if key in ns:
                    maxint = max(maxint, abs(ns[key]) if key != 'i' else 2 ** ns[key])
            for val in ns.get('c', {}).values():
                maxint = max(maxint, val)
            if 'tgt' in ns:
                maxint = max(maxint, abs(ns['tgt'][0]), abs(ns['tgt'][1]))
        S, P = newS, newP
        rnd += 1
        assert rnd < 10 ** 5
    assert len(set(P)) == k and all(0 <= x < W and 0 <= y < H for x, y in P)
    rs = rstar(W, H, v, k)
    assert T >= rs, (W, H, v, k, T, rs)
    assert T <= 9 * rs, (W, H, v, k, T, rs)
    assert maxint <= 9 * k + 2, (W, H, v, k, maxint)   # O(log k) bits
    return T, rs, rnd


def ks_sample(n):
    s = {1, 2, 3, 4, 5, 6, 7, 8, n, n - 1, (n + 1) // 2, max(1, n // 8), max(1, n // 3)}
    return sorted(x for x in s if 1 <= x <= n)


def main(mode):
    rng = random.Random(1)
    t0 = time.time(); n_inst = 0; worst = (0, None); worst4 = (0, None)
    if mode == 'all':           # exhaustive: every W<=H<=6, every root, every k
        grids = [(W, H) for W in range(1, 7) for H in range(W, 7)]
        kfun = lambda n: range(1, n + 1)
    else:                       # every W<=12, H in a spread up to 40, every root, sampled k
        grids = [(W, H) for W in range(1, 13) for H in sorted({W, 12, 25, 40}) if H >= W]
        kfun = ks_sample
    for W, H in grids:
        for x in range(W):
            for y in range(H):
                ks = kfun(W * H)
                if mode != 'all' and W * H > 60:
                    # large k (> n/8) costs O(k r*) per instance: large k only at the four corners,
                    # the centre and two edge midpoints; small k (<= max(8, n/8)) at every root
                    if (x, y) not in {(0, 0), (W - 1, 0), (0, H - 1), (W - 1, H - 1),
                                      (W // 2, H // 2), (0, H // 2), (W // 2, 0)}:
                        ks = [kk for kk in ks if kk <= max(8, W * H // 8)]
                for k in ks:
                    T, rs, _ = run(W, H, (x, y), k, rng)
                    # also the transposed grid (H x W): orientation of the short axis
                    T2, rs2, _ = run(H, W, (y, x), k, rng)
                    n_inst += 2
                    for TT, r in ((T, rs), (T2, rs2)):
                        if r:
                            if TT / r > worst[0]: worst = (TT / r, (W, H, (x, y), k))
                            if k >= 4 and TT / r > worst4[0]: worst4 = (TT / r, (W, H, (x, y), k))
        print(f"  {W}x{H} done, {n_inst} instances, {time.time() - t0:.0f}s", flush=True)
    print(f"mode={mode}: {n_inst} instances OK, max T/r* = {worst[0]:.3f} at {worst[1]}, "
          f"k>=4: {worst4[0]:.3f} at {worst4[1]}; {time.time() - t0:.0f}s")


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else 'sample')
