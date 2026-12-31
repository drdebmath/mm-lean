"""Simulation of V^one_32 [Bramas2023Chirality, Figs. 6, 7, 9] in the model of
Assemble/LuminousGridPerpetual.lean (phi = 1, common chirality, FSYNC, towers allowed).
Directions: 0 = N (row-1), 1 = E (col+1), 2 = S (row+1), 3 = W (col-1); rot k d = d + k.
The leader's rules are written relative to its back b (direction of F): ahead a = b+2,
left = a+3 (= b+1), right = a+1 (= b+3)."""
import itertools, sys
VEC = [(-1, 0), (0, 1), (1, 0), (0, -1)]
F, L, R = 'F', 'L', 'R'

def nbr(m, n, p, d):
    q = (p[0] + VEC[d][0], p[1] + VEC[d][1])
    return q if 0 <= q[0] < m and 0 <= q[1] < n else None

def cell(m, n, conf, p, d):
    q = nbr(m, n, p, d)
    if q is None: return 'wall'
    cs = [c for (pos, c) in conf if pos == q]
    if not cs: return 'empty'
    if len(cs) == 1: return cs[0]
    return 'other'

def leader_rule(col, A, Lt, Rt):
    """returns (new colour, relative turn) where turn in {'a','l','r'} or None (undefined)"""
    E, W = 'empty', 'wall'
    if col == L:
        if A == E and Rt == E: return (L, 'a')
        if A == W and Lt == E and Rt == E: return (L, 'l')
        if Rt == W and Lt == E: return (R, 'l')
        if A == W and Lt == W and Rt == E: return (R, 'r')
    if col == R:
        if A == E and Lt == E: return (R, 'a')
        if A == W and Lt == E and Rt == E: return (R, 'r')
        if Lt == W and Rt == E: return (L, 'r')
        if A == W and Rt == W and Lt == E: return (L, 'l')
    return None

def world_step(m, n, conf):
    """conf: list of (pos, colour); returns new conf or raises if undefined"""
    out = []
    for i, (p, col) in enumerate(conf):
        nb = [cell(m, n, conf, p, d) for d in range(4)]
        robots = [d for d in range(4) if nb[d] in (F, L, R, 'other')]
        if len(robots) != 1: raise ValueError('not adjacent %s' % conf)
        b = robots[0]
        if col == F:
            d = b; nc = F
        else:
            if nb[b] != F: raise ValueError('leader sees no F')
            a = (b + 2) % 4
            res = leader_rule(col, nb[a], nb[(a + 3) % 4], nb[(a + 1) % 4])
            if res is None: raise ValueError('undefined %s at %s' % (conf, p))
            nc, t = res
            d = {'a': a, 'l': (a + 3) % 4, 'r': (a + 1) % 4}[t]
        q = nbr(m, n, p, d)
        out.append((q if q is not None else p, nc))
    return out

def check(m, n, start, maxT=100000):
    conf = start; seen = {}; t = 0; visits = []
    while True:
        key = tuple(conf)
        if key in seen: break
        seen[key] = t; visits.append(conf)
        if conf[0][0] == conf[1][0]: return ('tower', t)
        conf = world_step(m, n, conf); t += 1
    t0 = seen[key]
    cyc = visits[t0:]
    covered = {p for c in cyc for (p, _) in c}
    ok = len(covered) == m * n
    return ('ok' if ok else 'miss', t0, len(cyc), m * n - len(covered))

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    bad = {}
    for m in range(2, N + 1):
        for n in range(2, N + 1):
            for p in itertools.product(range(m), range(n)):
                for d in range(4):
                    q = nbr(m, n, p, d)
                    if q is None: continue
                    for lc in (L, R):
                        st = [(p, F), (q, lc)]
                        try:
                            r = check(m, n, st)
                        except ValueError as e:
                            r = ('undef',)
                        if r[0] != 'ok':
                            bad.setdefault((m, n), []).append((p, q, lc, r))
    tot = sum(len(v) for v in bad.values())
    print('bad starts:', tot)
    for k in sorted(bad)[:20]:
        print(k, len(bad[k]), bad[k][:3])
