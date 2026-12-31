"""Sanity checks of refsim.py (mutations must fail; Algorithm 2's own 3-robot starts must pass
fault-free), exact termination times per crash for PAIRS/PAIRS+R4 up to n=200, and the weak-
multiplicity variant."""
import sys, refsim
from refsim import make_rules, explore
P = ((0, 1, 2, 3), ('G', 'W', 'W', 'G'))
# 1. mutations
for name, rs in [('PAIRS minus GWW', ['0GW', '0WG']), ('PAIRS minus 0WG', ['0GW', 'GWW'])]:
    bad = [n for n in range(6, 30) if explore(n, make_rules(rs), P)['fails']]
    print(name, ': failing n =', bad[:5], '...' if bad else '(NONE - simulator too weak!)')
# 2. Algorithm 2 with 3 robots from its own starts, fault-free and with one crash
A2 = make_rules(['0GW', '0WG', '0WW', 'GWW', 'GWG'])
for st in [((0, 1, 2), ('W', 'W', 'W')), ((0, 1, 2), ('G', 'W', 'W')), ((0, 1, 2), ('G', 'W', 'G'))]:
    ff = [n for n in range(3, 40) if explore(n, A2, st, max_crash=0)['fails']]
    cr = [n for n in range(6, 40) if explore(n, A2, st, max_crash=1)['fails']]
    print('Alg2 3 robots from', ''.join(st[1]), ': fault-free failures', ff, '; with one crash fails on', len(cr), 'of 34 sizes')
# 3. deterministic exact times
def run(n, rules, crash):
    pos = [0, 1, 2, 3]; col = list(P[1]); vis = set(pos); t = 0; seen = set()
    while True:
        cr = crash is not None and t >= crash[1]
        occ = refsim.occupancy(n, pos, col)
        opts = [refsim.options(rules, n, pos, col, j, occ) for j in range(4)]
        act = [j for j in range(4) if not (cr and j == crash[0])]
        if not any(opts[j] for j in act) and (crash is None or t >= crash[1]):
            return t, len(vis) == n, all(not o for o in opts)
        key = (tuple(pos), cr)
        if key in seen and cr: return None, False, False
        seen.add(key)
        for j in act:
            if opts[j]:
                assert len(opts[j]) == 1
                pos[j] = (pos[j] + opts[j][0][2]) % n; vis.add(pos[j])
        t += 1
for nm, rs in [('PAIRS', ['0GW', '0WG', 'GWW']), ('PAIRS+R4', ['0GW', '0WG', 'GWW', 'R4'])]:
    rules = make_rules(rs); worst = 0; nfail = 0; nweak = 0; ffbad = 0
    for n in range(4, 201):
        t0, ok0, s0 = run(n, rules, None)
        if t0 is None or not ok0 or t0 > n // 2 + 1: ffbad += 1
        for r in range(4):
            for c in range(0, t0 + 3):
                t, ok, strict = run(n, rules, (r, c))
                if t is None or not ok: nfail += 1; continue
                if not strict: nweak += 1
                worst = max(worst, t - (n + 1))
    print(nm, 'n=4..200: fault-free violations', ffbad, '; crash failures', nfail, '; weak-only', nweak,
          '; max (termination time - (n+1))', worst)
