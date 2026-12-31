"""Invariant behind outcome (c) (12 Nov 2026): when a leader X of level l at round t is no longer a
leader of level l at t+1 (it died or rose), its node u = pos_t(X) is a level-l target at t+1:
a strongest leader, an agent of level >= l+1, or a non-settled agent of level >= l on u.  Also:
a strongest leader that moves leaves on its node a settled agent of its own new level."""
import random, sys
from sim import init_rec, random_graph
from chase import step
from jump import snapshot, is_tgt

rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); nmax = int(sys.argv[3])
ev = 0; bad = 0; mv = 0; badmv = 0
for trial in range(trials):
    n = rng.randint(4, nmax); adj, m = random_graph(n, rng.randint(0, n), rng)
    k = rng.randint(2, n); ell = rng.randint(1, k)
    nodes = rng.sample(range(n), ell); pos = [nodes[i % ell] for i in range(k)]
    labels = rng.sample(range(k), k); rec = [init_rec() for _ in range(k)]
    for t in range(6000):
        snap0 = snapshot(adj, pos, rec, labels)
        pos1, rec1 = step(adj, pos, rec, labels)
        snap1 = snapshot(adj, pos1, rec1, labels)
        for X in range(k):
            if rec[X]['mode'] != 'L': continue
            l = rec[X]['lv']
            if not (rec1[X]['mode'] == 'L' and rec1[X]['lv'] == l):
                ev += 1
                if not is_tgt(snap1, rec1, pos[X], l):
                    bad += 1
                    if bad <= 3: print('VIOL', trial, t, X, l)
            if snap0[1][pos[X]] == X and pos1[X] != pos[X]:
                mv += 1; s = snap1[2][pos[X]]
                if s is None or rec1[s]['lv'] != rec1[X]['lv'] or rec1[s]['leader'] != labels[X]:
                    badmv += 1
        pos, rec = pos1, rec1
        if len(set(pos)) == k: break
print('level-ends', ev, 'violations', bad, '| amax moves', mv, 'without own-level minion left', badmv)
