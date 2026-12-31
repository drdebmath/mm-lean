"""Test the shielding invariant behind the level bound (proof/dispersion-next-rows.md §9.5):
every victim z of level i (a non-settled agent of level i at the node where a leader rose from
i to i+1) is, from the next round on, settled or co-located with a non-settled agent of level
>= i+1; and no agent is a victim twice at the same level."""
import random, sys
from sim import init_rec, random_graph
from chase import step
rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2])
bad = None
for trial in range(trials):
    n = rng.randint(3, 14)
    adj, m = random_graph(n, rng.randint(0, 2 * n), rng)
    k = rng.randint(2, n); ell = rng.randint(1, k)
    nodes = rng.sample(range(n), ell)
    pos = [nodes[i % ell] for i in range(k)]
    labels = rng.sample(range(k), k)
    rec = [init_rec() for _ in range(k)]
    vic = {}  # agent -> level
    for t in range(3000):
        pos2, rec2 = step(adj, pos, rec, labels)
        for l in range(k):
            if rec[l]['mode'] == 'L' and rec2[l]['mode'] == 'L' and rec2[l]['lv'] == rec[l]['lv'] + 1:
                i = rec[l]['lv']
                cands = [z for z in range(k) if z != l and pos[z] == pos[l] and rec[z]['mode'] != 'S' and rec[z]['lv'] == i]
                if not cands: bad = bad or ('no victim', trial, t); continue
                for z in cands:
                    if vic.get(z) == i: bad = bad or ('reused', trial, t, z)
                z = min(cands, key=lambda a: labels[a])
                vic[z] = i
        for z, i in vic.items():
            if rec2[z]['mode'] == 'S': continue
            if not any(y != z and pos2[y] == pos2[z] and rec2[y]['mode'] != 'S' and rec2[y]['lv'] >= i + 1 for y in range(k)):
                bad = bad or ('unshielded', trial, t, z)
        pos, rec = pos2, rec2
        if len(set(pos)) == k: break
print('shield violation:', bad)
