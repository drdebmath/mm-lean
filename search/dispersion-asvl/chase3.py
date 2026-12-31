"""Per-cycle form of paper Lemma 6 on larger instances (12 Nov 2026): for weak zombies in R_gamma
(no strongest leader, no level >= i+1 agent, every non-settled agent of level < i on the node,
where i = VL), d = route distance to the first node holding a strongest leader, an agent of level
>= i+1 or a non-settled agent of level >= i.  Checked at slot-2 rounds s, s+4 while z stays in
R_gamma with the same VL: reports the largest d(s+4) - d(s) (the paper's argument needs <= -1)."""
import random, sys
from sim import init_rec, random_graph, stronger
from chase import step

def amax_exists(at, rec, labels, u):
    ag = at[u]
    for j in ag:
        if rec[j]['mode'] == 'L':
            r = dict(rec[j]); r['leader'] = labels[j]
            if all(not stronger(rec[y] if rec[y]['mode'] != 'L' else dict(rec[y], leader=labels[y]), r) for y in ag):
                return True
    return False

def tgt(at, rec, labels, u, i):
    ag = at[u]
    if amax_exists(at, rec, labels, u): return True
    if any(rec[j]['lv'] >= i + 1 for j in ag): return True
    if any(rec[j]['mode'] != 'S' and rec[j]['lv'] >= i for j in ag): return True
    return False

def rg(adj, pos, rec, labels):
    at = {v: [] for v in adj}
    for j, v in enumerate(pos): at[v].append(j)
    out = {}
    for z in range(len(pos)):
        if rec[z]['mode'] == 'S': continue
        v = pos[z]; ag = at[v]
        if len(ag) < 2: continue
        i = max(rec[j]['lv'] for j in ag)
        if tgt(at, rec, labels, v, i): continue
        u = v; d = 0
        while not tgt(at, rec, labels, u, i):
            ss = [j for j in at[u] if rec[j]['mode'] == 'S']
            if not ss or d > 3 * len(adj): d = None; break
            u = adj[u][rec[ss[0]]['last']]; d += 1
        out[z] = (i, d)
    return out

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); nmax = int(sys.argv[3])
    worst = -99; checks = 0; ex = None; stay = 0
    for trial in range(trials):
        n = rng.randint(6, nmax)
        adj, m = random_graph(n, rng.randint(0, n), rng)
        k = rng.randint(4, n); ell = rng.randint(max(2, k // 3), k)
        nodes = rng.sample(range(n), ell)
        pos = [nodes[i % ell] for i in range(k)]
        labels = rng.sample(range(k), k)
        rec = [init_rec() for _ in range(k)]
        hist = {}; first = {}
        for t in range(8000):
            if t % 4 == 2:
                R = rg(adj, pos, rec, labels)
                for z, (i, d) in R.items():
                    if d is None: print('NOPATH', trial, t); continue
                    if (z, t - 4) in hist and hist[(z, t - 4)][0] == i:
                        checks += 1
                        inc = d - hist[(z, t - 4)][1]
                        if inc > worst:
                            worst = inc; ex = (trial, t, z, i, hist[(z, t - 4)][1], d, k, n)
                    hist[(z, t)] = (i, d)
                    first.setdefault((z, i), t); stay = max(stay, (t - first[(z, i)]) / k)
                for key in list(first):
                    if key[0] not in R or R[key[0]][0] != key[1]: del first[key]
            pos, rec = step(adj, pos, rec, labels)
            if len(set(pos)) == k: break
    print('checks', checks, 'max d(s+4)-d(s)', worst, 'example', ex, 'max stay/k', round(stay, 2))
