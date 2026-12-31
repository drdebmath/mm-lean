"""Paper Lemma 6 (Shintaku et al. 2020), per-cycle form, on the Lean rule (12 Nov 2026).
R_gamma(t): weak zombies z (no leader and no strong zombie on z's node, a strong zombie being a
zombie whose level equals the settled agent's) of virtual level VL(z) = i.  d(z, t): the first
index j on the `last`-route from z's node holding a leader, a strong zombie, or an agent of level
>= i + 1.  Checked at slot-2 rounds t: if z is in R_gamma with the same VL at t and t + 4, then
d(t + 4) <= d(t) - 1.  Also reports the longest stay of a zombie in R_gamma (rounds) / k."""
import random, sys
from sim import init_rec, random_graph
from chase import step

def info(adj, pos, rec):
    at = {v: [] for v in adj}
    for i, v in enumerate(pos): at[v].append(i)
    return at

def target(at, rec, u, i):
    ag = at[u]
    if any(rec[j]['mode'] == 'L' for j in ag): return True
    if any(rec[j]['lv'] >= i + 1 for j in ag): return True
    s = [j for j in ag if rec[j]['mode'] == 'S']
    if s and any(rec[j]['mode'] == 'Z' and rec[j]['lv'] == rec[s[0]]['lv'] for j in ag): return True
    return False

def rgamma(adj, pos, rec):
    at = info(adj, pos, rec); out = {}
    for z in range(len(pos)):
        if rec[z]['mode'] != 'Z': continue
        v = pos[z]; ag = at[v]
        if any(rec[j]['mode'] == 'L' for j in ag): continue
        s = [j for j in ag if rec[j]['mode'] == 'S']
        if not s: out[z] = ('nosettled',); continue
        sl = rec[s[0]]['lv']
        if any(rec[j]['mode'] == 'Z' and rec[j]['lv'] == sl for j in ag): continue
        i = max(rec[j]['lv'] for j in ag)
        u = v; d = 0
        while not target(at, rec, u, i):
            ss = [j for j in at[u] if rec[j]['mode'] == 'S']
            if not ss or d > 3 * len(adj): d = None; break
            u = adj[u][rec[ss[0]]['last']]; d += 1
        out[z] = (i, d)
    return out

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2])
    viol = 0; worst_stay = 0; checks = 0; nopath = 0
    for trial in range(trials):
        n = rng.randint(3, 14)
        adj, m = random_graph(n, rng.randint(0, 2 * n), rng)
        k = rng.randint(2, n); ell = rng.randint(1, k)
        nodes = rng.sample(range(n), ell)
        pos = [nodes[i % ell] for i in range(k)]
        labels = rng.sample(range(k), k)
        rec = [init_rec() for _ in range(k)]
        hist = {}; since = {}
        for t in range(4000):
            if t % 4 == 2:
                R = rgamma(adj, pos, rec)
                for z, val in R.items():
                    if val[0] == 'nosettled' or val[1] is None:
                        nopath += 1; continue
                    i, d = val
                    if (z, t - 4) in hist and hist[(z, t - 4)][0] == i:
                        checks += 1
                        if d > hist[(z, t - 4)][1] - 1:
                            viol += 1
                            if viol <= 5:
                                print('VIOL trial', trial, 't', t, 'z', z, 'i', i, 'd', hist[(z, t - 4)][1], '->', d, 'k', k, 'n', n)
                    hist[(z, t)] = (i, d)
                    if (z, i) not in since: since[(z, i)] = t
                    worst_stay = max(worst_stay, (t - since[(z, i)]) / k)
                for key in list(since):
                    if key[0] not in R or R[key[0]][0] != key[1]: del since[key]
            pos, rec = step(adj, pos, rec, labels)
            if len(set(pos)) == k: break
    print('checks', checks, 'violations', viol, 'no-path', nopath, 'worst stay/k', round(worst_stay, 2))
