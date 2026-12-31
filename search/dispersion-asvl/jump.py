"""Suspected gap in paper Lemma 6 (12 Nov 2026): 'virtual zombies'.  At every slot-2 round s and
every settled node v that is not a target (level i = level of v's settled agent; target = node
with a strongest leader, an agent of level >= i+1, or a non-settled agent of level >= i), put a
virtual weak zombie on v: it moves along the pointer at s (slot 2) and s+1 (slot 3).  Compare the
route distance d to the first target at s and at s+4 (from its new node).  The paper needs
d(s+4) <= d(s) - 1.  Reports the distribution of d(s+4) - d(s) and examples of increases, with
the event behind them (did a leader die at slot 1 with a stronger leader on its node?)."""
import random, sys
from collections import Counter
from sim import init_rec, random_graph, stronger
from chase import step

def effr(rec, labels, j):
    r = rec[j]
    return dict(r, leader=labels[j]) if r['mode'] == 'L' else r

def snapshot(adj, pos, rec, labels):
    at = {v: [] for v in adj}
    for j, v in enumerate(pos): at[v].append(j)
    amax = {}
    for v in adj:
        ag = at[v]; amax[v] = None
        for j in ag:
            if rec[j]['mode'] == 'L' and all(not stronger(effr(rec, labels, y), effr(rec, labels, j)) for y in ag):
                amax[v] = j; break
    setl = {v: next((j for j in at[v] if rec[j]['mode'] == 'S'), None) for v in adj}
    return at, amax, setl

def is_tgt(snap, rec, u, i):
    at, amax, setl = snap
    if amax[u] is not None: return True
    if any(rec[j]['lv'] >= i + 1 for j in at[u]): return True
    if any(rec[j]['mode'] != 'S' and rec[j]['lv'] >= i for j in at[u]): return True
    return False

def ptr(adj, snap, rec, u):
    s = snap[2][u]
    return u if s is None else adj[u][rec[s]['last']]

def dist(adj, snap, rec, u, i, cap):
    d = 0
    while not is_tgt(snap, rec, u, i):
        if snap[2][u] is None or d > cap: return None
        u = ptr(adj, snap, rec, u); d += 1
    return d

def run(adj, starts, labels, cap_t, hist=None, stats=None, ex=None, tag=None):
    k = len(starts); pos = list(starts); rec = [init_rec() for _ in range(k)]
    snaps = {}
    for t in range(cap_t):
        snap = snapshot(adj, pos, rec, labels); snaps[t] = (snap, [dict(r) for r in rec], list(pos))
        if t % 4 == 2 and t - 4 in snaps:
            s0, rec0, pos0 = snaps[t - 4]; s1, rec1, _ = snaps[t - 3]
            for v in adj:
                sv = s0[2][v]
                if sv is None: continue
                i = rec0[sv]['lv']
                if is_tgt(s0, rec0, v, i): continue
                d0 = dist(adj, s0, rec0, v, i, 3 * len(adj))
                if d0 is None or d0 < 3: continue
                p1 = ptr(adj, s0, rec0, v); p2 = ptr(adj, s1, rec1, p1)
                d1 = dist(adj, snap, rec, p2, i, 3 * len(adj))
                if d1 is None: stats['nopath'] += 1; continue
                inc = d1 - d0; hist[inc] += 1
                if inc > -1 and (ex[0] is None or inc > ex[0][0]):
                    ex[0] = (inc, tag, t, v, i, d0, d1)
        snaps.pop(t - 8, None)
        pos, rec = step(adj, pos, rec, labels)
        if len(set(pos)) == k: return t + 1
    return None

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); nmax = int(sys.argv[3])
    hist = Counter(); stats = Counter(); ex = [None]
    for trial in range(trials):
        n = rng.randint(6, nmax)
        adj, m = random_graph(n, rng.randint(0, n), rng)
        k = rng.randint(3, n); ell = rng.randint(1, k)
        nodes = rng.sample(range(n), ell)
        starts = [nodes[i % ell] for i in range(k)]
        labels = rng.sample(range(k), k)
        run(adj, starts, labels, 6000, hist, stats, ex, (trial, n, k))
    print('increments', sorted(hist.items())[-8:], 'total', sum(hist.values()), dict(stats))
    print('worst', ex[0])
