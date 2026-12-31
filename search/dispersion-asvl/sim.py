"""Exact simulation of the Lean rule `Asvl.rule` (MobilityMatters/Survey/Dispersion/AsvlRule.lean).

Records are dicts with fields mode ('L','Z','S'), slot, lv, leader, last, port, pin.
`eff` makes a leader's `leader` its own label.  Synchronous rounds; every agent reads the
records of its node at the start of the round.
"""
import random, math, sys, itertools

def stronger(a, b):  # a stronger than b
    return b['lv'] < a['lv'] or (b['lv'] == a['lv'] and b['leader'] < a['leader'])

def eff(x):
    lab, r = x
    if r['mode'] == 'L':
        r = dict(r); r['leader'] = lab
    return (lab, r)

def portOf(r):
    if r['pin'] is not None: return r['pin']
    if r['port'] is not None: return r['port']
    return 0

def tick(arr, r, mv):
    r = dict(r); r['slot'] = (r['slot'] + 1) % 4
    r['pin'] = None if mv is None else arr(mv)
    return r

def ruleCore(deg, arr, me, O):
    al = [me] + O
    n = len(al)
    r = me[1]
    cands = [x for x in al if x[1]['mode'] == 'L' and all(not stronger(y[1], x[1]) for y in al)]
    l = cands[0] if cands else None
    sets = [x[1] for x in al if x[1]['mode'] == 'S']
    so = sets[0] if sets else None
    if l is not None:
        lv2 = l[1]['lv'] + 1 if any(z[0] != l[0] and z[1]['mode'] != 'S' and z[1]['lv'] == l[1]['lv'] for z in al) else l[1]['lv']
        p = portOf(l[1])
        def gm(s):
            if not (s['lv'] == lv2 and s['leader'] == l[1]['leader']): return None
            if p != s['last']: return p
            if l[1]['slot'] % 4 == 0: return (p + 1) % deg
            return None
        if r['mode'] == 'S':
            if n >= 2:
                if r['lv'] == lv2 and r['leader'] == l[1]['leader']:
                    if p != r['last']: return tick(arr, r, None), None
                    if l[1]['slot'] % 4 == 0:
                        r2 = dict(r); r2['last'] = (p + 1) % deg; return tick(arr, r2, None), None
                    return tick(arr, r, None), None
                r2 = dict(r); r2.update(lv=lv2, leader=l[1]['leader'], last=p)
                return tick(arr, r2, None), None
            return tick(arr, r, None), None
        if me[0] == l[0]:
            r2 = dict(r); r2.update(lv=lv2, port=p)
            if n >= 2 and so is not None:
                mv = gm(so); return tick(arr, r2, mv), mv
            return tick(arr, r2, None), None
        if n >= 2:
            if so is None:
                chosen = me[0] != l[0] and all(me[0] < y[0] for y in al if y[0] != l[0] and y[1]['mode'] != 'S' and y[0] != me[0])
                r2 = dict(r)
                if chosen:
                    r2.update(mode='S', lv=lv2, leader=l[1]['leader'], last=p)
                else:
                    r2['mode'] = 'Z'
                return tick(arr, r2, None), None
            mv = gm(so); r2 = dict(r); r2['mode'] = 'Z'
            return tick(arr, r2, mv), mv
        r2 = dict(r); r2['mode'] = 'Z'; return tick(arr, r2, None), None
    if so is not None:
        if r['mode'] == 'S': return tick(arr, r, None), None
        if n >= 2:
            s = so
            mv = None
            if all(z[1]['lv'] < s['lv'] for z in al if z[1]['mode'] != 'S') and s['slot'] % 4 in (2, 3):
                mv = s['last']
            elif any(z[1]['mode'] != 'S' and z[1]['lv'] == s['lv'] for z in al) and s['slot'] % 4 == 2:
                mv = s['last']
            r2 = dict(r); r2['mode'] = 'Z'; return tick(arr, r2, mv), mv
        r2 = dict(r); r2['mode'] = 'Z'; return tick(arr, r2, None), None
    return tick(arr, r, None), None

def rule(deg, arr, me, O):
    return ruleCore(deg, arr, eff(me), [eff(x) for x in O])

def init_rec():
    return dict(mode='L', slot=0, lv=0, leader=0, last=0, port=None, pin=None)

def random_graph(n, extra, rng):
    # random tree plus extra edges
    adj = {v: [] for v in range(n)}
    edges = set()
    for v in range(1, n):
        u = rng.randrange(v); edges.add((u, v))
    tries = 0
    while len(edges) < n - 1 + extra and tries < 1000:
        u, v = rng.sample(range(n), 2); tries += 1
        if (min(u,v), max(u,v)) not in edges: edges.add((min(u,v), max(u,v)))
    for (u, v) in edges:
        adj[u].append(v); adj[v].append(u)
    for v in adj: rng.shuffle(adj[v])  # random port labelling
    return adj, len(edges)

def run(adj, starts, labels, cap):
    n = len(adj); k = len(starts)
    pos = list(starts); rec = [init_rec() for _ in range(k)]
    maxlv = 0
    for t in range(cap):
        # stable dispersion check: all distinct and (we just check distinct; stability checked by continuing)
        new = []
        for i in range(k):
            v = pos[i]; deg = len(adj[v])
            def arr(q, v=v):
                if q >= deg: return 0
                u = adj[v][q]; return adj[u].index(v)
            O = [(labels[j], rec[j]) for j in range(k) if j != i and pos[j] == v]
            r2, mv = rule(deg, arr, (labels[i], rec[i]), O)
            if mv is not None and mv < deg: np = adj[v][mv]
            else: np = v; 
            if mv is not None and mv >= deg: r2['pin'] = r2['pin']  # engine: leave invalid port = stay
            new.append((np, r2))
        pos = [x[0] for x in new]; rec = [x[1] for x in new]
        maxlv = max(maxlv, max(r['lv'] for r in rec))
        if len(set(pos)) == k:
            # check stability for a while
            p0 = list(pos); ok = True; recs = rec
            for _ in range(8):
                nn = []
                for i in range(k):
                    v = pos[i]; deg = len(adj[v])
                    def arr(q, v=v):
                        if q >= deg: return 0
                        u = adj[v][q]; return adj[u].index(v)
                    O = [(labels[j], rec[j]) for j in range(k) if j != i and pos[j] == v]
                    r2, mv = rule(deg, arr, (labels[i], rec[i]), O)
                    nn.append(((adj[v][mv] if mv is not None and mv < deg else v), r2))
                pos = [x[0] for x in nn]; rec = [x[1] for x in nn]
                if pos != p0: ok = False; break
            return (t + 1 if ok else None), maxlv
    return None, maxlv

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    worst = 0; fails = 0; trials = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    for trial in range(trials):
        n = rng.randint(2, 10); extra = rng.randint(0, n)
        adj, m = random_graph(n, extra, rng)
        k = rng.randint(1, n)
        ell = rng.randint(1, k)
        nodes = rng.sample(range(n), ell)
        starts = [nodes[i % ell] for i in range(k)]
        rng.shuffle(starts)
        labels = rng.sample(range(k), k)
        cap = 4000
        T, maxlv = run(adj, starts, labels, cap)
        ellr = len(set(starts))
        Delta = max(len(adj[v]) for v in adj)
        mp = max(1, min(m, k * Delta, k * k))
        if T is None:
            fails += 1
            print('FAIL', dict(n=n, m=m, k=k, ell=ellr, adj=adj, starts=starts, labels=labels))
            if fails > 3: break
            continue
        ratio = T / (mp * (math.log2(ellr) + 1))
        worst = max(worst, ratio)
        if maxlv > math.log2(ellr) + 1:
            print('LEVEL', maxlv, ellr)
    print('fails', fails, 'worst ratio T/(m\'(log l + 1))', round(worst, 2))
