"""Lasso certificates and proof trees for the hand proof of OneColourGapSSYNC at k = 4
(proof/ring-async-stop-k4-proof.md; Lean: Survey/ExplorationLuminous/OneColourFour.lean).

Count-level step on C_n: for every node x a pair (jl, jr): jl robots of x move to x-1, jr to x+1,
allowed only if the (known) rule at x permits that side.  A *lasso* from a start s is a prefix of
steps followed by a cycle of steps that returns to the configuration where it started.  It
certifies a failing fair execution when
  * every step moves a robot, or it is the single empty step at a frozen configuration
    (every occupied view known to be N), and
  * fairness: for every node x some step of the cycle has x empty, x known-N, or x fully
    activated (jl + jr = count), and
  * failure: some node is empty on every configuration of the lasso, or the cycle moves a robot.
Partial tables: 'N','E' on symmetric views, 'N','S','B' on asymmetric ones (S: to the neighbour
with fewer robots).  Unknown views can't move and aren't N.
"""
import itertools, os, sys
from collections import deque

K = 4

def canon(l, o, r):
    return (min(l, r), o, max(l, r))

def configs(n, k=K):
    def rec(i, rem):
        if i == n - 1:
            yield (rem,); return
        for x in range(rem + 1):
            for t in rec(i + 1, rem - x): yield (x,) + t
    return list(rec(0, k))

def dihedral(c):
    n = len(c); out = []
    for r in range(n):
        d = c[r:] + c[:r]; out += [d, d[::-1]]
    return out

def shape(c):
    return min(dihedral(c))

def sides(P, c, x, n):
    """None empty; 'U' unknown; 'N'; else (canL, canR) booleans."""
    m = c[x]
    if m == 0: return None
    l, r = c[(x - 1) % n], c[(x + 1) % n]
    a = P.get(canon(l, m, r), 'U')
    if a in ('U', 'N'): return a
    if a == 'E': return (True, True)
    left_small = l < r
    if a == 'S': return (left_small, not left_small)
    return (not left_small, left_small)

def steps(P, c, n):
    opts = []
    for x in range(n):
        a = sides(P, c, x, n)
        if a in (None, 'U', 'N'): opts.append([(0, 0)]); continue
        m = c[x]; o = []
        for jl in range(m + 1 if a[0] else 1):
            for jr in range(m - jl + 1 if a[1] else 1):
                o.append((jl, jr))
        opts.append(o)
    out = []
    for ch in itertools.product(*opts):
        if all(j == (0, 0) for j in ch): continue
        if SINGLE and sum(a + b for a, b in ch) != 1: continue
        d = list(c)
        for x, (jl, jr) in enumerate(ch):
            d[x] -= jl + jr; d[(x - 1) % n] += jl; d[(x + 1) % n] += jr
        out.append((ch, tuple(d)))
    return out

def frozen(P, c, n):
    return all(sides(P, c, x, n) in (None, 'N') for x in range(n))

def full_witness(P, c, n, st):
    """nodes x satisfied by taking step st at c"""
    w = set()
    for x in range(n):
        if c[x] == 0 or sides(P, c, x, n) == 'N' or (st is not None and st[x][0] + st[x][1] == c[x]):
            w.add(x)
    return w

def bfs(P, s, n, single_first=False):
    prev = {s: None}; dq = deque([s]); order = [s]
    while dq:
        c = dq.popleft()
        for st, d in steps(P, c, n):
            if d not in prev:
                prev[d] = (c, st); dq.append(d); order.append(d)
    return prev, order

def path_to(prev, d):
    out = []
    while prev[d] is not None:
        c, st = prev[d]; out.append((c, st)); d = c
    return out[::-1]

def find_stop(P, s, n):
    """BFS on (config, visited): shortest path to a frozen config with an unvisited node."""
    full = (1 << n) - 1
    vis0 = sum(1 << x for x in range(n) if s[x])
    st0 = (s, vis0); prev = {st0: None}; dq = deque([st0])
    while dq:
        cur = dq.popleft(); c, vis = cur
        if frozen(P, c, n) and vis != full:
            out = []; e = cur
            while prev[e] is not None:
                p, stp = prev[e]; out.append((p[0], stp)); e = p
            return ('stop', s, out[::-1], c)
        for stp, d in steps(P, c, n):
            nv = vis | sum(1 << x for x in range(n) if d[x])
            ne = (d, nv)
            if ne not in prev:
                prev[ne] = (cur, stp); dq.append(ne)
    return None

def tarjan(nodes, adj):
    idx = {}; low = {}; on = set(); stk = []; out = []; cnt = 0
    for s0 in nodes:
        if s0 in idx: continue
        work = [(s0, iter(adj[s0]))]; idx[s0] = low[s0] = cnt; cnt += 1; stk.append(s0); on.add(s0)
        while work:
            v, it = work[-1]; adv = False
            for w in it:
                if w not in idx:
                    idx[w] = low[w] = cnt; cnt += 1; stk.append(w); on.add(w)
                    work.append((w, iter(adj[w]))); adv = True; break
                elif w in on: low[v] = min(low[v], idx[w])
            if adv: continue
            work.pop()
            if work: low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == idx[v]:
                comp = []
                while True:
                    w = stk.pop(); on.discard(w); comp.append(w)
                    if w == v: break
                out.append(comp)
    return out

def sp_within(S, E, a, b):
    """shortest step path a -> b inside S (a != b allowed equal: returns [])"""
    if a == b: return []
    prev = {a: None}; dq = deque([a])
    while dq:
        c = dq.popleft()
        for st, d in E[c]:
            if d in S and d not in prev:
                prev[d] = (c, st); dq.append(d)
                if d == b:
                    out = []; e = d
                    while prev[e] is not None:
                        p, s_ = prev[e]; out.append((p, s_)); e = p
                    return out[::-1]
    return None

def find_loop(P, s, n):
    prev, order = bfs(P, s, n)
    R = order
    E = {c: steps(P, c, n) for c in R}
    adj = {c: [d for _, d in E[c]] for c in R}
    best = None
    for comp in tarjan(R, adj):
        S = set(comp)
        if len(comp) == 1 and comp[0] not in adj[comp[0]]: continue
        # witnesses per node: (config, step) pairs inside S
        need = {}
        for c in comp:
            for st, d in E[c]:
                if d not in S: continue
                for x in full_witness(P, c, n, st):
                    if x not in need: need[x] = (c, st, d)
        if len(need) < n: continue
        # entry config: the first in BFS order
        entry = min(comp, key=lambda c: R.index(c))
        walk = []; cur = entry
        for x in range(n):
            c, st, d = need[x]
            if any(w[0] == c and w[1] == st for w in walk): continue
            p = sp_within(S, E, cur, c); walk += p; walk.append((c, st)); cur = d
        walk += sp_within(S, E, cur, entry)
        pre = path_to(prev, entry)
        cand = ('loop', s, pre, walk)
        if best is None or len(pre) + len(walk) < len(best[2]) + len(best[3]): best = cand
    return best

def cert(P, s, n):
    return find_stop(P, s, n) or find_loop(P, s, n)

def unknown_views(P, s, n):
    prev, order = bfs(P, s, n)
    out = []
    for c in order:
        for x in range(n):
            if c[x] and sides(P, c, x, n) == 'U':
                v = canon(c[(x - 1) % n], c[x], c[(x + 1) % n])
                if v not in out: out.append(v)
    return out

def dom(v):
    return 'NE' if v[0] == v[2] else 'NSB'

BD = int(os.environ.get('BD', '1'))
SINGLE = os.environ.get('SINGLE', '0') == '1'

def tree(P, s, n, depth=0):
    c = cert(P, s, n)
    if c: return 1, ('leaf', c)
    us = unknown_views(P, s, n)
    if not us: return 1, ('win', dict(P))
    cands = us if depth < BD else us[:1]
    bestt = None
    for v in cands:
        tot = 0; sub = {}; cut = False
        for val in dom(v):
            Q = dict(P); Q[v] = val
            sz, t = tree(Q, s, n, depth + 1)
            tot += sz; sub[val] = t
            if bestt and tot >= bestt[0]: cut = True; break
        if not cut and (bestt is None or tot < bestt[0]): bestt = (tot, ('split', v, sub))
    return bestt

def cs(c): return ''.join(map(str, c))

def stepstr(st):
    parts = []
    for x, (jl, jr) in enumerate(st):
        if jl: parts.append('%d<%d' % (x, jl) if jl > 1 else '%d<' % x)
        if jr: parts.append('%d>%d' % (x, jr) if jr > 1 else '%d>' % x)
    return ','.join(parts) or 'idle'

def certstr(c):
    if c[0] == 'stop':
        _, s, path, end = c
        seq = [cs(s)] + [cs(apply(p, st)) for p, st in path]
        return 'stop: ' + ' -> '.join(seq)
    _, s, pre, walk = c
    a = ' -> '.join([cs(s)] + [cs(apply(p, st)) for p, st in pre])
    b = ' -> '.join([cs(walk[0][0])] + ['[%s] %s' % (stepstr(st), cs(apply(p, st))) for p, st in walk])
    return 'loop: %s ; cycle %s' % (a, b)

def apply(c, st):
    n = len(c); d = list(c)
    for x, (jl, jr) in enumerate(st):
        d[x] -= jl + jr; d[(x - 1) % n] += jl; d[(x + 1) % n] += jr
    return tuple(d)

def show(t, P, ind=0):
    pad = '  ' * ind
    if t[0] == 'win': print(pad + 'WIN', {('%d(%d)%d' % v): a for v, a in t[1].items()}); return
    if t[0] == 'leaf': print(pad + certstr(t[1])); return
    _, v, sub = t
    for val, st in sub.items():
        print(pad + '%d(%d)%d = %s' % (v + (val,)))
        Q = dict(P); Q[v] = val
        show(st, Q, ind + 1)

def parse(args):
    P = {}
    for a in args:
        k, val = a.split('=')
        P[tuple(int(ch) for ch in k)] = val
    return P

if __name__ == '__main__':
    n = int(sys.argv[1]); P0 = parse(sys.argv[2:])
    total = 0
    for s in sorted(set(shape(c) for c in configs(n))):
        sz, t = tree(dict(P0), s, n)
        total += sz
        print('== start %s : %d leaves' % (cs(s), sz))
        show(t, P0, 1)
    print('total leaves', total)
