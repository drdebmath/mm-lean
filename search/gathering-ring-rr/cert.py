# Certificate that no rule gathers `start` on the n-ring under round robin (no multiplicity
# detection): a decision tree over the rule's answers at view patterns; each leaf is an order and
# a lasso (prefix + cycle of orientations) whose run never gathers, using only the answers fixed
# on the branch.
import itertools, sys, json
sys.setrecursionlimit(100000)
n = 5; start = (0, 0, 1, 3); k = len(start)
DELTA = {0: 0, 1: 1, 2: -1}          # 0 stay, 1 fwd, 2 bwd
ORDERS = list(itertools.permutations(range(k)))

def pat(conf, x, o):
    occ = set(conf); code = 0
    for z in range(1, n):
        if (x + o * z) % n in occ: code |= 1 << (z - 1)
    return code

def lasso(P, perm):
    """A shortest-ish non-gathering lasso under the partial rule P (prefix, cycle of orientations),
    or None; and the unassigned patterns met."""
    from collections import deque
    need = set()
    s0 = (start, 0)
    def succ(state):
        conf, ph = state
        j = perm[ph]; x = conf[j]
        for o in (1, -1):
            v = pat(conf, x, o)
            if v not in P: need.add(v); continue
            c2 = list(conf); c2[j] = (x + o * DELTA[P[v]]) % n
            t = (tuple(c2), (ph + 1) % k)
            if len(set(c2)) == 1: continue
            yield o, t
    # BFS tree from the start
    par = {s0: None}; order = [s0]; dq = deque([s0])
    while dq:
        u = dq.popleft()
        for o, t in succ(u):
            if t not in par: par[t] = (u, o); order.append(t); dq.append(t)
    best = None
    for s in order:
        # shortest cycle through s
        p2 = {s: None}; dq = deque([s]); found = None
        while dq and found is None:
            u = dq.popleft()
            for o, t in succ(u):
                if t == s: found = (u, o); break
                if t not in p2: p2[t] = (u, o); dq.append(t)
        if found is None: continue
        cyc = [found[1]]; u = found[0]
        while u != s: u, o = p2[u]; cyc.append(o)
        cyc.reverse()
        pre = []; u = s
        while par[u] is not None: u, o = par[u]; pre.append(o)
        pre.reverse()
        if best is None or len(pre) + len(cyc) < len(best[0]) + len(best[1]):
            best = (pre, cyc)
    return best, need

def build(P):
    needs = {}
    for oi, perm in enumerate(ORDERS):
        r, need = lasso(P, perm)
        if r: return ("leaf", oi, r[0], r[1])
        for v in need: needs[v] = needs.get(v, 0) + 1
    if not needs: return None  # rule solves: certificate fails
    v = max(sorted(needs), key=lambda u: needs[u])
    kids = []
    for m in (0, 1, 2):
        P2 = dict(P); P2[v] = m
        c = build(P2)
        if c is None: return None
        kids.append(c)
    return ("node", v, kids)

P0 = {0: 0}   # the gathered view: stay (a rule moving there never stays gathered) -- see note
cert = build(P0)
def size(c): return 1 if c[0] == "leaf" else 1 + sum(size(x) for x in c[2])
def leaves(c): return 1 if c[0] == "leaf" else sum(leaves(x) for x in c[2])
def depth(c): return 0 if c[0] == "leaf" else 1 + max(depth(x) for x in c[2])
def total(c): return len(c[2]) + len(c[3]) if c[0] == "leaf" else sum(total(x) for x in c[2])
def maxlen(c): return len(c[2]) + len(c[3]) if c[0] == "leaf" else max(maxlen(x) for x in c[2])
print("nodes", size(cert), "leaves", leaves(cert), "depth", depth(cert), "max lasso", maxlen(cert), "total", total(cert))
json.dump(cert, open("cert.json", "w"))
