"""Exhaustive search (lazy backtracking) for K-state robots that explore with stop
EVERY port-labelled tree of maximum degree 3 with 2..N nodes, from every start node.
Model as in proof/trees-known-n.md: Moore robot, exit port lambda(s) mod deg,
input (entry port, degree); one final state F (merging final states loses nothing).
Reports, for each K, the largest N for which such a robot exists (within a time limit)."""
import sys, time
sys.setrecursionlimit(10000)

def subtrees(n):
    """Subtrees hanging from a parent edge: list of (deg, q, children) where q is the
    port to the parent and children[i] is the subtree at the i-th other port."""
    if n in MEMO: return MEMO[n]
    out = []
    if n == 1:
        out.append((1, 0, ()))
    else:
        for d in (2, 3):
            for q in range(d):
                for ch in forests(n - 1, d - 1):
                    out.append((d, q, ch))
    MEMO[n] = out
    return out
MEMO = {}
FM = {}
def forests(n, k):
    """ordered k-tuples of subtrees with total size n"""
    key = (n, k)
    if key in FM: return FM[key]
    if k == 0:
        r = [()] if n == 0 else []
    else:
        r = []
        for a in range(1, n - k + 2):
            for s in subtrees(a):
                for rest in forests(n - a, k - 1):
                    r.append((s,) + rest)
    FM[key] = r
    return r

def build(root_children):
    """explicit adjacency: adj[x] = list of (y, port at y); node 0 = start"""
    adj = [[None]*len(root_children)]
    def add(parent, pport, sub):
        d, q, ch = sub
        x = len(adj)
        adj.append([None]*d)
        adj[x][q] = (parent, pport)
        adj[parent][pport] = (x, q)
        others = [p for p in range(d) if p != q]
        for p, c in zip(others, ch):
            add(x, p, c)
    for p, c in enumerate(root_children):
        add(0, p, c)
    return adj

def tests_of_size(n):
    res = []
    for d in (1, 2, 3):
        for ch in forests(n - 1, d):
            res.append(build(ch))
    return res

def search(K, Nmax, tlimit):
    F = K - 1
    tests = []
    sizes = []
    for n in range(2, Nmax + 1):
        T = tests_of_size(n)
        tests += T; sizes += [n]*len(T)
    lam = {}
    delta = {}
    best = [1]
    t0 = time.process_time()
    def run(adj):
        x, s = 0, 0
        seen = set()
        vis = {0}
        n = len(adj)
        while True:
            if s == F:
                return 'ok' if len(vis) == n else 'fail'
            if (x, s) in seen: return 'fail'
            seen.add((x, s))
            if s not in lam: return ('lam', s)
            d = len(adj[x])
            y, q = adj[x][lam[s] % d]
            key = (s, q, len(adj[y]))
            if key not in delta: return ('delta', key)
            x, s = y, delta[key]
            vis.add(x)
    found = {}
    def dfs(ptr, maxused):
        if time.process_time() - t0 > tlimit: raise TimeoutError
        while ptr < len(tests):
            r = run(tests[ptr])
            if r == 'ok':
                ptr += 1
                continue
            # record best size fully passed
            done = sizes[ptr - 1] if ptr > 0 and (ptr == len(tests) or sizes[ptr] != sizes[ptr-1]) else (sizes[ptr] - 1)
            if done > best[0]:
                best[0] = done; found['robot'] = (dict(lam), dict(delta))
            if r == 'fail': return
            kind, key = r
            if kind == 'lam':
                for v in range(3):
                    lam[key] = v
                    dfs(ptr, maxused)
                del lam[key]
            else:
                for v in list(range(min(K - 2, maxused + 1) + 1)) + [F]:
                    delta[key] = v
                    dfs(ptr, max(maxused, v) if v != F else maxused)
                del delta[key]
            return
        best[0] = sizes[-1]; found['robot'] = (dict(lam), dict(delta))
        raise StopIteration
    try:
        dfs(0, 0)
        status = 'exhaustive'
    except TimeoutError:
        status = 'timeout'
    except StopIteration:
        status = 'reached Nmax'
    return best[0], status, len(tests), found.get('robot')

if __name__ == '__main__':
    Nmax = int(sys.argv[2]); tl = float(sys.argv[3])
    for n in range(2, Nmax+1):
        print("n=%d: %d start-rooted port-labelled trees" % (n, len(tests_of_size(n))))
    for K in [int(k) for k in sys.argv[1].split(',')]:
        t = time.time()
        b, st, nt, rob = search(K, Nmax, tl)
        print("K=%d: largest N with a robot exploring all trees of size 2..N: %d (%s, %.1fs)" % (K, b, st, time.time() - t))
        if rob and K <= 6: print("   robot:", rob)
