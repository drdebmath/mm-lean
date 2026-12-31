"""Referee's independent check of the peel lemma (k = 7), in Python, with its own gap-level
implementation of R* (no import of the author's code).

Gap word g[0..k-1]; robot r sits between g[r-1] and g[r] (same convention as the report).
Tree: from a symmetric word S with the axis robot X blocked, explore every SSYNC branch for at
most T steps; a branch succeeds when it reaches the block or a word with lambda > lambda(S);
it fails on a tower, a deadlock or the horizon.

Modes:
  python peel_review.py agree n            gap-level rule == mc_review node-level rule on every
                                           tower-free configuration of the n-ring (k = 7)
  python peel_review.py sum N1 N2 T        all symmetric X-blocked words with N1 <= sum <= N2
  python peel_review.py compressed CAP T   the compressed family (values from 0, consecutive
                                           distinct values differ by at most CAP)
"""
import sys, itertools
K = 7

def lam(g):
    k = len(g)
    return max(max(tuple(g[(s + j) % k] for j in range(k)), tuple(g[(s - j) % k] for j in range(k)))
               for s in range(k))

def is_block(g): return sum(1 for x in g if x) <= 1

def axis(g):
    k = len(g)
    out = [r for r in range(k)
           if tuple(g[(r + j) % k] for j in range(k)) == tuple(g[(r - 1 - j) % k] for j in range(k))]
    return out

def rule(g):
    """list of alternatives per enabled robot: [(robot, [dirs])]"""
    k = len(g)
    A = axis(g)
    if not A:
        L = lam(g); hits = []
        for s in range(k):
            if tuple(g[(s + j) % k] for j in range(k)) == L: hits.append((s, 1))
            if tuple(g[(s - j) % k] for j in range(k)) == L: hits.append((s, -1))
        assert len(hits) == 1, g
        s, d = hits[0]
        i = next(i for i in range(1, k) if L[i] >= 1)
        rob = (s + i) % k if d == 1 else (s - i + 1) % k
        return [(rob, [d])]
    if len(A) != 1: return None      # periodic (constant) word: only when 7 | n
    x = A[0]
    if g[x] >= 1: return [(x, [1, -1])]
    r = x
    while g[r % k] == 0: r += 1          # robot r+1 is next on the + side when g[r] == 0
    r %= k
    l = x
    while g[(l - 1) % k] == 0: l -= 1
    l %= k
    assert r != l
    return [(r, [1]), (l, [-1])]

def step(g, moves):
    """moves: list of (robot, dir); return new word or None if a tower appears (node level)."""
    k = len(g)
    # node-level: place robots, move, check
    pos = [0] * k; v = 0
    for r in range(k):
        pos[r] = v; v += 1 + g[r]
    n = v
    new = list(pos)
    for r, d in moves: new[r] = (pos[r] + d) % n
    if len(set(new)) < k: return None
    # robots keep cyclic order (no swaps possible with single steps unless tower) -> gaps
    order = sorted(range(k), key=lambda r: new[r])
    # rotate so that robot 0 first
    h = [0] * k
    for r in range(k):
        a, b = new[r], new[(r + 1) % k]
        h[r] = (b - a - 1) % n
    if sum(h) != n - k: return None   # crossing (cannot happen)
    return tuple(h)

def tree_ok(S, T):
    LS = lam(S)
    def ok(g, depth):
        if is_block(g) or lam(g) > LS: return True
        if depth == T: return False
        E = rule(g)
        if E is None: return False
        for size in range(1, len(E) + 1):
            for sub in itertools.combinations(E, size):
                for ds in itertools.product(*[d for _, d in sub]):
                    h = step(g, [(r, d) for (r, _), d in zip(sub, ds)])
                    if h is None or not ok(h, depth + 1): return False
        return True
    return ok(S, 0)

def sym_blocked_words(values_iter):
    for x1, x2, x3 in values_iter:
        g = (0, x1, x2, x3, x2, x1, 0)
        if is_block(g): continue
        yield g

def main():
    mode = sys.argv[1]
    if mode == 'agree':
        import mc_review as M
        n = int(sys.argv[2]); bad = 0; tot = 0
        for comp in M.comps(n - K, K):
            g = comp
            cnt = M.from_gaps(g, n)
            if M.is_block_free(cnt, K): continue
            tot += 1
            E1 = M.rule(cnt, K)
            pos = [v for v in range(n) if cnt[v]]
            E2 = rule(g)
            s1 = {(src, frozenset(t)) for src, t in E1}
            s2 = {(pos[r], frozenset((pos[r] + d) % n for d in ds)) for r, ds in E2}
            if M.override(cnt, K) is not None: continue
            if s1 != s2:
                bad += 1
                if bad < 4: print('disagree', g, s1, s2)
        print('agree n', n, 'words', tot, 'disagreements', bad)
        return
    if mode == 'sum':
        N1, N2, T = map(int, sys.argv[2:5])
        for N in range(N1, N2 + 1):
            if N % K == 0: continue
            fails = []
            for x1 in range(N // 2 + 1):
                for x2 in range((N - 2 * x1) // 2 + 1):
                    x3 = N - 2 * x1 - 2 * x2
                    g = (0, x1, x2, x3, x2, x1, 0)
                    if is_block(g): continue
                    if not tree_ok(g, T): fails.append(g)
            print('N', N, 'fails', fails, flush=True)
        return
    if mode == 'compressed':
        CAP, T = map(int, sys.argv[2:4])
        checked = 0; fails = []
        maxv = 3 * CAP
        for x1 in range(maxv + 1):
            for x2 in range(maxv + 1):
                for x3 in range(maxv + 1):
                    vals = sorted({0, x1, x2, x3})
                    if any(b - a > CAP for a, b in zip(vals, vals[1:])): continue
                    g = (0, x1, x2, x3, x2, x1, 0)
                    if is_block(g): continue
                    checked += 1
                    if not tree_ok(g, T): fails.append((sum(g), g))
        print('compressed CAP', CAP, 'T', T, 'checked', checked, 'fails', fails)

if __name__ == '__main__':
    main()
