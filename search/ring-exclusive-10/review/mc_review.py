"""Referee's independent node-level SSYNC model check of algorithm R* (all three phases),
written from the description in proof/ring-exclusive-multiple-10.md, sections 4.2 and 4.4,
without importing any of the author's code.

State: a tuple cnt[0..n-1] of robot counts per node (actual counts; robots see weak
multiplicity only: 0, 1, or 'tower').  States are identified up to rotation and reflection
(the rule is equivariant: it only uses the configuration up to congruence and each robot
moves relative to the configuration).

For each state the rule returns a list of enabled robots, each as (node, set of target nodes)
(several targets = symmetric view, the scheduler picks).  SSYNC: every non-empty subset of
enabled robots, every choice of targets.  Robots on a tower are handled per robot (a tower
robot could be enabled; it never is in R*).

Checks, from every tower-free start:
  * phase A never creates a tower (a tower may only appear in the step out of the block);
  * no reachable non-final configuration is terminal (deadlock);
  * the reachable move graph is acyclic (no livelock; self-loops counted as cycles);
  * every reachable terminal configuration is the final pattern of phase C;
  * every reachable configuration with a tower is a phase-C configuration;
  * (separately) node-level simulation of B and C from the block visits all n nodes.
usage: python mc_review.py K n1 n2 ...   (K odd)
"""
import sys, itertools
from math import gcd

def canon(cnt):
    n = len(cnt)
    best = None
    for s in range(n):
        a = cnt[s:] + cnt[:s]
        r = tuple(reversed(a))
        for c in (a, r):
            if best is None or c < best: best = c
    return best

def canon_gap(g):
    k = len(g); best = None
    for s in range(k):
        a = g[s:] + g[:s]
        for c in (a, tuple(reversed(a))):
            if best is None or c < best: best = c
    return best

def positions(cnt):
    return [v for v in range(len(cnt)) if cnt[v] > 0]

def is_block_free(cnt, k):
    """tower-free and all robots consecutive"""
    n = len(cnt)
    if max(cnt) > 1: return False
    occ = positions(cnt)
    # exists start s with s..s+k-1 all occupied
    for s in occ:
        if all(cnt[(s + j) % n] == 1 for j in range(k)): return True
    return False

def gaps(cnt):
    n = len(cnt); p = positions(cnt); k = len(p)
    return [(p[(j + 1) % k] - p[j] - 1) % n for j in range(k)], p

def axis_robot(cnt):
    """robot x with reflection about x mapping the configuration to itself (tower-free)."""
    n = len(cnt); found = []
    for x in positions(cnt):
        if all(cnt[(2 * x - v) % n] == cnt[v] for v in range(n)): found.append(x)
    return found

def override(cnt, k):
    """n = 10, 13 overrides (K = 7), from the report's verbal description."""
    n = len(cnt)
    if k != 7 or n not in (10, 13): return None
    g, p = gaps(cnt)
    cg = canon_gap(tuple(g))
    X = axis_robot(cnt)
    if len(X) != 1: return None
    x = X[0]
    occ = lambda v: cnt[v % n] > 0
    if cg in (canon_gap((1, 0, 1, 0, 1, 0, 0)), canon_gap((2, 0, 2, 0, 2, 0, 0))):
        a = 1 if n == 10 else 2
        # triple x-1..x+1, gap a, pair, gap a, pair, gap a
        assert occ(x - 1) and occ(x + 1) and not occ(x + 2) and not occ(x - 2), cnt
        assert occ(x + 2 + a) and occ(x + 3 + a), cnt
        # outer robots of the pairs (relative to the opposite node) = the ones nearer X's block
        return [((x + 2 + a) % n, {(x + 1 + a) % n}), ((x - 2 - a) % n, {(x - 1 - a) % n})]
    if n == 10 and cg == canon_gap((1, 1, 1, 0, 0, 0, 0)):
        # block of five centred at X, then gap 1, single, gap 1, single, gap 1
        assert all(occ(x + j) for j in (-2, -1, 1, 2)) and occ(x + 4) and occ(x - 4), cnt
        return [((x + 4) % n, {(x + 3) % n}), ((x - 4) % n, {(x - 3) % n})]
    return None

def phaseC_info(cnt, k):
    """If cnt is a phase-C configuration (exactly one tower, of 2 robots, fixed group present),
    return (t, s, walker_pos, j) with s the orientation (+1/-1); else None."""
    n = len(cnt); m = (k - 1) // 2
    towers = [v for v in range(n) if cnt[v] >= 2]
    if len(towers) != 1 or cnt[towers[0]] != 2: return None
    t = towers[0]
    sols = []
    for s in (1, -1):
        if not (cnt[(t + s) % n] >= 1 and cnt[(t - s) % n] == 0): continue
        fixed = [(t - s * i) % n for i in range(2, m + 2)] + [(t + s * i) % n for i in range(1, m - 1)]
        if any(cnt[v] != 1 for v in fixed): continue
        others = [v for v in range(n) if cnt[v] == 1 and v not in fixed]
        if len(others) != 1: continue
        w = others[0]
        j = ((w - t) * s) % n
        sols.append((t, s, w, j))
    if len(sols) != 1: return ('ambiguous', sols)
    return sols[0]

def rule(cnt, k):
    """returns list of (node, set_of_targets) of enabled robots, or the string 'undefined'."""
    n = len(cnt); m = (k - 1) // 2
    if max(cnt) >= 2:
        info = phaseC_info(cnt, k)
        if info is None or info[0] == 'ambiguous': return 'undefined'
        t, s, w, j = info
        if m - 1 <= j <= n - m - 3: return [(w, {(w + s) % n})]
        return []
    if is_block_free(cnt, k):
        X = axis_robot(cnt)
        assert len(X) == 1
        x = X[0]
        return [(x, {(x + 1) % n, (x - 1) % n})]
    ov = override(cnt, k)
    if ov is not None: return ov
    g, p = gaps(cnt)
    X = axis_robot(cnt)
    if not X:
        # rigid: lexmax reading
        best = None
        for j in range(k):
            for d in (1, -1):
                w = tuple(g[(j + d * i) % k] for i in range(k))
                if best is None or w > best[0]: best = (w, j, d, 1)
                elif w == best[0]: best = (w, j, d, best[3] + 1)
        w, j, d, mult = best
        assert mult == 1
        i = next(i for i in range(1, k) if w[i] >= 1)
        if d == 1: rob = p[(j + i) % k]
        else: rob = p[(j - i + 1) % k]
        return [(rob, {(rob + d) % n})]
    assert len(X) == 1, (cnt, X)
    x = X[0]
    if cnt[(x + 1) % n] == 0:
        assert cnt[(x - 1) % n] == 0
        return [(x, {(x + 1) % n, (x - 1) % n})]
    r = x
    while cnt[(r + 1) % n]: r += 1
    l = x
    while cnt[(l - 1) % n]: l -= 1
    return [(r % n, {(r + 1) % n}), (l % n, {(l - 1) % n})]

def comps(N, K):
    if K == 1: yield (N,); return
    for a in range(N + 1):
        for r in comps(N - a, K - 1): yield (a,) + r

def from_gaps(g, n):
    cnt = [0] * n; v = 0
    for x in g:
        cnt[v] += 1; v += 1 + x
    return tuple(cnt)

def final_pattern(n, k):
    m = (k - 1) // 2; cnt = [0] * n; t = 0
    cnt[t] = 2
    for i in range(2, m + 2): cnt[(t - i) % n] += 1
    for i in range(1, m - 1): cnt[(t + i) % n] += 1
    cnt[(t + n - m - 2) % n] += 1
    return canon(tuple(cnt))

def check(k, n):
    starts = set()
    for g in comps(n - k, k):
        starts.add(canon_gap(g))
    starts = [canon(from_gaps(g, n)) for g in starts]
    seen = set(starts); stack = list(starts); graph = {}
    problems = []
    fin = final_pattern(n, k)
    while stack:
        c = stack.pop()
        E = rule(c, k)
        if E == 'undefined': problems.append(('undefined', c)); graph[c] = set(); continue
        succ = set()
        if not E:
            if c != fin: problems.append(('terminal-not-final', c))
        towerfree = max(c) == 1
        blk = towerfree and is_block_free(c, k)
        for size in range(1, len(E) + 1):
            for sub in itertools.combinations(E, size):
                for tg in itertools.product(*[sorted(t) for _, t in sub]):
                    h = list(c)
                    for (src, _), dst in zip(sub, tg):
                        h[src] -= 1; h[dst] += 1
                    h = tuple(h)
                    if towerfree and not blk and max(h) >= 2:
                        problems.append(('tower-in-phase-A', c, sub, tg))
                    if max(h) >= 2 and phaseC_info(h, k) in (None,) :
                        problems.append(('bad-tower-config', c, h))
                    hc = canon(h)
                    succ.add(hc)
                    if hc not in seen: seen.add(hc); stack.append(hc)
        graph[c] = succ
    # cycle detection (iterative, Kahn)
    indeg = {u: 0 for u in graph}
    for u in graph:
        for v in graph[u]: indeg[v] += 1
    q = [u for u in graph if indeg[u] == 0]; cnt_removed = 0
    while q:
        u = q.pop(); cnt_removed += 1
        for v in graph[u]:
            indeg[v] -= 1
            if indeg[v] == 0: q.append(v)
    cyclic = len(graph) - cnt_removed
    term = [u for u in graph if not graph[u]]
    return len(starts), len(graph), problems, cyclic, term, fin

def simulate_BC(k, n):
    """node-level run from the block: phase B both directions, phase C; visited set."""
    res = []
    for dB in (1, -1):
        cnt = [0] * n
        for v in range(k): cnt[v] = 1
        visited = set(range(k))
        x = (k - 1) // 2
        cnt[x] -= 1; cnt[(x + dB) % n] += 1; visited.add((x + dB) % n)
        steps = 1
        while True:
            E = rule(tuple(cnt), k)
            assert E != 'undefined'
            if not E: break
            assert len(E) == 1 and len(E[0][1]) == 1
            src, (dst,) = E[0][0], tuple(E[0][1])
            cnt[src] -= 1; cnt[dst] += 1; visited.add(dst); steps += 1
            assert steps < 10 * n
        res.append((len(visited) == n, steps))
    return res

if __name__ == '__main__':
    k = int(sys.argv[1])
    for n in map(int, sys.argv[2:]):
        ns, nr, probs, cyc, term, fin = check(k, n)
        bc = simulate_BC(k, n)
        print(f"k={k} n={n} starts={ns} reachable={nr} problems={len(probs)} {probs[:3]} "
              f"cyclic_nodes={cyc} terminals={len(term)} all_final={all(t == fin for t in term)} BC={bc}",
              flush=True)
