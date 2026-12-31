"""Generate the Lean certificates of the lower bound on C_8 (uniform scheduler).

For every towerless start of k = 1..4 robots on C_8 up to rotation and reflection, a decision
tree over the rule entries (canonical views (l, o, r), l <= r, l + o + r <= 4); every leaf is a
failing run with the entries fixed so far:
  cyc pre loop a f : the run along `pre` reaches q, the run along `loop` (non-empty) from q ends in
                     g.q, where (g.q)(y) = q(ginv y), ginv y = (a - y) % 8 if f else (y - a) % 8;
                     every configuration before a round is non-terminal;
  term ds x        : the run along ds ends in a terminal configuration; node x never occupied.
A round's choice is a mask: bit x set = the robots of node x go to x + 1 if their rule is E.
Output: Lean source on stdout, statistics on stderr."""
import sys, itertools, functools, collections
from search import options, starts, canon, get, Need
N = 8

def succm(conf, rules):
    """List of (mask, successor), None if terminal; raises Need."""
    terminal = True; per = []
    for x in range(N):
        o = conf[x]
        if o == 0: continue
        v = (conf[(x - 1) % N], o, conf[(x + 1) % N])
        a = get(rules, v)
        if a is None: raise Need(canon(v))
        if a != 'N': terminal = False
        if a in 'NS': per.append([(0, x)])
        elif a == 'L': per.append([(0, (x - 1) % N)])
        elif a == 'R': per.append([(0, (x + 1) % N)])
        else: per.append([(1 << x, (x + 1) % N), (0, (x - 1) % N)])
    if terminal: return None
    occ_nodes = [x for x in range(N) if conf[x]]
    res = {}
    for combo in itertools.product(*per):
        c = [0] * N; m = 0
        for x, (b, y) in zip(occ_nodes, combo):
            c[y] += conf[x]; m |= b
        c = tuple(c)
        if c not in res: res[c] = m
    return [(m, c) for c, m in sorted(res.items())]

def transforms(c):
    for a in range(N):
        for f in (False, True):
            yield (a, f), tuple(c[((a - y) % N) if f else ((y - a) % N)] for y in range(N))

def cform(c):
    return min(t for _, t in transforms(c))

def explore(start, rules):
    graph = {}; needs = set(); stack = [start]; seen = {start}
    while stack:
        c = stack.pop()
        try: s = succm(c, rules)
        except Need as e:
            needs.add(e.v); continue
        graph[c] = s
        for _, d in s or []:
            if d not in seen: seen.add(d); stack.append(d)
    return graph, needs

def find_cycle(start, graph):
    """DFS on actual configurations; cycle detection on canonical forms."""
    best = None
    black = set()
    path = []  # list of (conf, mask_to_next)
    onpath = {}
    sys.setrecursionlimit(100000)
    def dfs(c):
        cf = cform(c)
        onpath[cf] = len(path)
        path.append([c, None])
        for m, d in graph.get(c) or []:
            if d not in graph or graph[d] is None:
                continue  # unexpanded or terminal: a loop must stay among non-terminal expanded
            path[-1][1] = m
            df = cform(d)
            if df in onpath:
                j = onpath[df]
                q = path[j][0]
                g = next(gg for gg, t in transforms(q) if t == d)
                pre = [path[i][1] for i in range(j)]
                loop = [path[i][1] for i in range(j, len(path))]
                return (pre, loop, g)
            if df not in black:
                r = dfs(d)
                if r: return r
        path.pop(); del onpath[cf]; black.add(cf)
        return None
    if start not in graph or graph[start] is None:
        return None
    return dfs(start)

def find_term(start, graph):
    best = None
    for x in range(N):
        if start[x]: continue
        prev = {start: None}; dq = collections.deque([start])
        while dq:
            c = dq.popleft()
            if c not in graph: continue
            if graph[c] is None:
                ds = []; cur = c
                while prev[cur] is not None:
                    p, m = prev[cur]; ds.append(m); cur = p
                ds.reverse()
                if best is None or len(ds) < len(best[0]): best = (ds, x)
                break
            for m, d in graph[c]:
                if d[x] == 0 and d not in prev:
                    prev[d] = (c, m); dq.append(d)
    return best

def leaf(start, graph):
    t = find_term(start, graph)
    cy = find_cycle(start, graph)
    cands = []
    if t: cands.append((len(t[0]), 'term', t))
    if cy: cands.append((len(cy[0]) + len(cy[1]), 'cyc', cy))
    if not cands: return None
    cands.sort(key=lambda z: z[0])
    return cands[0][1:]

def make(start):
    @functools.lru_cache(maxsize=None)
    def best(key):
        rules = dict(key)
        graph, needs = explore(start, rules)
        lf = leaf(start, graph)
        if lf: return (1, ('leaf', lf))
        if not needs: raise Exception('SOLVER %s %s' % (start, rules))
        bestv = None; bestc = float('inf')
        for v in sorted(needs):
            tot = 0
            for a in options(v):
                r2 = dict(rules); r2[v] = a
                tot += best(tuple(sorted(r2.items())))[0]
                if tot >= bestc: break
            if tot < bestc: bestc, bestv = tot, v
        return (bestc, ('node', bestv))
    return best

def lean_list(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'

def emit(start, best, key, ind):
    c, (kind, data) = best(key)
    if kind == 'leaf':
        typ, d = data
        if typ == 'term':
            ds, x = d
            return '.term %s %d' % (lean_list(ds), x)
        pre, loop, (a, f) = d
        return '.cyc %s %s %d %s' % (lean_list(pre), lean_list(loop), a, 'true' if f else 'false')
    v = data
    rules = dict(key)
    kids = {}
    for a in options(v):
        r2 = dict(rules); r2[v] = a
        kids[a] = emit(start, best, tuple(sorted(r2.items())), ind + 1)
    for a in 'LR':
        kids.setdefault(a, '.none')
    sp = '\n' + '  ' * (ind + 1)
    return '.node %d %d %d%s(%s)%s(%s)%s(%s)%s(%s)%s(%s)' % (v[0], v[1], v[2], sp, kids['N'], sp, kids['S'], sp, kids['L'], sp, kids['R'], sp, kids['E'])

def code(c):
    return sum(c[i] * 16 ** i for i in range(N))

if __name__ == '__main__':
    out = []; allst = []; total = 0
    for k in range(1, 5):
        for st in starts(N, k):
            best = make(st)
            cnt = best(())[0]; total += cnt
            idx = len(allst); allst.append(st)
            print('start', idx, ''.join(map(str, st)), 'leaves', cnt, file=sys.stderr, flush=True)
            out.append('/-- Start %d: `%s` (%d robots), %d leaves. -/\ndef cert%d : Cert :=\n  %s\n' % (idx, ''.join(map(str, st)), k, cnt, idx, emit(st, best, (), 1)))
    print('total leaves', total, file=sys.stderr)
    # the table of all towerless starts with their canonical start and symmetry
    table = []
    for pos_k in range(1, 5):
        for pos in itertools.combinations(range(N), pos_k):
            c = tuple(1 if i in pos else 0 for i in range(N))
            found = None
            for i, s in enumerate(allst):
                for (a, f), t in transforms(s):
                    if t == c: found = (i, a, f); break
                if found: break
            table.append((code(c),) + found)
    print('\n'.join(out))
    print('/-- The canonical starts (codes). -/')
    print('def startCodes : List ℕ := %s\n' % lean_list([code(s) for s in allst]))
    print('/-- Every towerless start of at most four robots: code, canonical start, symmetry. -/')
    print('def startTable : List (ℕ × ℕ × ℕ × Bool) := [%s]' % ', '.join('(%d, %d, %d, %s)' % (e, i, a, 'true' if f else 'false') for e, i, a, f in table))
    print('-- %d entries' % len(table), file=sys.stderr)
