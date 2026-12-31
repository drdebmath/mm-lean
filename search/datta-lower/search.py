"""Lazy enumeration of one-colour, visibility-1, FSYNC rule tables for k<=4 robots on Z_n
(the semantics of Papers/Ooshita2022Ring.lean restricted to Fin 1).

A view is (l, o, r): multiplicities on the left node, own node, right node (o >= 1).
Actions: N (none), S (stay, enabled), L, R, E (either; the scheduler picks +-1 per robot).
Well-definedness: A(r,o,l) = mirror(A(l,o,r)); a symmetric view gets N, S or E.

succeeds(n, start, rules) holds iff every FSYNC execution from `start` visits every node
and reaches a terminal configuration (no robot enabled)."""
import itertools, sys

MIRROR = {'N': 'N', 'S': 'S', 'L': 'R', 'R': 'L', 'E': 'E'}

def canon(v):
    l, o, r = v
    return v if l <= r else (r, o, l)

def get(rules, v):
    c = canon(v)
    if c not in rules:
        return None
    a = rules[c]
    return a if c == v else MIRROR[a]

class Need(Exception):
    def __init__(self, v):
        self.v = v

def succs(n, conf, rules):
    """conf: tuple of occupancy counts. Returns list of successor confs, or raises Need."""
    moves = []  # list of options per node: list of dict delta
    terminal = True
    per_node = []
    for x in range(n):
        o = conf[x]
        if o == 0:
            continue
        v = (conf[(x - 1) % n], o, conf[(x + 1) % n])
        a = get(rules, v)
        if a is None:
            raise Need(canon(v))
        if a != 'N':
            terminal = False
        if a in 'NS':
            per_node.append([((x, o),)])
        elif a == 'L':
            per_node.append([(((x - 1) % n, o),)])
        elif a == 'R':
            per_node.append([(((x + 1) % n, o),)])
        else:
            opts = []
            for j in range(o + 1):
                opts.append((((x + 1) % n, j), ((x - 1) % n, o - j)))
            per_node.append(opts)
    if terminal:
        return None
    res = set()
    for combo in itertools.product(*per_node):
        c = [0] * n
        for part in combo:
            for (y, m) in part:
                c[y] += m
        res.add(tuple(c))
    return sorted(res)

def check(n, start, rules):
    """Returns 'ok', 'fail', or raises Need."""
    graph = {}
    stack = [start]
    seen = {start}
    while stack:
        c = stack.pop()
        s = succs(n, c, rules)
        graph[c] = s
        if s is None:
            continue
        for d in s:
            if d not in seen:
                seen.add(d); stack.append(d)
    # cycle among non-terminal configs?
    color = {}
    sys.setrecursionlimit(100000)
    def dfs(u):
        color[u] = 1
        for w in graph[u] or []:
            if color.get(w) == 1:
                return True
            if w not in color and dfs(w):
                return True
        color[u] = 2
        return False
    if dfs(start):
        return 'fail'
    # coverage: for each node x, is a terminal config reachable through configs avoiding x?
    for x in range(n):
        if start[x]:
            continue
        st = [start]; sn = {start}
        while st:
            c = st.pop()
            if graph[c] is None:
                return 'fail'
            for d in graph[c]:
                if d[x] == 0 and d not in sn:
                    sn.add(d); st.append(d)
    return 'ok'

def options(v):
    l, o, r = v
    return ['N', 'S', 'E'] if l == r else ['N', 'S', 'L', 'R', 'E']

def solve(n, start, rules, out):
    try:
        res = check(n, start, rules)
    except Need as e:
        for a in options(e.v):
            r2 = dict(rules); r2[e.v] = a
            solve(n, start, r2, out)
        return
    if res == 'ok':
        out.append(dict(rules))

def starts(n, k):
    seen = set()
    for pos in itertools.combinations(range(n), k):
        c = [0] * n
        for p in pos:
            c[p] = 1
        reps = []
        for s in range(n):
            rot = tuple(c[(i + s) % n] for i in range(n))
            reps.append(rot); reps.append(tuple(reversed(rot)))
        m = min(reps)
        if m not in seen:
            seen.add(m)
            yield m

if __name__ == '__main__':
    for k in range(1, 5):
        for n in [8, 9, 10]:
            tot = 0
            for st in starts(n, k):
                out = []
                solve(n, st, {}, out)
                tot += len(out)
                for r in out:
                    print('SOLVER', k, n, ''.join(map(str, st)), sorted(r.items()))
            print('k', k, 'n', n, 'solvers', tot, flush=True)
