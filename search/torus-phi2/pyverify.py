"""Independent Python re-check of a rule table found by t4 (shares only the slot
list with t4.c; the group action, the views on the torus, the adversary and the
exploration test are re-implemented).

Semantics (Darwich et al., Section 3): in each round, for each robot, the
adversary picks f in D4; the robot computes d = T(f(V)) and moves f^{-1}(d).
With T given on orbit representatives, the set of possible global moves of a
robot with global view V is { k^{-1}(m) : k in D4, k(V) = rep } where m is the
move of the representative rep (in rep's frame).

usage: python3 pyverify.py SOLFILE "x1 y1 ... x4 y4" C R [C R ...]
"""
import sys, itertools
from common import SLOTS, DIRS, D4, tview

def load(fn):
    T = {}
    for l in open(fn):
        if l.startswith('RULE'):
            p = l.split()
            T[int(p[1])] = p[-1]
    return T

def options(T, v):
    for k in D4:
        w = tview(k, v)
        if w in T:
            m = T[w]
            if m == 'Idle':
                return [(0, 0)]
            md = DIRS['ENWS'.index(m)]
            res = set()
            for k2 in D4:
                if tview(k2, v) == w:
                    # k2 maps global to local; global move = k2^{-1}(md)
                    for d in DIRS:
                        if k2(d) == md:
                            res.add(d)
            return sorted(res)
    return None

def check(T, init, C, R):
    def view(cfg, p):
        v = 0
        for i, (dx, dy) in enumerate(SLOTS):
            if ((p[0] + dx) % C, (p[1] + dy) % R) in cfg:
                v |= 1 << i
        for d in range(4):
            if v >> d & 1:
                v &= ~(1 << (4 + d))
        return v
    s0 = frozenset(((x % C), (y % R)) for x, y in init)
    seen = {s0: None}; succ = {}; st = [s0]
    while st:
        s = st.pop()
        robots = sorted(s)
        opts = []
        for p in robots:
            o = options(T, view(s, p))
            if o is None:
                return 'undefined rule for view %d' % view(s, p)
            opts.append(o)
        out = set()
        for ch in itertools.product(*opts):
            dst = [((p[0] + d[0]) % C, (p[1] + d[1]) % R) for p, d in zip(robots, ch)]
            if len(set(dst)) < len(dst):
                return 'collision from %s' % (robots,)
            for i in range(len(dst)):
                for j in range(len(dst)):
                    if i != j and dst[i] == robots[j] and dst[j] == robots[i]:
                        return 'swap from %s' % (robots,)
            out.add(frozenset(dst))
        succ[s] = out
        for t in out:
            if t not in seen:
                seen[t] = 1; st.append(t)
    # exploration: for every node, the states avoiding it form an acyclic graph
    for v in itertools.product(range(C), range(R)):
        sub = [s for s in succ if v not in s]
        subset = set(sub)
        indeg = {s: 0 for s in sub}
        for s in sub:
            for t in succ[s]:
                if t in subset:
                    indeg[t] += 1
        q = [s for s in sub if indeg[s] == 0]; n = 0
        while q:
            s = q.pop(); n += 1
            for t in succ[s]:
                if t in subset:
                    indeg[t] -= 1
                    if indeg[t] == 0:
                        q.append(t)
        if n < len(sub):
            return 'node %s avoided forever' % (v,)
    return 'OK (%d reachable configurations)' % len(succ)

if __name__ == '__main__':
    T = load(sys.argv[1])
    xs = list(map(int, sys.argv[2].split()))
    init = [(xs[i], xs[i + 1]) for i in range(0, len(xs), 2)]
    a = list(map(int, sys.argv[3:]))
    for C, R in zip(a[::2], a[1::2]):
        print(C, R, check(T, init, C, R), flush=True)
