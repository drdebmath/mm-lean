"""[Ooshita2024Crash] Algorithm 1 at f = 1 (3 robots, colours F0 F1 B0 B1 S1), FSYNC, phi = 1, rings
without orientation, simulated with EVERY adversary choice:
  * a robot whose decided direction is ambiguous (the view does not fix it) moves either way;
  * at most one robot crashes, at any round, either before its Compute (frozen as it is) or
    between Compute and Move (it takes its new colour and does not move) -- the source's
    "a robot can crash between two consecutive phases".
Perpetual exploration: every node is visited infinitely often by a robot that has not crashed.
The check: build the reachable state graph from the designated start (F0 and S1 on node 0, B0 on
node 1); for every node v, the states in which no live robot stands on v must contain no cycle
reachable ... (an infinite path avoiding live visits of v from some point on)."""
import sys
from collections import defaultdict
F = lambda i: ('F', i); Bc = lambda i: ('B', i); S1 = ('S', 1)

def decide(cr, Cm, C0, Cp):
    """Algorithm 1, f = 1: returns a list of (new colour, move) with move in {-1, 0, 1} relative
    to the robot's own left/right (the view (Cm, C0, Cp) as given); several entries = the scheduler
    picks."""
    Call = Cm | C0 | Cp
    idx = [c[1] for c in Call if c[0] in 'FB']
    m = max(idx) if idx else 0
    Fm, Bm = ('F', m), ('B', m)
    out = []
    if cr[0] == 'S':                       # i = 1
        js = [j for j, Cj in ((-1, Cm), (1, Cp)) if Bm in Cj]
        if Fm in C0 and js:
            return [(cr, -j) for j in js]                        # S1: move toward C_{-j}
        if [j for j, Cj in ((-1, Cm), (1, Cp)) if Bm in Cj and Fm not in Cj]:
            return [(Fm, 0)]                                      # S2
        return [(F(m + 1), 0)]                                    # S3
    if cr == Fm:
        js = [j for j, Cj in ((-1, Cm), (1, Cp)) if Bm in Cj]
        if js:
            return [(cr, -j) for j in js]                         # F1
        return [(Bc(m + 1), -1), (Bc(m + 1), 1)]                 # F2 (Bm not in C-1 u C1)
    if cr == Bm:
        js = [j for j, Cj in ((-1, Cm), (1, Cp)) if Fm in Cj]    # B1: Fm in C_{-j}: move toward C_{-j}
        if js:
            return [(cr, j) for j in js]
        if Fm in C0:
            return [(Bc(m + 1), 0)]                               # B2
    return [(cr, 0)]

def succ(n, st):
    pos, col, crashed = st       # crashed: None or robot index
    k = len(pos)
    def cset(p): return frozenset(col[i] for i in range(k) if pos[i] == p % n)
    opts = []
    for i in range(k):
        if crashed == i:
            opts.append([(pos[i], col[i])]); continue
        Cm, C0, Cp = cset(pos[i] - 1), cset(pos[i]), cset(pos[i] + 1)
        o = set()
        for nc, mv in decide(col[i], Cm, C0, Cp):
            o.add(((pos[i] + mv) % n, nc))
        opts.append(sorted(o))
    res = set()
    import itertools
    for combo in itertools.product(*opts):
        npos = tuple(x[0] for x in combo); ncol = tuple(x[1] for x in combo)
        res.add((npos, ncol, crashed))
        if crashed is None:
            for i in range(k):
                # crash before Compute: robot i keeps position and colour
                p2 = list(npos); c2 = list(ncol); p2[i] = pos[i]; c2[i] = col[i]
                res.add((tuple(p2), tuple(c2), i))
                # crash between Compute and Move: new colour, old position
                p3 = list(npos); p3[i] = pos[i]
                res.add((tuple(p3), ncol, i))
    return res

def check(n):
    start = ((0, 0, 1), (F(0), S1, Bc(0)), None)
    seen = {start}; stack = [start]; G = {}
    while stack:
        s = stack.pop()
        G[s] = succ(n, s)
        for t in G[s]:
            if t not in seen: seen.add(t); stack.append(t)
    # a node v fails if some reachable cycle has no live robot on v
    for v in range(n):
        def ok(s): return any(s[0][i] == v and s[2] != i for i in range(3))
        sub = {s for s in G if not ok(s)}
        # does the subgraph induced by sub contain a cycle?  (Kahn on sub)
        indeg = defaultdict(int)
        for s in sub:
            for t in G[s]:
                if t in sub: indeg[t] += 1
        q = [s for s in sub if indeg[s] == 0]; removed = 0
        while q:
            s = q.pop(); removed += 1
            for t in G[s]:
                if t in sub:
                    indeg[t] -= 1
                    if indeg[t] == 0: q.append(t)
        if removed < len(sub):
            return ("FAIL", v, len(G))
    return ("ok", len(G))

if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for n in range(lo, hi + 1):
        print(n, check(n), flush=True)
