"""SAT with lazy cycle constraints for crash-tolerant exploration by luminous robots (see
c/lum3.c for the model): three robots, C colours, FSYNC, visibility 1, at most one crash.

For a fixed start, the formula has
  * A[v,a]: the table's action a on view v (exactly one per view);
  * R[s]: state s is reachable; R[start];
  * N[s,i,d]: robot i in state s can end at d = (position, colour) (forced by A);
  * R[s] & N[s,0,d0] & N[s,1,d1] & N[s,2,d2] -> R[t] for every adversary choice (directions, and
    whether and how one robot crashes).
A proposed table is checked exactly (cycle avoiding some node among reachable states). For an
adversary cycle s_1 -> ... -> s_m -> s_1 we add: not R[s_1] or not (the actions used on the cycle).
UNSAT means no algorithm explores from this start.

usage: python lum_sat.py n C [start p1 p2 c0 c1 c2]"""
import sys, itertools, time
from pysat.solvers import Cadical153

n, C = int(sys.argv[1]), int(sys.argv[2])
NOCRASH = '--nocrash' in sys.argv

def ms(cnt): return tuple(cnt)

def view(state, i):
    pos, col, cr = state
    x = pos[i]
    cl, c0, crr = [0] * C, [0] * C, [0] * C
    for j in range(3):
        if pos[j] == x: c0[col[j]] += 1
        elif pos[j] == (x - 1) % n: cl[col[j]] += 1
        elif pos[j] == (x + 1) % n: crr[col[j]] += 1
    L, M, Rr = tuple(cl), tuple(c0), tuple(crr)
    a, b = min(L, Rr), max(L, Rr)
    sym = L == Rr
    firstdir = -1 if L <= Rr else 1
    return (col[i], M, a, b), sym, firstdir

def actions(v):
    sym = v[2] == v[3]
    return [(c, m) for c in range(C) for m in (range(2) if sym else range(3))]

def dests(state, i, act, sym, fd):
    pos, col, cr = state
    x = pos[i]; c, m = act
    if m == 0: return [(x, c)]
    if sym: return [((x - 1) % n, c), ((x + 1) % n, c)]
    d = fd if m == 1 else -fd
    return [((x + d) % n, c)]

def solve_start(start):
    var = {}
    def V(key):
        if key not in var: var[key] = len(var) + 1
        return var[key]
    S = Cadical153()
    # explore the over-approximate state space (any action)
    s0 = start
    states = {s0}; todo = [s0]; trans = []   # (s, [(robot, dest, Nvar)...], t)
    views = {}
    while todo:
        s = todo.pop()
        pos, col, cr = s
        info = []
        for i in range(3):
            if cr == i: info.append(None); continue
            v, sym, fd = view(s, i)
            views.setdefault(v, None)
            opts = {}
            for a in actions(v):
                for d in dests(s, i, a, sym, fd):
                    opts.setdefault(d, []).append(a)
            info.append((v, opts))
        crash_opts = [None] + ([] if (cr != 3 or NOCRASH) else [(j, aft) for j in range(3) for aft in (0, 1)])
        for co in crash_opts:
            per = []
            for i in range(3):
                if cr == i:
                    per.append([((pos[i], col[i]), None)]); continue
                v, opts = info[i]
                if co and co[0] == i:
                    if co[1] == 0:
                        per.append([((pos[i], col[i]), None)])
                    else:   # crash after compute: new colour, no move
                        cols = {}
                        for a in actions(v): cols.setdefault(a[0], []).append(a)
                        per.append([((pos[i], c), ('C', s, i, c, tuple(acts))) for c, acts in cols.items()])
                    continue
                per.append([(d, ('N', s, i, d, tuple(acts))) for d, acts in opts.items()])
            for combo in itertools.product(*per):
                npos = tuple(d[0] for d, _ in combo); ncol = tuple(d[1] for d, _ in combo)
                ncr = cr if cr != 3 else (co[0] if co else 3)
                t = (npos, ncol, ncr)
                trans.append((s, [k for _, k in combo if k is not None], t))
                if t not in states: states.add(t); todo.append(t)
    # table variables
    for v in views:
        lits = [V(('A', v, a)) for a in actions(v)]
        S.add_clause(lits)
        for x, y in itertools.combinations(lits, 2): S.add_clause([-x, -y])
    # N variables: action -> N
    nvars = {}
    for s, keys, t in trans:
        for k in keys:
            if k in nvars: continue
            kind, ss, i, d, acts = k
            nv = V(k); nvars[k] = nv
            v = view(ss, i)[0]
            for a in acts: S.add_clause([-V(('A', v, a)), nv])
    S.add_clause([V(('R', s0))])
    for s, keys, t in trans:
        S.add_clause([-V(('R', s))] + [-nvars[k] for k in keys] + [V(('R', t))])
    print(f'  states {len(states)}, views {len(views)}, transitions {len(trans)}, vars {len(var)}', flush=True)
    # successor structure for the checker
    it = 0
    while True:
        it += 1
        if not S.solve(): return None, it
        model = set(l for l in S.get_model() if l > 0)
        table = {v: a for v in views for a in actions(v) if V(('A', v, a)) in model}
        cyc = find_cycle(s0, table)
        if cyc is None: return table, it
        lits = [-V(('R', cyc[0][0]))]
        used = set()
        for (s, i_v_a) in cyc:
            for (v, a) in i_v_a: used.add((v, a))
        lits += [-V(('A', v, a)) for v, a in used]
        S.add_clause(lits)
        if it % 200 == 0: print('   iteration', it, 'clause size', len(lits), flush=True)

def succ_table(s, table):
    pos, col, cr = s
    per = []; acts = []
    for i in range(3):
        if cr == i: per.append([(pos[i], col[i])]); acts.append(None); continue
        v, sym, fd = view(s, i); a = table[v]
        per.append(dests(s, i, a, sym, fd)); acts.append((v, a))
    out = []
    crash_opts = [None] + ([] if (cr != 3 or NOCRASH) else [(j, aft) for j in range(3) for aft in (0, 1)])
    for co in crash_opts:
        pp = [list(x) for x in per]
        used = [a for a in acts if a]
        for i in range(3):
            if co and co[0] == i:
                pp[i] = [(pos[i], col[i])] if co[1] == 0 else [(pos[i], acts[i][1][0])]
        for combo in itertools.product(*pp):
            t = (tuple(d[0] for d in combo), tuple(d[1] for d in combo), cr if cr != 3 else (co[0] if co else 3))
            out.append((t, used))
    return out

def find_cycle(s0, table):
    """an adversary cycle avoiding some node, among states reachable under the table, as a list of
    (state, actions used leaving it); None if there is none."""
    seen = {s0}; todo = [s0]; G = {}
    while todo:
        s = todo.pop(); G[s] = succ_table(s, table)
        for t, _ in G[s]:
            if t not in seen: seen.add(t); todo.append(t)
    for x in range(n):
        alive = {s for s in seen if x not in s[0]}
        changed = True
        while changed:
            changed = False
            for s in list(alive):
                if not any(t in alive for t, _ in G[s]): alive.discard(s); changed = True
        if alive:
            # walk inside alive until a state repeats
            s = next(iter(alive)); path = []; index = {}
            while s not in index:
                index[s] = len(path)
                t, used = next((t, u) for t, u in G[s] if t in alive)
                path.append((s, used)); s = t
            return path[index[s]:]
    return None

if __name__ == '__main__':
    if 'start' in sys.argv:
        k = sys.argv.index('start'); p1, p2, c0, c1, c2 = map(int, sys.argv[k + 1:k + 6])
        starts = [((0, p1, p2), (c0, c1, c2), 3)]
    else:
        starts = [((0, p1, p2), (c0, c1, c2), 3) for p1 in range(n) for p2 in range(p1, n)
                  for c0 in range(C) for c1 in range(C) for c2 in range(C)]
    for st in starts:
        t0 = time.time()
        table, it = solve_start(st)
        print(st, 'ALGORITHM FOUND' if table else 'impossible (UNSAT)', 'iterations', it, '%.1fs' % (time.time() - t0), flush=True)
        if table: print(table); break
