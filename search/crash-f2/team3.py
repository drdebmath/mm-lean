"""For every colour schedule of the caterpillar gait (colours of back, mid, front in the three
phases, each a permutation of {0,1,2}) and every pair colouring (ELL, OMEGA), build the fixed
gait + pair rules, reject inconsistent tables, then lazily search recovery rules (one crash,
team alone on the line).  Colour relabelling symmetry: phase-0 colours fixed to (0,1,2)."""
import sys, itertools
from team_search import view, Need, K

MAXR = 30
E = ()
def T(*x): return tuple(sorted(x))

def build(c0, c1, c2, ell, om):
    t = {}
    def put(c, own, A, B, nc, mv):
        A = T(*A); B = T(*B); own = T(*own)
        if A > B:
            A, B = B, A; mv = {'A': 'B', 'B': 'A', 0: 0}[mv]
        k = (c, own, A, B)
        if k in t and t[k] != (nc, mv): return False
        if A == B and mv != 0: return False
        t[k] = (nc, mv); return True
    b0, m0, f0 = c0; b1, m1, f1 = c1; b2, m2, f2 = c2
    ok = all([
        put(b0, [m0], [], [f0], b1, 0), put(m0, [b0], [], [f0], m1, 'B'), put(f0, [], [b0, m0], [], f1, 0),
        put(b1, [], [], [m1, f1], b2, 0), put(m1, [f1], [b1], [], m2, 0), put(f1, [m1], [b1], [], f2, 'B'),
        put(b2, [], [], [m2], b0, 'B'), put(m2, [], [b2], [f2], m0, 0), put(f2, [], [m2], [], f0, 0),
        put(ell, [], [], [om], ell, 'A'), put(om, [], [], [ell], om, 'B')])
    return t if ok else None

def run(table, init, crash, ell, om):
    pos, col = list(init[0]), list(init[1]); alive = [True]*3
    r, tc, ph = crash
    for t in range(MAXR):
        if t == tc and ph == 'a': alive[r] = False
        cb = r if (t == tc and ph == 'b') else None
        if t > tc:
            a, b = [i for i in range(3) if alive[i]]
            if pos[a] > pos[b]: a, b = b, a
            if pos[b] == pos[a] + 1 and col[a] == om and col[b] == ell and pos[r] <= pos[a] - 2:
                return True
        newpos = list(pos); newcol = list(col)
        for i in range(3):
            if not alive[i]: continue
            key, o = view(pos, col, i)
            if key not in table: raise Need(key)
            nc, mv = table[key]
            newcol[i] = nc
            if i == cb: continue
            if mv == 'A': newpos[i] = pos[i] - o
            elif mv == 'B': newpos[i] = pos[i] + o
        pos, col = newpos, newcol
        if cb is not None: alive[cb] = False
    return False

def check(table, init, ell, om):
    for tc in range(3):
        for r in range(3):
            for ph in 'ab':
                if not run(table, init, (r, tc, ph), ell, om): return False
    return True

def search(fixed, init, ell, om, limit):
    cnt = [0]; sol = []
    def dfs(table):
        cnt[0] += 1
        if cnt[0] > limit: return True
        try:
            if check(table, init, ell, om):
                sol.append(dict(table)); return True
            return False
        except Need as e:
            k = e.key; c, own, A, B = k
            acts = [(nc, 0) for nc in range(K)] + ([] if A == B else [(nc, m) for nc in range(K) for m in 'AB'])
            for a in acts:
                table[k] = a
                if dfs(table): return True
                del table[k]
            return False
    dfs(dict(fixed))
    return sol, cnt[0]

if __name__ == '__main__':
    limit = int(sys.argv[1])
    perms = list(itertools.permutations(range(3)))
    c0 = (0, 1, 2)
    for c1 in perms:
        for c2 in perms:
            # every robot changes colour in at least... (no constraint imposed)
            for ell, om in itertools.permutations(range(3), 2):
                fixed = build(c0, c1, c2, ell, om)
                if fixed is None: continue
                init = ([0, 0, 1], list(c0))
                sol, cnt = search(fixed, init, ell, om, limit)
                if sol:
                    print('FOUND', c0, c1, c2, (ell, om), cnt, flush=True)
                    for k in sorted(set(sol[0]) - set(fixed), key=str):
                        print('   ', k, sol[0][k])
                elif cnt <= limit:
                    print('exhausted', c0, c1, c2, (ell, om), cnt, flush=True)
