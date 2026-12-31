"""Exhaustive checker on the ring: FSYNC, phi = 1, every crash schedule with at most F crashes
(any robots, any rounds, phase a = before Look, phase b = between Compute and Move).
A run is good iff it reaches a configuration in which no correct robot is enabled and every node
has been visited.  A repeated state on the current path with a correct robot enabled is a
non-terminating run.  Reports also terminal states in which a crashed robot would be enabled."""
import sys, itertools
sys.setrecursionlimit(100000)
from rules import TABLE, START

def views(n, pos, col):
    occ = {}
    for p, c in zip(pos, col): occ.setdefault(p, []).append(c)
    out = []
    for i, p in enumerate(pos):
        own = list(occ[p]); own.remove(col[i])
        L = tuple(sorted(occ.get((p - 1) % n, ()))); R = tuple(sorted(occ.get((p + 1) % n, ())))
        if L <= R: out.append(((col[i], tuple(sorted(own)), L, R), -1, +1))
        else: out.append(((col[i], tuple(sorted(own)), R, L), +1, -1))
    return out

def actions(n, pos, col):
    """per robot: (newcol, newpos) or None if not enabled."""
    res = []
    for i, (k, da, db) in enumerate(views(n, pos, col)):
        a = TABLE.get(k)
        if a is None: res.append(None); continue
        nc, mv = a
        d = 0 if mv == 0 else (da if mv == 'A' else db)
        res.append((nc, (pos[i] + d) % n))
    return res

def check(n, F, maxdepth=None, want_trace=False):
    pos0 = tuple(p % n for p in START[0]); col0 = tuple(START[1])
    k = len(pos0)
    good = set(); fails = []; strict_bad = [0]; stack = []
    def rec(pos, col, alive, budget, visited, path):
        st = (pos, col, alive, budget, visited)
        if st in good: return True
        acts = actions(n, pos, col)
        enabled = [i for i in range(k) if alive[i] and acts[i] is not None]
        if not enabled:
            if len(visited) != n:
                fails.append(('unvisited', n, pos, col, alive, list(stack))); return False
            if any(acts[i] is not None for i in range(k) if not alive[i]): strict_bad[0] += 1
            good.add(st); return True
        if st in path:
            fails.append(('cycle', n, pos, col, alive, list(stack))); return False
        path.add(st)
        alv = [i for i in range(k) if alive[i]]
        choices = [()]
        for m in range(1, budget + 1):
            for S in itertools.combinations(alv, m):
                for ph in itertools.product('ab', repeat=m):
                    choices.append(tuple(zip(S, ph)))
        ok = True
        for ch in choices:
            stack.append((pos, col, alive, ch))
            dead = {i for i, ph in ch if ph == 'a'}
            half = {i for i, ph in ch if ph == 'b'}
            npos = list(pos); ncol = list(col)
            for i in range(k):
                if not alive[i] or i in dead or acts[i] is None: continue
                ncol[i] = acts[i][0]
                if i not in half: npos[i] = acts[i][1]
            nal = tuple(alive[i] and i not in dead and i not in half for i in range(k))
            nvis = visited | frozenset(npos)
            r = rec(tuple(npos), tuple(ncol), nal, budget - len(ch), nvis, path)
            stack.pop()
            if not r:
                ok = False; break
        path.discard(st)
        if ok: good.add(st)
        return ok
    ok = rec(pos0, col0, (True,) * k, F, frozenset(pos0), set())
    return ok, fails[:3], strict_bad[0], len(good)

def show(n, pos, col, alive):
    cells = [[] for _ in range(n)]
    for i, (p, c, a) in enumerate(zip(pos, col, alive)):
        cells[p].append('ABbmf'[i] + str(c) + ('' if a else '*'))
    return ' '.join(','.join(x) if x else '.' for x in cells)

if __name__ == '__main__':
    F = int(sys.argv[1]); lo, hi = int(sys.argv[2]), int(sys.argv[3])
    for n in range(lo, hi + 1):
        ok, fails, sb, ng = check(n, F)
        print(n, ok, sb, ng, flush=True)
        if fails and len(sys.argv) > 4:
            f = fails[0]
            print('  FAIL', f[0], 'final', f[2], f[3], f[4])
            for (p, c, a, ch) in f[5]:
                print('   ', show(n, p, c, a), ' crash:', ch)
            print('   ', show(n, f[2], f[3], f[4]))
