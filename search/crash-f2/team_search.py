"""Search for a 3-robot travelling 'team' on the infinite line that survives one crash.

Model: FSYNC, phi = 1, no chirality, 3 colours (0,1,2), strong multiplicity detection,
a rule fires on a view (own colour, other colours on own node, the two neighbour multisets),
taken up to reflection.  Crash phases: (a) before Look of round t, (b) between Compute and Move
of round t (new colour adopted, no move).

Requirement (necessary for the 2+3 team design of the report, Section 3):
  * fault-free, the team translates periodically with non-zero drift (direction s);
  * after one crash of any member at any time and phase, the two survivors eventually
    translate periodically with drift of the same sign s, and the crashed robot is left
    out of sight.
Rules on symmetric views may change the colour but never move (the adversary would pick the
direction).

Lazy DFS over rule tables: the simulation raises Need(view) at the first unassigned view of a
correct robot; we branch over all actions of that view.
"""
import sys, itertools

K = 3
MAXR = 60

class Need(Exception):
    def __init__(self, key):
        self.key = key

def ms(lst):
    return tuple(sorted(lst))

def view(pos, col, i):
    p = pos[i]
    own = []; L = []; R = []
    for j in range(len(pos)):
        if j == i: continue
        if pos[j] == p: own.append(col[j])
        elif pos[j] == p - 1: L.append(col[j])
        elif pos[j] == p + 1: R.append(col[j])
    L = ms(L); R = ms(R); own = ms(own)
    if L <= R:
        return (col[i], own, L, R), +1   # canonical first side = left (p-1)
    return (col[i], own, R, L), -1       # canonical first side = right

def actions_for(key):
    c, own, A, B = key
    acts = []
    for nc in range(K):
        if A == B:
            acts.append((nc, 0))
        else:
            for mv in (0, 'A', 'B'):
                acts.append((nc, mv))
    # order: 'no-op' first
    acts.sort(key=lambda a: (a != (c, 0),))
    return acts

def step(pos, col, alive, table, crash_b=None):
    """One FSYNC round. crash_b: robot that crashes between Compute and Move."""
    n = len(pos)
    newpos = list(pos); newcol = list(col)
    for i in range(n):
        if not alive[i]: continue
        key, orient = view(pos, col, i)
        if key not in table:
            raise Need(key)
        nc, mv = table[key]
        newcol[i] = nc
        if i == crash_b: continue
        if mv == 'A':
            newpos[i] = pos[i] - orient
        elif mv == 'B':
            newpos[i] = pos[i] + orient
    return newpos, newcol

def norm(pos, col, alive):
    m = min(p for p, a in zip(pos, alive) if a)
    return tuple((p - m if a else None, c, a) for p, c, a in zip(pos, col, alive))

def run(pos, col, alive, table, rounds, crash=None):
    """Simulate; crash = (robot, time, phase). Return (prefix, period, drift) of the
    survivors' normalized states, or None if no repetition / failure."""
    pos = list(pos); col = list(col); alive = list(alive)
    seen = {}
    hist = []
    for t in range(rounds):
        cb = None
        if crash is not None and crash[1] == t:
            if crash[2] == 'a':
                alive[crash[0]] = False
            else:
                cb = crash[0]
        # state
        if crash is None or t > crash[1]:
            st = norm(pos, col, alive)
            m = min(p for p, a in zip(pos, alive) if a)
            # crashed robot must be out of sight to count as a periodic state
            ok = True
            if crash is not None:
                r = crash[0]
                for j in range(len(pos)):
                    if alive[j] and abs(pos[j] - pos[r]) <= 1:
                        ok = False
            key = (st, ok)
            if key in seen:
                t0, m0 = seen[key]
                return (t0, t - t0, m - m0, ok, pos, col)
            seen[key] = (t, m)
        pos, col = step(pos, col, alive, table, cb)
        if cb is not None:
            alive[cb] = False
    return None

def check(table, init, verbose=False):
    pos0, col0 = init
    n = len(pos0)
    alive = [True] * n
    r = run(pos0, col0, alive, table, MAXR)
    if r is None: return False
    t0, per, drift, _, _, _ = r
    if drift == 0: return False
    s = 1 if drift > 0 else -1
    T = t0 + per + 1
    for rob in range(n):
        for t in range(T):
            for ph in 'ab':
                rr = run(pos0, col0, alive, table, MAXR, (rob, t, ph))
                if rr is None: return False
                _, _, d, ok, _, _ = rr
                if d * s <= 0 or not ok:
                    return False
    return True

def search(init, limit=10**6):
    sols = []
    count = [0]
    def dfs(table):
        count[0] += 1
        if count[0] > limit: return True
        try:
            ok = check(table, init)
            if ok:
                sols.append(dict(table))
                return True
            return False
        except Need as e:
            key = e.key
            for a in actions_for(key):
                table[key] = a
                if dfs(table): return True
                del table[key]
            return False
    dfs({})
    return sols, count[0]

def inits():
    # 3 robots, distinct colours, footprint <= 3 consecutive nodes, possibly towers
    out = set()
    for ps in itertools.product(range(3), repeat=3):
        if min(ps) != 0: continue
        occ = sorted(set(ps))
        if occ != list(range(len(occ))): continue
        for cs in itertools.permutations(range(3)):
            cfg = tuple(sorted(zip(ps, cs)))
            mir = tuple(sorted((max(ps) - p, c) for p, c in cfg))
            out.add(min(cfg, mir))
    return sorted(out)

if __name__ == '__main__':
    lim = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    for cfg in inits():
        pos = [p for p, c in cfg]; col = [c for p, c in cfg]
        sols, cnt = search((pos, col), lim)
        print(cfg, 'nodes', cnt, 'FOUND' if sols else '-', flush=True)
        if sols:
            for k, v in sorted(sols[0].items(), key=str):
                print('   ', k, '->', v)
