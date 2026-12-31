"""Line search for the crash recovery of the caterpillar team B (3 robots, colours 0,1,2,
rotating heartbeat), see report Section 3.  The gait rules and the pair rules are fixed; the
recovery rules are found by lazy DFS.  Requirement: after one crash of any member, at any time
and phase, the two survivors reach the standard pair (follower OMEGA, leader ELL ahead in the
+ direction) with the crashed robot at distance >= 2 behind, within MAXR rounds.
Symmetric views may not move."""
import sys, itertools
from team_search import view, Need, K

ELL, OMEGA = int(sys.argv[1]), int(sys.argv[2])   # pair colours, a permutation of {0,2}
MAXR = 40

def T(*x): return tuple(sorted(x))
E = ()
def gait_table():
    t = {}
    # P0: tower {b1,m2} at y, f0 at y+1
    def put(c, own, A, B, nc, mv):
        # mv: 0, 'A' (towards A), 'B' (towards B); canonicalise A<=B
        if A > B:
            A, B = B, A
            mv = {'A': 'B', 'B': 'A', 0: 0}[mv]
        t[(c, own, A, B)] = (nc, mv)
    put(1, T(2), E, T(0), 2, 0)
    put(2, T(1), E, T(0), 0, 'B')
    put(0, E, T(1, 2), E, 1, 0)
    # P1: b2 at y, tower {m0,f1} at y+1
    put(2, E, E, T(0, 1), 0, 0)
    put(0, T(1), T(2), E, 1, 0)
    put(1, T(0), T(2), E, 2, 'B')
    # P2: b0, m1, f2
    put(0, E, E, T(1), 1, 'B')
    put(1, E, T(0), T(2), 2, 0)
    put(2, E, T(1), E, 0, 0)
    # pair rules: leader ELL moves away from OMEGA, follower OMEGA moves towards ELL
    put(ELL, E, E, T(OMEGA), ELL, 'A')
    put(OMEGA, E, E, T(ELL), OMEGA, 'B')
    return t

FIXED = gait_table()
assert len(FIXED) == 11, len(FIXED)

def step(pos, col, alive, table, cb):
    newpos = list(pos); newcol = list(col)
    for i in range(len(pos)):
        if not alive[i]: continue
        key, o = view(pos, col, i)
        if key not in table: raise Need(key)
        nc, mv = table[key]
        if key[2] == key[3] and mv != 0: raise RuntimeError
        newcol[i] = nc
        if i == cb: continue
        if mv == 'A': newpos[i] = pos[i] - o
        elif mv == 'B': newpos[i] = pos[i] + o
    return newpos, newcol

INIT = ([0, 0, 1], [1, 2, 0])   # P0: back, mid, front

def run(table, crash):
    pos, col = list(INIT[0]), list(INIT[1]); alive = [True]*3
    r, tc, ph = crash
    for t in range(MAXR):
        if t == tc and ph == 'a': alive[r] = False
        cb = r if (t == tc and ph == 'b') else None
        if t > tc:
            s = [i for i in range(3) if alive[i]]
            a, b = s
            if pos[a] > pos[b]: a, b = b, a
            if pos[b] == pos[a] + 1 and col[a] == OMEGA and col[b] == ELL and pos[r] <= pos[a] - 2:
                return True
        pos, col = step(pos, col, alive, table, cb)
        if cb is not None: alive[cb] = False
    return False

def check(table):
    # fault-free sanity: back to P0 shifted after 3 rounds
    for r in range(3):
        for tc in range(3):
            for ph in 'ab':
                if not run(table, (r, tc, ph)): return False
    return True

sols = []; cnt = [0]
def dfs(table):
    cnt[0] += 1
    if cnt[0] > 2_000_000: return True
    try:
        if check(table):
            sols.append(dict(table)); return True
        return False
    except Need as e:
        k = e.key
        c, own, A, B = k
        acts = [(nc, 0) for nc in range(K)] + ([] if A == B else [(nc, m) for nc in range(K) for m in 'AB'])
        for a in acts:
            table[k] = a
            if dfs(table): return True
            del table[k]
        return False

dfs(dict(FIXED))
print('nodes', cnt[0], 'found', bool(sols))
if sols:
    for k in sorted(set(sols[0]) - set(FIXED), key=str):
        print(k, '->', sols[0][k])
