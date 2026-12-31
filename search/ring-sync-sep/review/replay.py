"""Independent referee check of Theorem 2 (ring-ssync-async-separation.md).

Written from scratch (does not import lsim_counterexample.py).
1. SSYNC reachability of P from {A@0,B@1,C@2}, configurations as node -> multiset.
2. Exhaustive ASYNC state-space search of LSim(P) (Look / Compute-end / Move as three
   separate atomic events, lights changed at Compute end, phi = 1) and of a two-phase
   variant LSim2 (commit sigma in one cycle, move in a later cycle).  For every ASYNC
   state with no half-done effect, the projected simulated configuration must be
   SSYNC-reachable.  Report the shortest violating schedule.
"""
import itertools, sys
from collections import deque

N = 9
PHI = 1

def dist(a, b):
    d = (a - b) % N
    return min(d, N - d)

# ---------- P on a configuration given as tuple of (pos, colour) ----------
def side(conf, p):
    return tuple(sorted(c for (q, c) in conf if q == p % N))

def P(conf, i):
    """returns list of possible (colour, newpos) or None if disabled"""
    p, c = conf[i]
    if len(side(conf, p)) != 1:
        return None
    L, R = side(conf, p - 1), side(conf, p + 1)
    if c in ('B', 'C'):
        want = ('C',) if c == 'B' else ('B',)
        ts = [d for d, s in ((-1, L), (1, R)) if s == want]
        if not ts:
            return None
        return [(c, (p + d) % N) for d in ts]  # two entries = symmetric, scheduler picks
    if c == 'A' and L == () and R == ():
        return [("A'", p)]
    return None

def ms(conf):
    return tuple(sorted(conf))

def ssync_reach(start):
    seen = {ms(start)}
    todo = [tuple(start)]
    while todo:
        conf = todo.pop()
        en = [i for i in range(len(conf)) if P(conf, i)]
        for r in range(1, len(en) + 1):
            for S in itertools.combinations(en, r):
                for choice in itertools.product(*[P(conf, i) for i in S]):
                    new = list(conf)
                    for i, (col, pos) in zip(S, choice):
                        new[i] = (pos, col)
                    if ms(new) not in seen:
                        seen.add(ms(new)); todo.append(tuple(new))
    return seen

START = ((0, 'A'), (1, 'B'), (2, 'C'))
REACH = ssync_reach(START)

# ---------- ASYNC search ----------
# robot state: (pos, sigma, light, phase, pending)
# phase 0 idle, 1 looked (pending = (sigma', light', dest)), 2 computed (pending = dest)
def visible_lights(st, i):
    p = st[i][0]
    return [st[j][2] for j in range(len(st)) if j != i and dist(st[j][0], p) <= PHI]

def simconf(st):
    return tuple((r[0], r[1]) for r in st)

def compute_lsim(st, i):
    pos, sig, li, _, _ = st[i]
    vis = visible_lights(st, i)
    out = []
    if li == 'T':
        if all(v in ('T', 'S') for v in vis):
            d = P(simconf(st), i)
            if d is None:
                return [(sig, 'M', pos)]
            return [(c, 'M', q) for (c, q) in d]
        if 'M' in vis:
            return [(sig, 'W', pos)]
        return [(sig, 'T', pos)]
    if li == 'M':
        return [(sig, 'S' if 'T' not in vis else 'M', pos)]
    if li == 'S':
        return [(sig, 'F' if all(v in ('S', 'F') for v in vis) else 'S', pos)]
    if li == 'F':
        return [(sig, 'T' if all(v in ('F', 'T') for v in vis) else 'F', pos)]
    if li == 'W':
        return [(sig, 'T' if 'M' not in vis else 'W', pos)]

# LSim2: T -> Mc (commit sigma, remember destination, do not move)
#        Mc -> Mv and move, once no visible T
#        Mv -> S once no visible T ; W waits while any Mc/Mv visible.
# destination stored as an absolute node (an oracle; a real robot on an unoriented
# ring cannot store a direction in general) - this only makes the variant stronger.
def compute_lsim2(st, i):
    pos, sig, li, _, _ = st[i]
    vis = visible_lights(st, i)
    busy = any(v in ('Mc', 'Mv') for v in vis)
    if isinstance(li, tuple):  # ('Mc', dest)
        dest = li[1]
        return [(sig, 'Mv', dest) if 'T' not in vis else (sig, li, pos)]
    if li == 'T':
        if all(v in ('T', 'S') for v in vis):
            d = P(simconf(st), i)
            if d is None:
                return [(sig, 'Mv', pos)]
            return [(c, ('Mc', q), pos) for (c, q) in d]
        if busy:
            return [(sig, 'W', pos)]
        return [(sig, 'T', pos)]
    if li == 'Mv':
        return [(sig, 'S' if 'T' not in vis else 'Mv', pos)]
    if li == 'S':
        return [(sig, 'F' if all(v in ('S', 'F') for v in vis) else 'S', pos)]
    if li == 'F':
        return [(sig, 'T' if all(v in ('F', 'T') for v in vis) else 'F', pos)]
    if li == 'W':
        return [(sig, 'T' if not busy else 'W', pos)]

def norm_light(li):
    return 'Mc' if isinstance(li, tuple) else li

def search(compute, name, light_vis=norm_light):
    def vl(st, i):
        p = st[i][0]
        return [light_vis(st[j][2]) for j in range(len(st)) if j != i and dist(st[j][0], p) <= PHI]
    global visible_lights
    old = visible_lights
    visible_lights = vl
    init = tuple((p, c, 'T', 0, None) for (p, c) in START)
    par = {init: None}
    q = deque([init])
    bad = None
    while q:
        st = q.popleft()
        # check: no half-done simulated effect (sigma committed but position pending)
        half = any(r[3] == 2 and r[4] != r[0] for r in st) or any(
            isinstance(r[2], tuple) for r in st)
        if not half and ms(simconf(st)) not in REACH:
            bad = st; break
        for i, r in enumerate(st):
            pos, sig, li, ph, pend = r
            succ = []
            if ph == 0:
                for dec in compute(st, i):
                    succ.append((('Look', i), (pos, sig, li, 1, dec)))
            elif ph == 1:
                s2, l2, dest = pend
                succ.append((('Compute', i), (pos, s2, l2, 2, dest)))
            else:
                succ.append((('Move', i), (pend, sig, li, 0, None)))
            for ev, nr in succ:
                ns = st[:i] + (nr,) + st[i + 1:]
                if ns not in par:
                    par[ns] = (st, ev); q.append(ns)
    visible_lights = old
    print(f'{name}: explored {len(par)} ASYNC states')
    if bad is None:
        print(f'{name}: no reachable ASYNC state projects to an SSYNC-unreachable configuration')
        return
    path = []
    s = bad
    while par[s] is not None:
        s, ev = par[s]; path.append(ev)
    path.reverse()
    names = 'efg'
    print(f'{name}: VIOLATION, shortest schedule ({len(path)} events):',
          ' '.join(f'{e}({names[i]})' for e, i in path))
    print('   simulated configuration:', ms(simconf(bad)))

print('SSYNC-reachable simulated configurations:')
for c in sorted(REACH):
    print('  ', c)
tgt = ms(((0, "A'"), (1, 'C'), (2, 'B')))
print('target', tgt, 'SSYNC-reachable:', tgt in REACH)
search(compute_lsim, 'LSim')
search(compute_lsim2, 'LSim2 (two-phase, oracle destination)')
