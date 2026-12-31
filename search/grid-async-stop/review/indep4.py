"""Referee's INDEPENDENT re-implementation of the 4-robot ASYNC algorithm of proof/grid-async-terminating.md,
written from the rule list of Section 4.1 only (no import from the authors' model.py / alg4.py).

Model (Nagahama-Ooshita-Inoue IJNC 2022, Sec. 2): phi = 1, no chirality (a robot gets all 8 views; if several
(view, rule) pairs match, the scheduler picks one), towers allowed, a robot sees its own colour, the multiset on
its node, and the multisets (or bottom = wall) on its 4 neighbours.  'Enabled' = some view matches some guard
(paper's definition; null actions would also count).  Terminal = no robot enabled.

usage: python indep4.py seq H        strict sequential run, all 3<=m,n<=H
       python indep4.py async H      exhaustive ASYNC check, all 3<=m,n<=H
       python indep4.py mutate       mutation tests of the ASYNC checker"""
import sys
from collections import Counter

WALL = 'X'
EMP = ()
def ms(*cs): return tuple(sorted(cs))
G = {EMP, WALL}
GM = {EMP, WALL, ms('m')}
def one(v): return {v}

# guard: (own, node multiset, N-set, E-set, S-set, W-set) -> (new colour, move in guard frame: None/N/E/S/W)
R = {
 'A1': ('a', ms('a'), one(ms('b')), GM, GM, GM, ('a', 'N')),
 'B1': ('b', ms('a','b'), one(ms('c')), GM, GM, GM, ('b', 'N')),
 'C1': ('c', ms('b','c'), one(EMP), G, one(ms('a')), G, ('c', 'N')),
 'R1': ('c', ms('b','c'), one(WALL), G, one(ms('a')), G, ('a', None)),
 'R2': ('a', ms('a'), one(ms('a','b')), G, GM, G, ('c', None)),
 'G1': ('c', ms('b','c'), one(WALL), one(EMP), one(ms('a')), one(ms('m')), ('e', None)),
 'G2': ('b', ms('b','e'), one(WALL), one(EMP), one(ms('a')), one(ms('m')), ('b', 'E')),
 'G3': ('m', ms('m'), one(WALL), one(ms('e')), one(EMP), G, ('m', 'E')),
 'G4': ('m', ms('e','m'), one(WALL), one(ms('b')), one(ms('a')), G, ('m', 'E')),
 'G5': ('b', ms('b','m'), one(WALL), G, one(EMP), one(ms('e')), ('b', 'S')),
 'G6': ('a', ms('a'), one(ms('e')), one(ms('b')), G, G, ('a', 'E')),
 'G7': ('e', ms('e'), one(WALL), one(ms('m')), one(EMP), G, ('m', None)),
 'G8': ('m', ms('m'), one(WALL), G, one(ms('a','b')), one(ms('m')), ('a', None)),
 'G9': ('a', ms('a','b'), one(ms('a')), G, one(EMP), G, ('c', None)),
 'H1': ('b', ms('b','c'), one(ms('m')), one(EMP), one(ms('a')), one(WALL), ('b', 'E')),
 'H2': ('a', ms('a'), one(ms('c')), one(EMP), G, one(WALL), ('a', 'N')),
 'H3': ('c', ms('a','c'), one(ms('m')), one(ms('b')), G, one(WALL), ('c', 'N')),
 'H4': ('m', ms('c','m'), one(WALL), one(EMP), one(ms('a')), one(WALL), ('m', 'E')),
 'H5': ('a', ms('a'), one(ms('c')), one(ms('b')), G, one(WALL), ('c', None)),
 'H6': ('c', ms('c'), one(ms('c')), one(ms('b')), G, one(WALL), ('c', 'E')),
 'H7': ('c', ms('c'), one(WALL), one(ms('m')), one(EMP), one(WALL), ('m', None)),
 'H8': ('m', ms('m'), one(WALL), G, one(ms('b','c')), one(ms('m')), ('a', None)),
}
WD = {'N': (-1, 0), 'E': (0, 1), 'S': (1, 0), 'W': (0, -1)}
ORDER = ['N', 'E', 'S', 'W']
# the 8 frames: a frame maps guard direction index j (N,E,S,W) to a world direction index
FRAMES = [tuple((j + k) % 4 for j in range(4)) for k in range(4)] + [tuple((k - j) % 4 for j in range(4)) for k in range(4)]

def occupancy(conf):
    occ = {}
    for (r, c, col) in conf: occ.setdefault((r, c), []).append(col)
    return {p: tuple(sorted(v)) for p, v in occ.items()}

def options(conf, i, m, n, occ, rules=R):
    """set of (rule, new colour, world move or None) the scheduler may pick for robot i; empty = not enabled"""
    r, c, col = conf[i]
    world = []
    for d in ORDER:
        rr, cc = r + WD[d][0], c + WD[d][1]
        world.append(occ.get((rr, cc), EMP) if 0 <= rr < m and 0 <= cc < n else WALL)
    out = set()
    for f in FRAMES:
        loc = [world[f[j]] for j in range(4)]
        for name, (own, node, gN, gE, gS, gW, (nc, mv)) in rules.items():
            if own == col and node == occ[(r, c)] and loc[0] in gN and loc[1] in gE and loc[2] in gS and loc[3] in gW:
                wm = None if mv is None else ORDER[f[ORDER.index(mv)]]
                out.add((name, nc, wm))
    return out

INIT = ((0, 0, 'm'), (1, 0, 'a'), (1, 0, 'b'), (2, 0, 'c'))

def step(conf, i, nc, wm):
    r, c, _ = conf[i]
    if wm: r, c = r + WD[wm][0], c + WD[wm][1]
    return conf[:i] + ((r, c, nc),) + conf[i + 1:]

def seq(m, n, rules=R, init=INIT):
    conf = init; vis = {(r, c) for r, c, _ in conf}; seen = {conf}; used = Counter()
    while True:
        occ = occupancy(conf)
        en = [(i, options(conf, i, m, n, occ, rules)) for i in range(len(conf))]
        en = [(i, o) for i, o in en if o]
        if not en: return ('OK' if len(vis) == m * n else 'UNVISITED'), len(seen) - 1, used, conf
        acts = {(nc, wm) for (_, nc, wm) in en[0][1]}
        if len(en) != 1 or len(acts) != 1: return 'MULTI', len(seen), en, conf
        i = en[0][0]; nc, wm = next(iter(acts))
        if nc != conf[i][2] and wm: return 'IMPURE', len(seen), en, conf
        if nc == conf[i][2] and not wm: return 'NULL', len(seen), en, conf
        used[next(iter(en[0][1]))[0]] += 1
        conf = step(conf, i, nc, wm)
        if not (0 <= conf[i][0] < m and 0 <= conf[i][1] < n): return 'OFFGRID', 0, en, conf
        vis.add(conf[i][:2])
        if conf in seen: return 'LOOP', len(seen), None, conf
        seen.add(conf)

def async_check(m, n, rules=R, init=INIT, colour_at_move=False, limit=3_000_000):
    """Exhaustive ASYNC: each robot cycle = Look (decision fixed on the snapshot, frame chosen by adversary),
    then colour-change event (end of Compute; visible from then on), then Move event; all events of all robots
    interleaved arbitrarily.  A Look of a non-enabled robot is a null cycle (omitted: it changes nothing).
    colour_at_move=True: alternative reading where the new colour appears only with the move (one event).
    Checks: no cycle (so every fair execution reaches a state without pending actions and no enabled robot),
    every terminal state visited all nodes, and records the max number of simultaneously pending actions and of
    simultaneously enabled robots."""
    k = len(init)
    st0 = (init, (None,) * k, frozenset((r, c) for r, c, _ in init))
    def succ(st):
        conf, pend, vis = st
        occ = occupancy(conf); out = []; nen = 0
        for i in range(k):
            p = pend[i]
            if p is None:
                ops = options(conf, i, m, n, occ, rules)
                if ops: nen += 1
                for (_, nc, wm) in ops:
                    if colour_at_move: q = ('M', nc, wm)
                    else: q = ('C', nc, wm) if nc != conf[i][2] else ('M', nc, wm)
                    out.append((conf, pend[:i] + (q,) + pend[i + 1:], vis))
            elif p[0] == 'C':
                _, nc, wm = p
                nconf = step(conf, i, nc, None)
                out.append((nconf, pend[:i] + ((('M', nc, wm) if wm else None),) + pend[i + 1:], vis))
            else:
                _, nc, wm = p
                nconf = step(conf, i, nc, wm)
                r, c, _ = nconf[i]
                assert 0 <= r < m and 0 <= c < n
                out.append((nconf, pend[:i] + (None,) + pend[i + 1:], vis | {(r, c)}))
        return out, nen
    WHITE, GREY, BLACK = 0, 1, 2
    mark = {st0: GREY}; S = dict(states=1, terminal=0, bad_terminal=0, cycle=False, maxpend=0, maxenabled=0)
    o, ne = succ(st0); S['maxenabled'] = ne
    stack = [(st0, iter(o))]
    while stack:
        st, it = stack[-1]
        nx = next(it, None)
        if nx is None: mark[st] = BLACK; stack.pop(); continue
        c = mark.get(nx, WHITE)
        if c == GREY: S['cycle'] = True; continue
        if c == BLACK: continue
        mark[nx] = GREY; S['states'] += 1
        if S['states'] > limit: S['aborted'] = True; return S
        o, ne = succ(nx)
        S['maxenabled'] = max(S['maxenabled'], ne)
        S['maxpend'] = max(S['maxpend'], sum(p is not None for p in nx[1]))
        if not o:
            S['terminal'] += 1
            if len(nx[2]) != m * n: S['bad_terminal'] += 1
        stack.append((nx, iter(o)))
    return S

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'seq':
        H = int(sys.argv[2]); bad = 0; tot = Counter()
        for m in range(3, H + 1):
            for n in range(3, H + 1):
                s, t, u, conf = seq(m, n)
                if s != 'OK': bad += 1; print('FAIL', m, n, s, t, u, conf)
                else: tot.update(u)
        print('grids', (H - 2) ** 2, 'bad', bad); print('rule uses', sorted(tot.items()))
    elif mode == 'async':
        H = int(sys.argv[2]); alt = len(sys.argv) > 3
        for m in range(3, H + 1):
            for n in range(3, H + 1):
                print(m, n, async_check(m, n, colour_at_move=alt), flush=True)
