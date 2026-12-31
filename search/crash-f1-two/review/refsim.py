"""Independent referee simulator (written from scratch from the text of [Ooshita2022Ring] §2,
Algorithm 2, and the crash model of [Ooshita2024Crash] §2.1).

Model: ring of n nodes, FSYNC, phi = 1, no chirality.  A robot on node i sees
  forward  view (c_r, M_{i-1}, M_i, M_{i+1})  and backward view (c_r, M_{i+1}, M_i, M_{i-1}),
M_j = multiset of colours on node j (own node includes the robot itself).  A rule
  guard (L, (X) S, R) :: newcol, move
matches a view iff c_r = X, M_i = S + {X}, and (M_{i-1}, M_{i+1}) = (L, R) [forward] or
(R, L) [backward].  move: 'stay', 'toL' (towards the node holding L), 'toR', 'either'.
If the matched view is symmetric (L == R), or move == 'either', the adversary chooses the
direction: we branch on both.  If a view matches two different rules we raise.

Crash model: at most one crash.  The adversary may crash a robot
  (a) before the Look of round t (the robot does nothing from round t on), or
  (b) between Compute and Move of round t: the robot adopts the new colour but does not move.
(A crash between Look and Compute equals (a); a crash after Move equals (a) at round t+1.)

Search: depth-first over all adversary choices (crash robot / time / phase, every direction
choice for symmetric moves), with the visited set in the state.  An execution is good iff
it reaches a configuration where no correct robot is enabled (`weak' termination) or no robot
at all is enabled (`strict'), and every node is visited by then.  A cycle of states (with the
same visited set) through which some correct robot is enabled is a non-terminating execution.
Because the state includes `crash used', a crash can still happen at any later time.
"""
import sys
from collections import Counter

def ms(*cols):
    return tuple(sorted(cols))

E = ()

def make_rules(names):
    allr = {
        # Algorithm 2 of [Ooshita2022Ring]
        '0GW': ((E, 'G', E, ms('W')), ('G', 'toL')),
        '0WG': ((E, 'W', E, ms('G')), ('W', 'toR')),
        '0WW': ((E, 'W', E, ms('W')), ('G', 'stay')),
        'GWW': ((ms('G'), 'W', E, ms('W')), ('W', 'toL')),
        'GWG': ((ms('G'), 'W', E, ms('G')), ('W', 'either')),
        # extra rule R4 of the report: (W, (G), {G,W}) :: G, <-
        'R4':  ((ms('W'), 'G', E, ms('G', 'W')), ('G', 'toL')),
    }
    return [(nm,) + allr[nm] for nm in names]

def options(rules, n, pos, col, j, occ):
    """List of (rule-name, newcol, step) options for robot j, or [] if not enabled."""
    p = pos[j]
    L = occ.get((p - 1) % n, E); M = occ.get(p, E); R = occ.get((p + 1) % n, E)
    if n == 2:
        pass
    out = []
    hits = []
    for nm, (gL, gX, gS, gR), (nc, mv) in rules:
        if col[j] != gX or M != tuple(sorted(gS + (gX,))):
            continue
        for (vl, vr, sgn) in ((L, R, +1), (R, L, -1)):
            # forward frame: left neighbour is p-1 (sgn=+1); backward: left is p+1 (sgn=-1)
            if vl == gL and vr == gR:
                hits.append(nm)
                if mv == 'stay':
                    out.append((nm, nc, 0))
                elif mv == 'either' or L == R:
                    out.append((nm, nc, -1)); out.append((nm, nc, +1))
                elif mv == 'toL':
                    out.append((nm, nc, -sgn))
                else:
                    out.append((nm, nc, +sgn))
    if len(set(hits)) > 1:
        raise RuntimeError('view matches two rules %r' % hits)
    return sorted(set(out))

def occupancy(n, pos, col):
    d = {}
    for p, c in zip(pos, col):
        d.setdefault(p, []).append(c)
    return {k: tuple(sorted(v)) for k, v in d.items()}

def explore(n, rules, start, max_crash=1, record=None):
    """Return dict of failure lists and stats."""
    k = len(start[0])
    pos0 = tuple(p % n for p in start[0]); col0 = tuple(start[1])
    init = (pos0, col0, (), frozenset(pos0))   # crashed tuple sorted
    fails = []; weak_only = []; fired = Counter(); maxT = 0
    # iterative DFS with colours for cycle detection; depth = time
    WHITE, GREY, BLACK = 0, 1, 2
    colour = {}
    stack = [(init, 0, None)]
    # successor generation
    def succs(st):
        pos, col, crashed, vis = st
        occ = occupancy(n, pos, col)
        opts = [options(rules, n, pos, col, j, occ) for j in range(k)]
        res = []
        crash_choices = [((), None)]
        if len(crashed) < max_crash:
            for r in range(k):
                if r not in crashed:
                    crash_choices.append(((r,), 'pre'))
                    crash_choices.append(((r,), 'mid'))
        for newc, phase in crash_choices:
            cr = tuple(sorted(crashed + newc))
            act = [j for j in range(k) if j not in cr]
            enabled_correct = [j for j in act if opts[j]]
            if phase == 'mid':
                r = newc[0]
                if not opts[r]:
                    continue  # same as 'pre'
            if not enabled_correct and phase != 'mid':
                res.append(('TERM', cr))
                continue
            # product of choices
            choice_lists = []
            for j in range(k):
                if j in act and opts[j]:
                    choice_lists.append(opts[j])
                elif phase == 'mid' and j == newc[0]:
                    choice_lists.append([(nm, nc, 0) for (nm, nc, s) in opts[j]])
                else:
                    choice_lists.append([(None, col[j], 0)])
            combos = [[]]
            for cl in choice_lists:
                combos = [c + [x] for c in combos for x in cl]
            for cb in combos:
                for j in range(k):
                    if cb[j][0] and (j in act):
                        fired[cb[j][0]] += 1
                npos = tuple((pos[j] + cb[j][2]) % n for j in range(k))
                ncol = tuple(cb[j][1] for j in range(k))
                res.append(((npos, ncol, cr, vis | frozenset(npos)), None))
        return res
    # DFS
    path_states = []
    it_stack = [(init, iter(succs(init)))]
    colour[init] = GREY
    while it_stack:
        st, it = it_stack[-1]
        nxt = next(it, None)
        if nxt is None:
            colour[st] = BLACK; it_stack.pop(); continue
        s2, info = nxt
        if s2 == 'TERM':
            pos, col, crashed, vis = st
            cr = info
            ok = len(vis) == n
            occ = occupancy(n, pos, col)
            strict = all(not options(rules, n, pos, col, j, occ) for j in range(len(pos)))
            maxT = max(maxT, len(it_stack) - 1)
            if not ok:
                fails.append(('unvisited', n - len(vis), st, cr))
            elif not strict:
                weak_only.append((st, cr))
            continue
        c = colour.get(s2, WHITE)
        if c == GREY:
            fails.append(('cycle', s2)); continue
        if c == BLACK:
            continue
        colour[s2] = GREY
        it_stack.append((s2, iter(succs(s2))))
    return dict(fails=fails, weak_only=weak_only, fired=fired, states=len(colour), maxT=maxT)

if __name__ == '__main__':
    which = sys.argv[1]
    lo, hi = int(sys.argv[2]), int(sys.argv[3])
    sets = {'pairs': ['0GW', '0WG', 'GWW'], 'pairs4': ['0GW', '0WG', 'GWW', 'R4'],
            'alg2': ['0GW', '0WG', '0WW', 'GWW', 'GWG'], 'alg2r4': ['0GW', '0WG', '0WW', 'GWW', 'GWG', 'R4']}
    rules = make_rules(sets[which])
    start = ((0, 1, 2, 3), ('G', 'W', 'W', 'G'))
    tot = Counter()
    for n in range(lo, hi + 1):
        r = explore(n, rules, start)
        tot.update(r['fired'])
        wk = len(r['weak_only'])
        if r['fails'] or n <= 8 or n % 10 == 0:
            print(n, 'states', r['states'], 'fails', len(r['fails']), 'weak-only terminal states', wk,
                  'max depth to termination', r['maxT'], 'bound n+1 ok' if r['maxT'] <= n + 1 else 'BOUND n+1 VIOLATED')
        if r['fails']:
            print('  e.g.', r['fails'][:2])
        if wk and n <= 12:
            print('  weak-only e.g.', r['weak_only'][:2])
    print('rules fired by correct robots (total):', dict(tot))
