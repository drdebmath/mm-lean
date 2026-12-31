"""Exact checker for V^one_33 [Rauch, Bramas, Devismes, Lafourcade, Lamani, NETYS 2021, Section 4]
in the model of `Assemble/GridEgo.lean` / `model_grid_fsync_perpetual`:

* grid of a rows x b columns, node (x, y), 0 <= x < a, 0 <= y < b; FSYNC;
* visibility 1: own node + 4 neighbours, walls visible as missing nodes, strong multiplicity
  (a cell shows the multiset of colours on it);
* no chirality, self-inconsistent: in every round every robot gets any of the 8 symmetries of
  the square, independently; the light is the only memory; towers are allowed by the model.

The rule set is the one of the authors' own animation (Zenodo 10.5281/zenodo.4640462,
`range-1_3-robots_3-colors.html`, `var algorithm`), 28 rules, which agrees with the paper's
figures (see VONE33.md for the figure-by-figure correspondence and the three places where the
printed figures are incomplete).

Rule views are written as in the animation: (centre, up, left, down, right), with
'W' = wall (missing node), '.' = empty node, 'L'/'F'/'X' = one robot of that colour.
Global directions: up = (-1, 0), left = (0, -1), down = (1, 0), right = (0, 1)
(x = row index grows downwards, y = column index grows rightwards).

Semantics of a rule under the adversary's frames: a robot whose global view V equals g(R)
for a symmetry g of the square and a rule R = (view, dirs, colour) may move to g(d) for d in
dirs and takes colour `colour`.  The set of outcomes the adversary can produce for a robot is
{ g(d) : g in D4, g(R.view) = V, d in R.dirs }.  (A deterministic program T on local views
realises exactly this set when the frames range over all 8 symmetries: the outcome through
frame f is f^-1(T(f(V))), and the union over f is the orbit of one chosen image under the
stabiliser of V, which is the set above.  Rules listing two directions are the paper's
'ambiguous' rules; they are symmetric views, so the two directions are images of each other.)
A robot whose view matches no rule stays idle and keeps its colour.

Usage:
  python vone33.py check  A1 A2 B1 B2 [--start NAME] [--mutate K:SPEC] [--small]
  python vone33.py period A1 A2 B1 B2
"""
import sys, itertools, collections

UP, LEFT, DOWN, RIGHT = (-1, 0), (0, -1), (1, 0), (0, 1)
DIRS = [UP, LEFT, DOWN, RIGHT]            # order of the animation's view vector
IDLE = (0, 0)
CODE = {0: IDLE, 1: UP, 2: LEFT, 3: DOWN, 4: RIGHT}

# --- the 28 rules of the animation, with the figure each comes from ----------------------
# (name, figure, (centre, up, left, down, right), [direction codes], new colour)
RULES_RAW = [
    ('M1w', 'Fig.4 a (N hatched = wall)', ('L', 'W', '.', '.', 'F'), [2], 'L'),
    ('M1',  'Fig.4 a (N hatched = empty)', ('L', '.', '.', '.', 'F'), [2], 'L'),
    ('M2w', 'Fig.4 b (E hatched = wall)', ('F', '.', 'L', '.', 'W'), [2], 'F'),
    ('M2',  'Fig.4 b (E hatched = empty)', ('F', '.', 'L', '.', '.'), [2], 'F'),
    ('U5',  'Fig.8 row2 #1', ('L', '.', 'W', 'L', 'F'), [1], 'F'),
    ('U6',  'Fig.8 row2 #2', ('L', 'L', 'W', '.', '.'), [0], 'X'),
    ('U7',  'Fig.8 row2 #3', ('F', '.', 'W', 'F', '.'), [4], 'L'),
    ('U8',  'Fig.8 row2 #4', ('F', 'F', 'W', 'X', '.'), [1], 'X'),
    ('U1w', 'Fig.8 row1 #1 (S hatched = wall)', ('X', 'F', 'W', 'W', '.'), [1], 'X'),
    ('U1',  'Fig.8 row1 #1 (S hatched = empty)', ('X', 'F', 'W', '.', '.'), [1], 'X'),
    ('U2',  'Fig.8 row1 #2', ('X', '.', 'W', 'X', 'L'), [4], 'F'),
    ('U3',  'Fig.8 row1 #3', ('X', 'X', 'W', '.', '.'), [0], 'L'),
    ('U4',  'Fig.8 row1 #4', ('L', '.', 'X', '.', '.'), [4], 'L'),
    ('T1',  'Fig.7 row1 #1 (ambiguous)', ('L', '.', 'F', '.', 'W'), [1, 3], 'X'),
    ('T2w', 'Fig.7 row1 #2 (N hatched = wall)', ('F', 'W', '.', 'X', 'W'), [2], 'F'),
    ('T2',  'Fig.7 row1 #2 (N hatched = empty)', ('F', '.', '.', 'X', 'W'), [2], 'F'),
    ('T3',  'Fig.7 row2 #1', ('X', '.', 'F', '.', 'W'), [2], 'F'),
    ('T4',  'Fig.7 row2 #2', ('F', '.', '.', '.', 'X'), [2], 'L'),
    ('C1',  'Fig.10 #1', ('F', 'W', 'W', 'F', '.'), [4], 'F'),
    ('C2',  'Fig.10 #2 (colour L: Fig.11 round 3, not printed in Fig.10)', ('X', 'W', 'W', 'X', 'F'), [0], 'L'),
    ('C3',  'Fig.10 #3', ('F', 'L', 'W', 'F', '.'), [4], 'F'),
    ('C4',  'Fig.10 #4 (colour X: Fig.11 round 5, not printed in Fig.10)', ('L', 'W', 'W', 'F', '.'), [0], 'X'),
    ('U9',  'not printed as a rule; used in Fig.12 round 1', ('L', 'X', 'W', '.', 'F'), [3], 'F'),
    ('I1',  'Fig.13 #1', ('L', '.', 'L', '.', '.'), [4], 'L'),
    ('I2',  'Fig.13 #2', ('L', '.', 'F', '.', 'L'), [4], 'L'),
    ('I3',  'Fig.13 #3 (ambiguous)', ('L', '.', 'L', '.', 'W'), [1, 3], 'L'),
    ('I4',  'Fig.13 #4', ('L', 'W', 'F', '.', 'L'), [0], 'F'),
    ('G1',  'Fig.14', ('F', '.', '.', '.', 'F'), [0], 'L'),
]


def sym_maps():
    """the 8 symmetries of the square as linear maps on Z^2 (x = row, y = column)"""
    rots = [lambda v: v, lambda v: (-v[1], v[0]), lambda v: (-v[0], -v[1]), lambda v: (v[1], -v[0])]
    out = []
    for m in (False, True):
        for r in rots:
            out.append((lambda r, m: (lambda v: r((v[0], -v[1]) if m else v)))(r, m))
    return out


SYMS = sym_maps()


class Rule:
    def __init__(self, name, fig, view, codes, colour):
        self.name, self.fig, self.colour = name, fig, colour
        self.centre = view[0]
        self.cells = dict(zip(DIRS, view[1:]))
        self.moves = [CODE[c] for c in codes]

    def images(self):
        """all (global view dict, centre, moves) images g(R), deduplicated"""
        seen = set()
        for g in SYMS:
            cells = {g(d): c for d, c in self.cells.items()}
            key = tuple(cells[d] for d in DIRS)
            mv = frozenset(g(m) for m in self.moves)
            if (key, mv) in seen:
                continue
            seen.add((key, mv))
            yield key, mv


def build_table(rules):
    """map (centre colour, (up, left, down, right) in global orientation) -> (moves, colour, names)"""
    table = {}
    conflicts = []
    for r in rules:
        for key, mv in r.images():
            k = (r.centre, key)
            if k in table:
                old = table[k]
                if old[2] != r.name or old[1] != r.colour:
                    conflicts.append((k, old[2], r.name))
                table[k] = (old[0] | mv, old[1], old[2])
            else:
                table[k] = (frozenset(mv), r.colour, r.name)
    return table, conflicts


def rules_from_raw(raw):
    """a neighbour cell given as a string of several codes (e.g. 'W.') is a wildcard: the rule
    stands for every concrete rule obtained by choosing one code per such cell (the paper's
    hatched nodes).  A centre 'X|FX' means: own colour X, in a tower whose multiset is {F, X}."""
    out = []
    for (name, fig, view, codes, colour) in raw:
        alts = [list(cell) if len(cell) > 1 else [cell] for cell in view[1:]]
        for combo in itertools.product(*alts):
            out.append(Rule(name, fig, (view[0],) + tuple(combo), codes, colour))
    return out


# --- dynamics ------------------------------------------------------------------------------

def cell_code(a, b, occ, p):
    if not (0 <= p[0] < a and 0 <= p[1] < b):
        return 'W'
    cs = occ.get(p)
    if not cs:
        return '.'
    if len(cs) == 1:
        return cs[0]
    return 'T' + ''.join(sorted(cs))      # a tower: matches no rule cell


def successors(a, b, state, table, stats):
    """state: sorted tuple of (x, y, colour). Returns the set of successor states."""
    occ = collections.defaultdict(list)
    for (x, y, c) in state:
        occ[(x, y)].append(c)
    options = []
    for (x, y, c) in state:
        p = (x, y)
        centre = c
        if len(occ[p]) > 1:
            stats['tower_centre_views'] += 1
            centre = c + '|' + ''.join(sorted(occ[p]))   # own colour | multiset of the tower
        key = tuple(cell_code(a, b, occ, (x + d[0], y + d[1])) for d in DIRS)
        ent = table.get((centre, key))
        if ent is None:
            if any(k not in ('.', 'W') for k in key) or centre != c:
                stats['noRuleViews'][(centre, key)] += 1
            else:
                stats['isolated'] += 1
            options.append([(x, y, c, IDLE)])
            continue
        moves, nc, name = ent
        stats['used'][name] += 1
        opts = []
        for m in moves:
            q = (x + m[0], y + m[1])
            if not (0 <= q[0] < a and 0 <= q[1] < b):
                stats['wallMoves'].append((state, (x, y, c), name))
                q = (x, y)                 # the model: a name that is no neighbour = stay
            opts.append((q[0], q[1], nc, m))
        options.append(opts)
    out = set()
    for combo in itertools.product(*options):
        # exclusivity diagnostics: swaps along an edge
        for i in range(len(combo)):
            for j in range(i + 1, len(combo)):
                pi, pj = state[i][:2], state[j][:2]
                qi, qj = combo[i][:2], combo[j][:2]
                if qi == pj and qj == pi and pi != pj:
                    stats['swaps'] += 1
        ns = tuple(sorted((x, y, c) for (x, y, c, _) in combo))
        out.add(ns)
        if len({(x, y) for (x, y, _) in ns}) < len(ns):
            stats['towers'] += 1
    return out


def new_stats():
    return {'tower_centre_views': 0, 'noRuleViews': collections.Counter(), 'isolated': 0,
            'used': collections.Counter(), 'wallMoves': [], 'swaps': 0, 'towers': 0}


def explore(a, b, starts, table, limit=2_000_000):
    stats = new_stats()
    graph = {}
    todo = list(starts)
    for s in starts:
        graph.setdefault(s, None)
    while todo:
        s = todo.pop()
        if graph.get(s) is not None:
            continue
        succ = successors(a, b, s, table, stats)
        graph[s] = succ
        for t in succ:
            if t not in graph:
                graph[t] = None
                todo.append(t)
        if len(graph) > limit:
            raise RuntimeError('state limit')
    return graph, stats


def tarjan_sccs(nodes, succ):
    """iterative Tarjan on the subgraph induced by `nodes` (a set)"""
    index, low, onstack, stack, sccs = {}, {}, set(), [], []
    counter = 0
    for root in nodes:
        if root in index:
            continue
        work = [(root, iter(succ[root]))]
        index[root] = low[root] = counter; counter += 1
        stack.append(root); onstack.add(root)
        while work:
            v, it = work[-1]
            advanced = False
            for w in it:
                if w not in nodes:
                    continue
                if w not in index:
                    index[w] = low[w] = counter; counter += 1
                    stack.append(w); onstack.add(w)
                    work.append((w, iter(succ[w])))
                    advanced = True
                    break
                elif w in onstack:
                    low[v] = min(low[v], index[w])
            if advanced:
                continue
            work.pop()
            if work:
                u = work[-1][0]
                low[u] = min(low[u], low[v])
            if low[v] == index[v]:
                comp = []
                while True:
                    w = stack.pop(); onstack.discard(w); comp.append(w)
                    if w == v:
                        break
                sccs.append(comp)
    return sccs


def cyclic_part(nodes, succ):
    """the states of `nodes` that lie on a cycle inside `nodes`"""
    res = set()
    for comp in tarjan_sccs(nodes, succ):
        if len(comp) > 1 or comp[0] in succ[comp[0]]:
            res.update(comp)
    return res


def perpetual_check(a, b, graph):
    """For every node v: no cycle among reachable states with no robot on v.
    Returns the list of nodes v that fail (a run can avoid v for ever) with a witness cycle state."""
    rec = cyclic_part(set(graph), graph)       # every cycle lies in here
    fails = []
    for x in range(a):
        for y in range(b):
            sub = {s for s in rec if all((p, q) != (x, y) for (p, q, _) in s)}
            cyc = cyclic_part(sub, graph)
            if cyc:
                fails.append(((x, y), next(iter(cyc))))
    return fails, rec


# --- starts --------------------------------------------------------------------------------

def paper_starts(a, b):
    """every placement of the paper's pattern: three aligned robots F, L, L with the two L adjacent
    (pattern 'LLF' / 'LLR' of the paper), in all 4 orientations and all translations."""
    out = []
    for (dx, dy) in DIRS:                 # direction from F to the L's
        for x in range(a):
            for y in range(b):
                ps = [(x + k * dx, y + k * dy) for k in range(3)]
                if all(0 <= p < a and 0 <= q < b for (p, q) in ps):
                    out.append(tuple(sorted([(ps[0][0], ps[0][1], 'F'), (ps[1][0], ps[1][1], 'L'),
                                             (ps[2][0], ps[2][1], 'L')])))
    return sorted(set(out))


def designated_start(a, b):
    """the designated start we propose for the Lean model on grids with a, b >= 3:
    F, L, L on row 1 (the second row), columns 0, 1, 2, i.e. pointing away from the left wall."""
    return tuple(sorted([(1, 0, 'F'), (1, 1, 'L'), (1, 2, 'L')]))


def corner_start(a, b):
    """a start ON the periodic journey (no transient): L(0,0), L(0,1), F(1,1) -- the configuration
    of Fig. 11 round 1 (corner turn), up to symmetry.  Reachable set from it = the recurrent SCC
    (checked on 3..16 x 3..16)."""
    return tuple(sorted([(0, 0, 'L'), (0, 1, 'L'), (1, 1, 'F')]))


def fmt_state(s):
    return ' '.join('%s@(%d,%d)' % (c, x, y) for (x, y, c) in s)


def run_check(a, b, starts, table, verbose=False):
    graph, stats = explore(a, b, starts, table)
    fails, rec = perpetual_check(a, b, graph)
    return graph, stats, fails, rec


def main():
    args = sys.argv[1:]
    mode = args[0]
    A1, A2, B1, B2 = map(int, args[1:5])
    opts = args[5:]
    raw = list(RULES_RAW)
    startmode = 'all'
    for o in opts:
        if o.startswith('--start='):
            startmode = o.split('=', 1)[1]
        if o.startswith('--mutate='):
            # --mutate=NAME:DIRCODE[:COLOUR]
            spec = o.split('=', 1)[1].split(':')
            raw = [(n, f, v, [int(spec[1])] if n == spec[0] else d,
                    (spec[2] if len(spec) > 2 and n == spec[0] else c)) for (n, f, v, d, c) in raw]
        if o.startswith('--drop='):
            nm = o.split('=', 1)[1]
            raw = [r for r in raw if r[0] != nm]
    table, conflicts = build_table(rules_from_raw(raw))
    if conflicts:
        print('RULE CONFLICTS (two rules match one view):', conflicts)
    total_bad = 0
    for a in range(A1, A2 + 1):
        for b in range(B1, B2 + 1):
            if startmode == 'all':
                starts = paper_starts(a, b)
            elif startmode == 'corner':
                starts = [corner_start(a, b)]
            else:
                starts = [designated_start(a, b)]
            if not starts:
                print('%2dx%-2d no start fits' % (a, b)); continue
            graph, stats, fails, rec = run_check(a, b, starts, table)
            ok = not fails and not stats['wallMoves']
            total_bad += (not ok)
            print('%2dx%-2d starts=%d states=%d recurrent=%d towers=%d swaps=%d wallMoves=%d '
                  'noRuleViews=%d %s' % (a, b, len(starts), len(graph), len(rec), stats['towers'],
                                         stats['swaps'], len(stats['wallMoves']),
                                         len(stats['noRuleViews']),
                                         'OK' if ok else 'FAIL avoided=%s' % [f[0] for f in fails][:6]))
            if fails and '--verbose' in opts:
                print('   witness state on a cycle avoiding %s: %s' % (fails[0][0], fmt_state(fails[0][1])))
            if '--views' in opts:
                for k, n in stats['noRuleViews'].most_common():
                    print('    no rule:', k, n)
                print('    rules used:', dict(stats['used']))
    print('grids failing:', total_bad)


if __name__ == '__main__':
    main()
