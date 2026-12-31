"""Qualitative (probability-1) checker for exclusive perpetual exploration of an
n-node anonymous unoriented ring by k oblivious robots with coin flips.

Model (Devismes-Petit-Tixeuil convention, called M2 in the report):
 * A robot's view is the unordered pair of its two occupancy readings.
 * The algorithm maps a view to a SUPPORT: a nonempty set of local actions.
   Asymmetric view: actions 'S' (stay), '+' (move toward the first node of the
   lexicographically smaller reading), '-' (the other way).
   Symmetric view: actions 'S', 'M' (move; the scheduler picks the edge AFTER
   the coin has been tossed).
 * Only supports matter for probability-1 questions in a finite system.
 * Scheduler: SSYNC (any nonempty subset of robots per round), SEQ (one robot),
   or FSYNC (all robots).  Fair = every robot activated infinitely often.
Correctness (probability 1 under every fair scheduler, from every tower-free
start) <=> (a) no reachable collision/swap and (b) no fair end component in the
sub-MDP of configurations where robot 0 is not on node 0 (by symmetry it
suffices to look at robot 0 and node 0).
"""
import itertools, sys
from functools import lru_cache

def readings(cfg, i, n):
    occ = [0]*n
    for p in cfg: occ[p] = 1
    p = cfg[i]
    cw = tuple(occ[(p+j) % n] for j in range(1, n))
    ccw = tuple(occ[(p-j) % n] for j in range(1, n))
    return cw, ccw

def view(cfg, i, n):
    """returns (key, sym, sign): key canonical view; sign = global direction of '+'."""
    cw, ccw = readings(cfg, i, n)
    if cw == ccw: return (cw, True, 0)
    if cw < ccw: return (cw, False, +1)
    return (ccw, False, -1)

def build(n, k, rule, sched='ssync'):
    """rule(key, sym) -> iterable of actions.  Returns (configs, actions, ok)
    actions[c] = list of (activated frozenset, list_of_outcome_succsets) where each
    outcome is a list of alternative successor configs (scheduler choice)."""
    configs = [c for c in itertools.permutations(range(n), k) if c[0] == 0 or True]
    configs = list(itertools.permutations(range(n), k))
    idx = {c: j for j, c in enumerate(configs)}
    acts = []
    robots = range(k)
    if sched == 'ssync':
        subsets = [s for r in range(1, k+1) for s in itertools.combinations(robots, r)]
    elif sched == 'seq':
        subsets = [(i,) for i in robots]
    else:
        subsets = [tuple(robots)]
    for c in configs:
        vs = [view(c, i, n) for i in robots]
        sup = [tuple(rule(v[0], v[1])) for v in vs]
        alist = []
        for A in subsets:
            outs = []
            # per robot: list of chance alternatives; each alternative = tuple of scheduler-choice displacements
            chance = []
            for i in A:
                alt = []
                for a in sup[i]:
                    if a == 'S': alt.append((0,))
                    elif a == 'M': alt.append((+1, -1))          # M2: scheduler picks edge after the coin
                    elif a == 'R': alt += [(+1,), (-1,)]          # M1: robot's coin picks the edge
                    elif a == '+': alt.append((vs[i][2],))
                    elif a == '-': alt.append((-vs[i][2],))
                    else: raise ValueError(a)
                chance.append(alt)
            for opts in itertools.product(*chance):
                alts = []
                for disp in itertools.product(*opts):
                    new = list(c)
                    for i, d in zip(A, disp): new[i] = (c[i] + d) % n
                    if len(set(new)) < k: return None
                    # swaps
                    for (i, d), (j, e) in itertools.combinations(list(zip(A, disp)), 2):
                        if d and e and new[i] == c[j] and new[j] == c[i]: return None
                    alts.append(idx[tuple(new)])
                outs.append(alts)
            alist.append((frozenset(A), outs))
        acts.append(alist)
    return configs, acts

def fair_ec_exists(configs, acts, k, bad):
    """bad[c]=True: states to avoid.  MEC decomposition on a game where after the
    chance outcome the scheduler picks an alternative.  We encode the scheduler's
    post-coin choice by intermediate nodes."""
    # Build explicit MDP: nodes 0..N-1 configs, then intermediate nodes.
    N = len(configs)
    nodes_actions = {}   # node -> list of (label, succ_list)
    inter = []
    for c in range(N):
        if bad[c]: continue
        al = []
        for A, outs in acts[c]:
            succ = []
            for alts in outs:
                if len(alts) == 1:
                    succ.append(alts[0])
                else:
                    nid = N + len(inter); inter.append(alts); succ.append(nid)
            al.append((A, succ))
        nodes_actions[c] = al
    for j, alts in enumerate(inter):
        nodes_actions[N + j] = [(frozenset(), [a]) for a in alts]
    # restrict: remove successors that are bad
    def ok_succ(s):
        return s in nodes_actions
    alive = {u: [(A, s) for (A, s) in al] for u, al in nodes_actions.items()}
    changed = True
    while changed:
        changed = False
        # drop actions leading outside alive set
        for u in list(alive):
            new = [(A, s) for (A, s) in alive[u] if all(x in alive for x in s)]
            if len(new) != len(alive[u]): alive[u] = new; changed = True
        for u in list(alive):
            if not alive[u]: del alive[u]; changed = True
        if changed: continue
        # SCC split
        comp = scc({u: set(x for (A, s) in al for x in s) for u, al in alive.items()})
        for u in list(alive):
            new = [(A, s) for (A, s) in alive[u] if all(comp[x] == comp[u] for x in s)]
            if len(new) != len(alive[u]): alive[u] = new; changed = True
        for u in list(alive):
            if not alive[u]: del alive[u]; changed = True
    if not alive: return None
    comp = scc({u: set(x for (A, s) in al for x in s) for u, al in alive.items()})
    groups = {}
    for u in alive: groups.setdefault(comp[u], []).append(u)
    for g, us in groups.items():
        act = set()
        for u in us:
            for A, s in alive[u]: act |= A
        if len(act) == k:
            return [u for u in us if u < N]
    return None

def scc(g):
    index = {}; low = {}; st = []; on = set(); comp = {}; cnt = [0]; cc = [0]
    sys.setrecursionlimit(100000)
    for root in g:
        if root in index: continue
        stack = [(root, iter(g[root]))]
        index[root] = low[root] = cnt[0]; cnt[0] += 1; st.append(root); on.add(root)
        while stack:
            v, it = stack[-1]
            adv = False
            for w in it:
                if w not in g: continue
                if w not in index:
                    index[w] = low[w] = cnt[0]; cnt[0] += 1; st.append(w); on.add(w)
                    stack.append((w, iter(g[w]))); adv = True; break
                elif w in on:
                    low[v] = min(low[v], index[w])
            if adv: continue
            stack.pop()
            if stack: low[stack[-1][0]] = min(low[stack[-1][0]], low[v])
            if low[v] == index[v]:
                while True:
                    w = st.pop(); on.discard(w); comp[w] = cc[0]
                    if w == v: break
                cc[0] += 1
    return comp

def check(n, k, rule, sched='ssync'):
    r = build(n, k, rule, sched)
    if r is None: return 'unsafe', None
    configs, acts = r
    bad = [c[0] == 0 for c in configs]
    ec = fair_ec_exists(configs, acts, k, bad)
    if ec is None: return 'ok', None
    return 'fail', [configs[u] for u in ec]
