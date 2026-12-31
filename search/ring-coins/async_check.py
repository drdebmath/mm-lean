"""ASYNC (CORDA, instantaneous moves) qualitative check of Coin-Min.
State = (positions, pending) with pending[i] in {0 (no pending move), +1, -1, 2 (move, edge
chosen by the scheduler when the move happens)}.  Actions: Look_i (robot i idle: takes a
snapshot, tosses its coin; outcome stay -> idle, otherwise pending) and Move_i (pending move
executed).  Fair = every robot Looks infinitely often."""
import itertools, sys, time
from mdp import view, scc
from coinmin import make_rule

def run(n, coin=True):
    k = 3
    rule = make_rule(n, coin)
    configs = list(itertools.permutations(range(n), k))
    states = [(c, p) for c in configs for p in itertools.product((0, 1, -1, 2), repeat=k)]
    # restrict pending values to those producible (any; unreachable states are harmless for
    # safety? no: we must only consider reachable states).  Compute reachable from idle states.
    def look(c, i):
        key, sym, sign = view(c, i, n)
        outs = []
        for a in rule(key, sym):
            if a == 'S': outs.append(0)
            elif a == 'M': outs.append(2)
            elif a == '+': outs.append(sign)
            elif a == '-': outs.append(-sign)
        return outs
    succ = {}
    start = [(c, (0, 0, 0)) for c in configs]
    seen = set(start); stack = list(start)
    while stack:
        s = stack.pop(); c, p = s
        acts = []
        for i in range(k):
            if p[i] == 0:
                res = []
                for o in look(c, i):
                    q = list(p); q[i] = o; res.append([(c, tuple(q))])
                acts.append((i, res))
            else:
                dirs = (1, -1) if p[i] == 2 else (p[i],)
                alts = []
                for d in dirs:
                    nc = list(c); nc[i] = (c[i] + d) % n
                    if nc[i] in c: return 'COLLISION', s
                    q = list(p); q[i] = 0; alts.append((tuple(nc), tuple(q)))
                acts.append((None, [alts]))
        succ[s] = acts
        for _, res in acts:
            for alts in res:
                for t in alts:
                    if t not in seen: seen.add(t); stack.append(t)
    # fair end component avoiding robot 0 on node 0
    nodes = {}; inter = []
    for s, acts in succ.items():
        if s[0][0] == 0: continue
        al = []
        for lab, res in acts:
            sl = []
            for alts in res:
                if len(alts) == 1: sl.append(alts[0])
                else:
                    nid = ('I', len(inter)); inter.append(alts); sl.append(nid)
            al.append((frozenset([lab]) if lab is not None else frozenset(), sl))
        nodes[s] = al
    for j, alts in enumerate(inter): nodes[('I', j)] = [(frozenset(), [a]) for a in alts]
    alive = dict(nodes)
    changed = True
    while changed:
        changed = False
        for u in list(alive):
            new = [(A, sl) for A, sl in alive[u] if all(x in alive for x in sl)]
            if len(new) != len(alive[u]): alive[u] = new; changed = True
            if not new: del alive[u]; changed = True
        if changed: continue
        comp = scc({u: set(x for _, sl in al for x in sl) for u, al in alive.items()})
        for u in list(alive):
            new = [(A, sl) for A, sl in alive[u] if all(comp[x] == comp[u] for x in sl)]
            if len(new) != len(alive[u]): alive[u] = new; changed = True
            if not new: del alive[u]; changed = True
    comp = scc({u: set(x for _, sl in al for x in sl) for u, al in alive.items()})
    groups = {}
    for u in alive: groups.setdefault(comp[u], []).append(u)
    for g, us in groups.items():
        lab = set()
        for u in us:
            for A, _ in alive[u]: lab |= A
        if len(lab) == k: return 'FAIL', us[:3]
    return 'ok (%d reachable states)' % len(succ), None

if __name__ == '__main__':
    for n in map(int, sys.argv[1:]):
        t = time.time()
        print(n, run(n), run(n, coin=False)[0], '%.1fs' % (time.time() - t), flush=True)
