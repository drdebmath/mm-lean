"""Defects of the printed Algorithm 1 (class `Printed` of engine.py).

D1  the completion rule (ca(u) <- 0) breaks  cn + #searching + 2 #registering = sum of ca,
    and a searching agent then tours the tree for ever (no request anywhere);
D2  an agent stops (ce = n - 1) while a dangerous port leads to a safe node;
U   Theorem U: a run on the wheel W and its replay on W02 (deliveries into the hub delayed)
    have the same whiteboards and states when the first agent stops.
usage: python defects.py [SEED]"""
import sys, random, copy
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from engine import (Graph, Run, Printed, execute, sched_adversary, sched_lazy, DANG)

seed = int(sys.argv[1]) if len(sys.argv) > 1 else 3
rng = random.Random(seed)
graphs = [(g.number_of_nodes(), list(g.edges())) for g in graph_atlas_g()
          if 3 <= g.number_of_nodes() <= 6 and nx.is_biconnected(g)]


def first(kind, clear, tries_per_case=30, extra=0):
    """Smallest (n, then number of edges) instance on which a random lazy schedule shows the defect."""
    for (n, edges) in sorted(graphs, key=lambda t: (t[0], len(t[1]))):
        for h in range(n):
            for b in range(n):
                if b == h:
                    continue
                for _ in range(tries_per_case):
                    G = Graph(n, edges, rng)
                    k = max(G.deg) + 1 + extra
                    run = Run(G, h, b, k, Printed(n, clear=clear))
                    found = {}

                    def hook(run, i, what):
                        a = run.ag[i]
                        if kind == 'D1':
                            bal = Printed.balance(run)
                            if bal and bal[0] + bal[1] + 2 * bal[2] != bal[3] and 'broken' not in found:
                                found['broken'] = bal
                            if a.s['mode'] == 'S' and a.s.get('fruitless', 0) > 4 * n and bal[3] == 0:
                                found['stranded'] = (a.id, a.s['fruitless'], bal)
                                return True
                        if kind == 'D2' and a.status == 'done':
                            wrong = [(x, p) for x in range(n) if run.board[x] is not None
                                     for p in range(G.deg[x])
                                     if run.board[x]['port'][p] == DANG and G.nbr[x][p] != b]
                            if wrong:
                                found['wrong'] = wrong
                            return True
                        return False

                    execute(run, sched_adversary(rng, 0.0 if kind == 'D1' else 0.01,
                                            ('OUT',) if kind == 'D1' else ('OUT', 'BACK', 'BACKNEW')), 20000, hook)
                    if (kind == 'D1' and 'stranded' in found) or (kind == 'D2' and 'wrong' in found):
                        return n, edges, h, b, k, G.nbr, found
    return None


r = first('D1', True, 6)
print('D1 (printed rule), team = max degree + 1:', r)
r = first('D2', False, 6)
print('D2 (request retained), team = max degree + 1:', r)

# ---- Theorem U on the wheel
rim = [(0, 1), (1, 2), (2, 3), (3, 0)]
portsW = [[1, 3, 4], [4, 0, 2], [1, 3, 4], [4, 2, 0], [0, 1, 2, 3]]
portsW02 = [[1, 3, 2], [4, 0, 2], [1, 3, 0], [4, 2, 0], [1, 3]]
W = Graph(5, [], ports=portsW)
W02 = Graph(5, [], ports=portsW02)
shown = 0
for trial in range(2000):
    run = Run(W, 0, 4, 5, Printed(5, clear=False, home_requests=2))
    trace = []
    sr = sched_lazy(rng, 0.3)

    def sched(run_, en):
        i = sr(run_, en)
        trace.append(i)
        return i
    execute(run, sched, 20000, lambda r_, i, what: r_.ag[i].status == 'done')
    z = [a for a in run.ag if a.status == 'done']
    if not z:
        continue
    # the stopped agent declares the dangerous ports; is the port 2 of node 0 or 2 among them?
    dang = [(x, p) for x in range(5) if run.board[x] is not None for p in range(W.deg[x])
            if run.board[x]['port'][p] == DANG]
    if not ((0, 2) in dang and (2, 2) in dang):
        continue
    rep = Run(W02, 0, 4, 5, Printed(5, clear=False, home_requests=2))
    for i in trace:
        a = rep.ag[i]
        if a.status == 'transit' and W.nbr[a.pos][a.port] == 4:
            continue                      # this delivery killed the agent in W: delayed in W02
        kind = rep.step(i)
        if kind == 'arrive':
            Printed.after_arrival(rep, a)
    same = (repr(rep.board) == repr(run.board)
            and all(x.s == y.s and x.pos == y.pos for x, y in zip(run.ag, rep.ag)))
    st = [(x.status, y.status) for x, y in zip(run.ag, rep.ag)]
    print('U: stop in W with dangerous ports', dang, '| same boards, states, positions in W02:', same,
          '| statuses (W, W02):', st)
    shown += 1
    if shown == 1:
        break
if not shown:
    print('U: no run with both ports dangerous found')
