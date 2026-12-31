"""Shortest traces (over 400 adversarial schedules) of the defects D1 and D2 of the printed
Algorithm 1 on the diamond: nodes 0..3, links 01 02 03 12 23, home 0, black hole 1, four agents.
usage: python trace.py"""
import random
from engine import Graph, Run, Printed, execute, sched_adversary, DANG

edges = [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)]
ports = [[2, 1, 3], [0, 2], [3, 1, 0], [0, 2]]      # ports[x][p] = neighbour of x behind port p
n, h, b, k = 4, 0, 1, 4


def one(kind, seed):
    rng = random.Random(seed)
    G = Graph(n, edges, ports=ports)
    run = Run(G, h, b, k, Printed(n, clear=(kind == 'D1')))
    log, res = [], {}
    prev = {}

    def hook(run, i, what):
        a = run.ag[i]
        hb = run.board[h]
        ca = [B['ca'] if B else '-' for B in run.board]
        line = (f"a{i} {what:6s} node {a.pos} mode {a.s['mode']:7s} "
                f"{'transit p' + str(a.port) if a.status == 'transit' else a.status:10s} "
                f"cn={hb['cn']} ce={hb['ce']} ca={ca}")
        if prev.get(i) != line:
            log.append(line)
        prev[i] = line
        if kind == 'D1':
            bal = Printed.balance(run)
            if a.s['mode'] == 'S' and a.s.get('fruitless', 0) > 4 * n and bal[3] == 0:
                res['ok'] = True
                return True
        else:
            if a.status == 'done':
                res['ok'] = [(x, p) for x in range(n) if run.board[x] is not None
                             for p in range(G.deg[x])
                             if run.board[x]['port'][p] == DANG and G.nbr[x][p] != b]
                return True
        return False

    execute(run, sched_adversary(rng, 0.0 if kind == 'D1' else 0.01,
                                 ('OUT',) if kind == 'D1' else ('OUT', 'BACK', 'BACKNEW')), 5000, hook)
    return (log, res.get('ok')) if res.get('ok') else None


for kind in ('D1', 'D2'):
    best = None
    for seed in range(400):
        r = one(kind, seed)
        if r and (best is None or len(r[0]) < len(best[0])):
            best = r
    print(f"==== {kind}: {len(best[0])} lines; result {best[1]}")
    cut = best[0] if kind == 'D2' else best[0][:-4 * n + 2]
    print("\n".join(cut))
    if kind == 'D1':
        print("... (the searching agent goes round the tree for ever: no node has ca > 0)")
