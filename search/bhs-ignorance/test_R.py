"""Ignorance-R on every 2-connected graph of the networkx atlas with 3..NMAX nodes:
every home base, every black hole, random port labels, several schedulers and team sizes.
usage: python test_R.py NMAX RUNS_PER_CASE [SEED]"""
import sys, random, time
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from engine import Graph, Run, R, check_R, execute, sched_random, sched_lazy, sched_priority

NMAX = int(sys.argv[1]); RUNS = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
rng = random.Random(seed)
t0 = time.process_time()
stats = {}
fails = 0
for g in graph_atlas_g():
    n = g.number_of_nodes()
    if n < 3 or n > NMAX or not nx.is_biconnected(g):
        continue
    edges = list(g.edges())
    Dl = max(dict(g.degree()).values())
    st = stats.setdefault(n, dict(graphs=0, runs=0, maxratio=0.0, maxmoves=0, maxdead=0))
    st['graphs'] += 1
    for h in range(n):
        for b in range(n):
            if b == h:
                continue
            for r in range(RUNS):
                G = Graph(n, edges, rng)
                k = [Dl + 1, G.deg[b] + 1, Dl + 4][r % 3]
                run = Run(G, h, b, k, R(n))
                sc = [sched_random(rng), sched_lazy(rng), sched_priority(rng, k), sched_lazy(rng, 0.0)][r % 4]
                execute(run, sc)
                bad = check_R(run)
                st['runs'] += 1
                st['maxratio'] = max(st['maxratio'], run.moves / (n * n))
                st['maxmoves'] = max(st['maxmoves'], run.moves)
                st['maxdead'] = max(st['maxdead'], len(run.dead_ports))
                if bad:
                    fails += 1
                    if fails <= 5:
                        print('FAIL', n, edges, 'h', h, 'b', b, 'k', k, bad, G.nbr)
for n in sorted(stats):
    print(n, stats[n])
print('failures', fails, 'cpu', round(time.process_time() - t0, 1), 's')
