"""Simulation of [Dessmark2006Deterministic] Rendezvous-in-Trees (Theorem 2.2) in the semantics
of the generated model `model_labelled_trees`: two agents with distinct positive labels on a
port-labelled tree, the adversary's start nodes, port numbering and start delay; synchronous
rounds; a meeting is two agents on one node in one round (a dormant agent counts); time counted
from the start of the later agent.  Algorithm: DFS from the start (basic walk, exit port
(entry + 1) mod deg, back at the start after 2(n-1) moves), the map, the centre (central node or
central edge), walk to the central node (wait) or to the nearer endpoint of the central edge,
then Procedure Extend-Labels on the central edge.  Checks the bound 3n + 2 floor(log2 l) + 6.
"""
import random, sys, itertools

def random_tree(n, rng):
    adj = {v: [] for v in range(n)}
    for v in range(1, n):
        u = rng.randrange(v)
        adj[u].append(v); adj[v].append(u)
    for v in adj: rng.shuffle(adj[v])          # the port numbering: adj[v][p]
    return adj

def port_to(adj, v, u): return adj[v].index(u)

def dfs_tour(adj, s):
    """Nodes visited by the basic walk from s for 2(n-1) moves (start included)."""
    n = len(adj)
    if n == 1: return [s]
    path = [s]; v = s; p = 0
    for _ in range(2 * (n - 1)):
        u = adj[v][p]; q = port_to(adj, u, v); v = u; p = (q + 1) % len(adj[v]); path.append(v)
    assert path[-1] == s
    return path

def centre(adj):
    n = len(adj)
    leaves = [v for v in adj if len(adj[v]) <= 1]; deg = {v: len(adj[v]) for v in adj}
    rem = n; layer = leaves
    removed = set()
    while rem > 2:
        rem -= len(layer); nxt = []
        for v in layer:
            removed.add(v)
            for u in adj[v]:
                if u not in removed:
                    deg[u] -= 1
                    if deg[u] == 1: nxt.append(u)
        layer = nxt
    return [v for v in adj if v not in removed]

def bfs_path(adj, a, b):
    prev = {a: None}; q = [a]
    for v in q:
        for u in adj[v]:
            if u not in prev: prev[u] = v; q.append(u)
    p = [b]
    while p[-1] != a: p.append(prev[p[-1]])
    return p[::-1]

def extend(L):
    s = [1, 0] + [b for b in map(int, bin(L)[2:]) for _ in (0, 1)]
    return s

def schedule(adj, s, L):
    """The positions of the agent, round by round from its start (an infinite generator)."""
    tour = dfs_tour(adj, s)
    for v in tour: yield v
    c = centre(adj)
    if len(c) == 1:
        target = c[0]; p = bfs_path(adj, s, target)
        for v in p[1:]: yield v
        while True: yield target
    x, y = c
    px, py = bfs_path(adj, s, x), bfs_path(adj, s, y)
    p = px if len(px) <= len(py) else py
    for v in p[1:]: yield v
    here, there = p[-1], (y if p[-1] == x else x)
    s_ = extend(L); i = 0
    while True:
        if s_[i % len(s_)] == 1: here, there = there, here
        yield here; i += 1

def run(adj, sa, sb, La, Lb, tau, horizon):
    """Agent a starts at round 0, agent b at round tau (dormant on sb before).  Returns the first
    meeting round counted from tau (negative: before b's start), or None."""
    ga, gb = schedule(adj, sa, La), schedule(adj, sb, Lb)
    pa = next(ga); pb = sb
    for t in range(horizon):
        if t >= tau:
            if t == tau: pb = next(gb)
        if pa == pb: return t - tau
        pa = next(ga)
        if t >= tau: pb = next(gb)
    return None

def main(trials, nmax, seed):
    rng = random.Random(seed); worst = 0; bad = []
    for _ in range(trials):
        n = rng.randint(2, nmax); adj = random_tree(n, rng)
        sa, sb = rng.randrange(n), rng.randrange(n)
        La = rng.randint(1, 300); Lb = rng.randint(1, 300)
        if La == Lb: continue
        tau = rng.randint(0, 4 * n + 20)
        if rng.random() < 0.5: La, Lb = Lb, La
        lam = min(La, Lb)
        bound = 3 * n + 2 * (lam.bit_length() - 1) + 6
        r = run(adj, sa, sb, La, Lb, tau, tau + 10 * bound + 50)
        if r is None or r > bound:
            bad.append((n, adj, sa, sb, La, Lb, tau, r, bound))
        else:
            worst = max(worst, r - 3 * n)
    print("trials", trials, "failures", len(bad), "worst (time - 3n)", worst)
    for b in bad[:5]: print(b)

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
