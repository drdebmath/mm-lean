"""Round-counting simulation of the rooted algorithms of proof/dispersion-more-agents.md.

Phase 1 = RootedOpt of Sudo et al. (DISC 2024, Sec. 5) run with k > n agents until the
DFS returns to the root with no unsettled neighbour.  Phase 2B = one distribution tour
(Theorem B, agents know k via ranks).  Phase 2C = layer-by-layer Euler tours (Theorem C,
O(Delta) bits, no counting) plus the two closing tours.  Counts rounds; checks the goal.
"""
import random, math, sys, itertools
import networkx as nx

def phase1(G, root, k):
    """Return (rounds, parent, children, n_settled, leftover)."""
    adj = {v: sorted(G[v]) for v in G}            # port p of v -> adj[v][p]
    port = {(v, u): p for v in G for p, u in enumerate(adj[v])}
    settled = {root}
    checked = {root: [None] * len(adj[root])}
    parent = {root: None}
    children = {root: []}
    explorers = k - 1
    t = 0
    def probe(w):
        nonlocal t
        ell = explorers
        helpers = 0
        while True:
            U_bot = [p for p, c in enumerate(checked[w]) if c is None]
            U0 = [p for p, c in enumerate(checked[w]) if c == 0]
            if not U_bot or len(U0) >= ell:
                break
            x = ell + helpers
            for p in U_bot[:min(x, len(U_bot))]:
                u = adj[w][p]
                if u in settled:
                    checked[w][p] = 1
                    checked[u][port[(u, w)]] = 1
                    helpers += 1
                else:
                    checked[w][p] = 0
            t += 2
        if helpers:
            t += 1                                  # helpers go home
        U0 = [p for p, c in enumerate(checked[w]) if c == 0]
        assert len(U0) < ell or k <= G.number_of_nodes()
    probe(root)
    w = root
    while True:
        U0 = [p for p, c in enumerate(checked[w]) if c == 0]
        if U0:
            p = U0[0]; u = adj[w][p]
            t += 1
            settled.add(u); parent[u] = w; children[w].append(u); children[u] = []
            checked[u] = [None] * len(adj[u]); checked[w][p] = 1
            explorers -= 1
            assert explorers >= 1
            w = u
            probe(w)
        elif parent[w] is not None:
            t += 1; w = parent[w]
        else:
            break
    assert len(settled) == G.number_of_nodes()
    return t, parent, children, explorers

def euler_len(n):
    return 2 * (n - 1)

def run(G, k, root=0):
    n = G.number_of_nodes()
    t1, parent, children, L = phase1(G, root, k)
    assert L == k - n
    # Theorem B: one distribution tour (preorder), q or q+1 extra per node.
    q, r = divmod(L, n)
    pre = []
    def dfs(v):
        pre.append(v)
        for c in children[v]: dfs(c)
    sys.setrecursionlimit(100000); dfs(root)
    loadB = {v: 1 + q + (1 if i < r else 0) for i, v in enumerate(pre)}
    tB = t1 + euler_len(n)
    # Theorem C: tours that drop one agent at each first visit, until the group is empty.
    loadC = {v: 1 for v in pre}
    left = L; tours = 0
    while left > 0:
        for v in pre:
            if left == 0: break
            loadC[v] += 1; left -= 1
        tours += 1
    tC = t1 + tours * euler_len(n) + 2 * euler_len(n)
    cap = math.ceil(k / n)
    assert sum(loadB.values()) == k and max(loadB.values()) <= cap
    assert sum(loadC.values()) == k and max(loadC.values()) <= cap
    return t1, tB, tC

if __name__ == "__main__":
    random.seed(1)
    rows = []
    for n in [20, 50, 100, 200]:
        graphs = {
            "path": nx.path_graph(n),
            "complete": nx.complete_graph(n),
            "gnp0.5": nx.gnp_random_graph(n, 0.5, seed=n),
            "lollipop": nx.lollipop_graph(n // 2, n - n // 2),
        }
        for name, G in graphs.items():
            if not nx.is_connected(G): continue
            m = G.number_of_edges()
            for k in [n + 1, 2 * n, 10 * n]:
                t1, tB, tC = run(G, k)
                rows.append((name, n, m, k, t1, tB, tC, round(t1 / n, 2)))
    print("graph n m k phase1 thmB thmC phase1/n")
    for r in rows: print(*r)
