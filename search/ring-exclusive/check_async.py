"""Explicit ASYNC (CORDA, instantaneous moves) model check of algo5 on a ring of n nodes.
State: (config, pending) where pending = frozenset of (robot position, target).
Checks: no collision, no deadlock, every infinite execution reaches the crawl, and the crawl
makes every robot visit every node."""
import sys, itertools
from algo5 import rule, L_MOVER
sys.setrecursionlimit(1000000)

def canon_legit(S, n):
    return None

def check(n):
    from algo5 import gaps_from
    configs = [frozenset(c) for c in itertools.combinations(range(n), 5)]
    rules = {S: rule(S, n) for S in configs}
    def is_legit(S):
        # legit iff unique max gap and chain shape in L (either reading)
        r = rules[S]
        g = sorted((gaps_from(S, n, x, 1)[0] for x in S), reverse=True)
        if g[0] == g[1]: return False
        M = g[0]
        for x in S:
            if gaps_from(S, n, x, 1)[0] == M:
                y = (x + M + 1) % n
                hf = gaps_from(S, n, y, 1)[:4]
                return hf in L_MOVER or hf[::-1] in L_MOVER
    legit = {S for S in configs if is_legit(S)}
    # explore ASYNC states
    start = [(S, frozenset()) for S in configs]
    seen = set(start); stack = list(start); succ = {}
    while stack:
        st = stack.pop(); S, P = st
        out = []
        pend_robots = {x for x, t in P}
        # moves
        for (x, t) in P:
            if t in S:
                raise Exception(f"collision n={n} S={sorted(S)} P={sorted(P)}")
            S2 = (S - {x}) | {t}
            P2 = frozenset(p for p in P if p[0] != x)
            out.append(((S2, P2), True))
        # looks by enabled robots without pending
        for x, ts in rules[S].items():
            if x in pend_robots: continue
            for t in ts:
                out.append(((S, P | {(x, t)}), False))
        if not out:
            raise Exception(f"deadlock n={n} S={sorted(S)}")
        succ[st] = out
        for s2, _ in out:
            if s2 not in seen:
                seen.add(s2); stack.append(s2)
    # pending moves in a state must agree with current rule (invariant)
    bad = [st for st in seen if any(t not in rules[st[0]].get(x, ()) for x, t in st[1])]
    # acyclicity of the graph restricted to non-legit-or-pending states (looks only add
    # pending, so any cycle contains a move)
    nonleg = {st for st in seen if not (st[0] in legit)}
    color = {}
    def dfs(u):
        color[u] = 1
        for v, _ in succ[u]:
            if v not in nonleg: continue
            c = color.get(v, 0)
            if c == 1: raise Exception(f"cycle outside legit n={n} at {sorted(v[0])} {sorted(v[1])}")
            if c == 0: dfs(v)
        color[u] = 2
    for u in nonleg:
        if color.get(u, 0) == 0: dfs(u)
    # legit configurations: single mover, successor legit, crawl explores
    for S in legit:
        r = rules[S]
        assert len(r) == 1 and all(len(v) == 1 for v in r.values())
        (x, ts), = r.items(); t = next(iter(ts))
        assert (S - {x}) | {t} in legit
    # follow crawl with robot identities from one legit config
    S0 = next(iter(legit)); pos = sorted(S0); visits = [set([p]) for p in pos]
    S = S0
    for step in range(5 * n * 3):
        (x, ts), = rules[S].items(); t = next(iter(ts))
        i = pos.index(x); pos[i] = t; visits[i].add(t); S = frozenset(pos)
    assert all(len(v) == n for v in visits), "crawl does not explore"
    return len(seen), len(bad)

if __name__ == "__main__":
    for n in map(int, sys.argv[1:]):
        print(n, check(n), flush=True)
