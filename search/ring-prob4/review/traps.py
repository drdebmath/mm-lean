"""Referee check 1: fair traps of Phase I (original and repaired), via maximal end components.

A trap = a set of non-4-segment states and adversary actions closed under all coin outcomes
(an end component) in which every robot is either activated by some action or is not
enabled in some state (so it can be activated there at no cost) -> fair scheduler that
avoids the 4-segment forever with probability 1 once inside.  Every towerless
configuration is a legal start, so any such MEC is a counterexample.
Also checks: no tower is ever created (asserted in indep.actions)."""
import sys
from indep import states, actions, rules


def mecs(n, fix):
    A = {}
    for s in states(n):
        if rules(s, n, fix) is None:
            continue
        A[s] = [(S, [t for _, _, t in outs]) for S, outs in actions(s, n, fix)]
    alive = set(A)
    act = {s: list(A[s]) for s in A}
    while True:
        # drop actions leaving alive; drop states with no actions
        changed = False
        for s in list(alive):
            act[s] = [a for a in act[s] if all(t in alive for t in a[1])]
            if not act[s]:
                alive.discard(s); changed = True
        # SCC decomposition and drop actions crossing SCCs
        comp = scc(alive, act)
        for s in alive:
            k = len(act[s])
            act[s] = [a for a in act[s] if all(comp.get(t) == comp[s] for t in a[1])]
            if len(act[s]) != k:
                changed = True
        if not changed:
            break
    comps = {}
    for s in alive:
        comps.setdefault(comp[s], []).append(s)
    return [(c, act) for c in comps.values()], A


def scc(nodes, act):
    idx, low, on, st, comp = {}, {}, set(), [], {}
    counter = [0]
    sys.setrecursionlimit(100000)
    def dfs(v):
        idx[v] = low[v] = counter[0]; counter[0] += 1; st.append(v); on.add(v)
        for a in act[v]:
            for w in a[1]:
                if w not in nodes:
                    continue
                if w not in idx:
                    dfs(w); low[v] = min(low[v], low[w])
                elif w in on:
                    low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            while True:
                w = st.pop(); on.discard(w); comp[w] = v
                if w == v:
                    break
    for v in nodes:
        if v not in idx:
            dfs(v)
    return comp


def gaps(s, n):
    return tuple((s[(i + 1) % 4] - s[i] - 1) % n for i in range(4))


if __name__ == '__main__':
    lo, hi, fix = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    for n in range(lo, hi + 1):
        res, A = mecs(n, fix)
        fair = []
        for c, act in res:
            cs = set(c)
            robots = set()
            for s in c:
                for S, _ in act[s]:
                    robots |= set(S)
                robots |= set(range(4)) - set(rules(s, n, fix))
            if robots == {0, 1, 2, 3}:
                fair.append(c)
        shapes = sorted({tuple(sorted(gaps(s, n))) for c in fair for s in c})
        print('n=%d fix=%d states=%d MECs=%d fairMECs=%d gap-multisets=%s'
              % (n, fix, len(A), len(res), len(fair), shapes), flush=True)
