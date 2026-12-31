"""Smaller decision trees: explore every configuration whose views are all assigned, collect
the unassigned views of the frontier, and branch on the view that minimises the number of
leaves (exact minimum by memoised recursion, up to a depth cap)."""
import sys, functools
from search import options, starts, succs, Need
from search2 import failing

def explore_all(n, start, rules):
    graph = {}; needs = set()
    stack = [start]; seen = {start}
    while stack:
        c = stack.pop()
        try:
            s = succs(n, c, rules)
        except Need as e:
            needs.add(e.v)
            continue
        graph[c] = s
        for d in s or []:
            if d not in seen:
                seen.add(d); stack.append(d)
    return graph, needs

def make(n, start):
    @functools.lru_cache(maxsize=None)
    def best(key):
        rules = dict(key)
        graph, needs = explore_all(n, start, rules)
        if failing(n, start, graph):
            return (1, None)
        if not needs:
            return (float('inf'), 'SOLVER')
        bestv = None; bestc = float('inf')
        for v in sorted(needs):
            tot = 0
            for a in options(v):
                r2 = dict(rules); r2[v] = a
                tot += best(tuple(sorted(r2.items())))[0]
                if tot >= bestc:
                    break
            if tot < bestc:
                bestc = tot; bestv = v
        return (bestc, bestv)
    return best

if __name__ == '__main__':
    import time
    k = int(sys.argv[1]); n = int(sys.argv[2])
    t0 = time.time(); L = 0
    for st in starts(n, k):
        best = make(n, st)
        c, v = best(())
        L += c
        print(n, ''.join(map(str, st)), 'leaves', c, 'first', v, round(time.time() - t0, 1), flush=True)
    print('k', k, 'n', n, 'leaves', L, flush=True)
