"""search2 with breadth-first exploration (the first unassigned view met on a shortest path is
branched on), and a count of the leaves of the decision tree."""
import sys, collections
from search import options, starts, succs, Need
from search2 import failing

def explore(n, start, rules):
    graph = {}
    dq = collections.deque([start]); seen = {start}
    while dq:
        c = dq.popleft()
        try:
            s = succs(n, c, rules)
        except Need as e:
            return graph, e.v
        graph[c] = s
        for d in s or []:
            if d not in seen:
                seen.add(d); dq.append(d)
    return graph, None

def solve(n, start, rules, out, stats):
    stats[0] += 1
    graph, need = explore(n, start, rules)
    if failing(n, start, graph):
        stats[1] += 1
        return
    if need is None:
        out.append(dict(rules)); return
    for a in options(need):
        r2 = dict(rules); r2[need] = a
        solve(n, start, r2, out, stats)

if __name__ == '__main__':
    import time
    k = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2:]]
    for n in ns:
        t0 = time.time(); tot = 0; L = 0
        for st in starts(n, k):
            out = []; stats = [0, 0]
            solve(n, st, {}, out, stats)
            tot += len(out); L += stats[1]
            print(n, ''.join(map(str, st)), 'solvers', len(out), 'leaves', stats[1], round(time.time() - t0, 1), flush=True)
        print('k', k, 'n', n, 'solvers', tot, 'leaves', L, flush=True)
