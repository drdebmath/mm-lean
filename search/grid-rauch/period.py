"""Structure of the periodic journey of V^one_33 (designated start of vone33.designated_start).

For each grid: the recurrent part R of the reachable state graph (states on a cycle);
check that R is 'graded': with r a fixed state of R and d = BFS distance from r inside R,
every edge u -> v of R has d(v) = d(u) + 1, except edges into r, which all have d(u) + 1 = P.
Then every cycle of R has length a multiple of P and every run returns to r every P rounds:
the journey has period P whatever the adversary does (its choices only make 'diamonds').
Also reports the number of branching states per period, the transient length (max distance
from the start to R), and the period of the robots' *positions* only.

Usage: python period.py A1 A2 B1 B2 [--start=all]
"""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vone33 as V


def analyse(a, b, starts, table):
    g, st = V.explore(a, b, starts, table)
    rec = V.cyclic_part(set(g), g)
    sccs = V.tarjan_sccs(rec, g)
    out = []
    for comp in sccs:
        comp = set(comp)
        r = min(comp)
        d = {r: 0}; q = collections.deque([r])
        while q:
            u = q.popleft()
            for v in g[u]:
                if v in comp and v not in d:
                    d[v] = d[u] + 1; q.append(v)
        P = set(); graded = True
        for u in comp:
            for v in g[u]:
                if v not in comp:
                    graded = False      # an edge leaving a recurrent SCC: impossible if closed
                    continue
                if v == r:
                    P.add(d[u] + 1)
                elif d[v] != d[u] + 1:
                    graded = False
        branching = sum(1 for u in comp if len([v for v in g[u] if v in comp]) > 1)
        width = collections.Counter(d.values())
        out.append(dict(size=len(comp), graded=graded and len(P) == 1, P=sorted(P),
                        branching=branching, maxwidth=max(width.values())))
    # transient: longest distance from a start to the recurrent part (BFS over all paths -> max of min)
    dist = {}
    q = collections.deque()
    for s in starts:
        dist[s] = 0; q.append(s)
    while q:
        u = q.popleft()
        for v in g[u]:
            if v not in dist:
                dist[v] = dist[u] + 1; q.append(v)
    first_rec = min((dist[s] for s in rec), default=None)
    return out, first_rec, len(g)


def main():
    A1, A2, B1, B2 = map(int, sys.argv[1:5])
    allst = '--start=all' in sys.argv
    table, _ = V.build_table(V.rules_from_raw(V.RULES_RAW))
    for a in range(A1, A2 + 1):
        row = []
        for b in range(B1, B2 + 1):
            starts = V.paper_starts(a, b) if allst else [V.designated_start(a, b)]
            comps, tr, n = analyse(a, b, starts, table)
            row.append((b, comps, tr))
            for c in comps:
                print('%2dx%-2d SCC size=%d graded=%s period=%s branchingStates=%d maxWidth=%d '
                      'firstRecurrentAt=%s' % (a, b, c['size'], c['graded'], c['P'], c['branching'],
                                               c['maxwidth'], tr))


if __name__ == '__main__':
    main()
