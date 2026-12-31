"""Faster exact check of perpetual exploration for larger grids, valid when every recurrent SCC
is graded (see period.py): layers 0..P-1 by BFS distance from a reference state r, every edge
goes from layer i to layer i+1, and the edges into layer 0 come from layer P-1.

Every cycle of the state graph lies in a recurrent SCC and, in a graded SCC, is a concatenation
of one-period walks between layer-0 states.  For layer-0 states s, s' let A(s, s') be the set of
nodes v such that SOME one-period walk from s to s' never has a robot on v; it is computed exactly
by the bitmask recurrence  A(u) = (OR_{p -> u} A(p)) AND NOT occ(u)  over the layered DAG
(A(s) = ALL AND NOT occ(s)).  A run can avoid v for ever iff the relation {(s, s') : v in A(s, s')}
on layer-0 states has a cycle.  The same criterion as vone33.perpetual_check, faster; the two
are compared on 3..16 x 3..16 (see README section of VONE33.md).

Usage: python fastcheck.py A1 A2 B1 B2 [--start=all] [--compare]
"""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vone33 as V


def occmask(b, s):
    m = 0
    for (x, y, _) in s:
        m |= 1 << (x * b + y)
    return m


def fast_perpetual(a, b, g):
    rec = V.cyclic_part(set(g), g)
    ALL = (1 << (a * b)) - 1
    bad = 0                 # nodes some run avoids for ever
    periods = []
    for comp in V.tarjan_sccs(rec, g):
        comp = set(comp)
        r = min(comp)
        d = {r: 0}; q = collections.deque([r])
        while q:
            u = q.popleft()
            for v in g[u]:
                if v in comp and v not in d:
                    d[v] = d[u] + 1; q.append(v)
        P = set()
        for u in comp:
            for v in g[u]:
                if v == r:
                    P.add(d[u] + 1)
                elif d[v] != d[u] + 1:
                    return None, None, 'not graded'
        if len(P) != 1:
            return None, None, 'not graded'
        P = P.pop()
        periods.append(P)
        layer0 = [u for u in comp if d[u] % P == 0]
        # with the BFS grading only r is at distance 0; layer-0 states = {r}
        assert layer0 == [r]
        layers = collections.defaultdict(list)
        for u in comp:
            layers[d[u]].append(u)
        A = {r: ALL & ~occmask(b, r)}
        back = 0
        for i in range(1, P):
            for u in layers[i]:
                m = 0
                for p in layers[i - 1]:
                    if u in g[p] and p in A:
                        m |= A[p]
                A[u] = m & ~occmask(b, u)
        for p in layers[P - 1]:
            if r in g[p]:
                back |= A.get(p, 0)
        bad |= back
    return bad, periods, 'ok'


def main():
    A1, A2, B1, B2 = map(int, sys.argv[1:5])
    allst = '--start=all' in sys.argv
    table, _ = V.build_table(V.rules_from_raw(V.RULES_RAW))
    nbad = 0
    for a in range(A1, A2 + 1):
        for b in range(B1, B2 + 1):
            starts = (V.paper_starts(a, b) if allst else
                      [V.corner_start(a, b)] if '--start=corner' in sys.argv else
                      [V.designated_start(a, b)])
            g, st = V.explore(a, b, starts, table)
            bad, periods, msg = fast_perpetual(a, b, g)
            formula = 8 * (a - 1) * (b - 1) - 2 * (a == 3) - 2 * (b == 3)
            ok = (msg == 'ok' and bad == 0 and not st['wallMoves'])
            line = '%2dx%-2d states=%d periods=%s formula=%d towers=%d swaps=%d wallMoves=%d %s' % (
                a, b, len(g), periods, formula, st['towers'], st['swaps'], len(st['wallMoves']),
                'OK' if ok else 'FAIL %s bad=%s' % (msg, bad))
            if '--compare' in sys.argv:
                fails, _ = V.perpetual_check(a, b, g)
                exact_bad = sum(1 << (x * b + y) for ((x, y), _) in fails)
                line += ' exact-agrees=%s' % (exact_bad == (bad or 0))
            if periods and any(p != formula for p in periods):
                line += ' PERIOD-MISMATCH'
            nbad += not ok
            print(line, flush=True)
    print('grids failing:', nbad)


if __name__ == '__main__':
    main()
