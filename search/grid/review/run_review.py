import sys, time
sys.path.insert(0, 'search/grid/review')
from indep_sim import *

INIT = [(0, 0, 'M'), (1, 0, 'A'), (2, 0, 'B')]
INIT_2xn = [(0, 0, 'M'), (0, 1, 'A'), (0, 2, 'B')]   # start along the long side on 2 x n

def sweep(name, table, sizes):
    t0 = time.time(); bad = []; allviews = set(); br = 0; maxr = {}
    for (m, n) in sizes:
        init = INIT if m >= 3 else INIT_2xn
        st, info = explore(table, init, m, n)
        if st != 'OK':
            bad.append((m, n, st, info)); print(name, m, n, st, str(info)[:300]); continue
        allviews |= info['viewset']; br += info['branching_states']
        if info['terminals'] != 1: print('multiple terminals', m, n, info['terminals'])
        maxr[(m, n)] = info['rounds']
    print(f"{name}: {len(sizes)} grids, failures={len(bad)}, branching states={br}, "
          f"distinct view classes={len(allviews)}, {time.time()-t0:.1f}s")
    return bad, allviews, maxr

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    sizes = [(m, n) for m in range(3, hi + 1) for n in range(2, hi + 1)] + [(2, n) for n in range(3, hi + 1)]
    b1, V1, R1 = sweep('text-rules', text_rule, sizes)
    tab = alg3c_adapter()
    b2, V2, R2 = sweep('alg3c-table', tab, sizes)
    # compare the two tables on all view classes ever reached
    diff = [v for v in V1 | V2 if text_rule(v) != tab(v)]
    print('views where text rules and alg3c differ:', len(diff))
    for v in diff[:20]: print('  ', v, text_rule(v), tab(v))
    print('equivariance violations text:', len(equivariance_check(text_rule, V1 | V2)),
          ' alg3c:', len(equivariance_check(tab, V1 | V2)))
    for k in [(3,2),(3,3),(5,7),(hi,hi)]:
        if k in R1: print('rounds', k, R1[k], 'vs 2mn+O(n):', 2*k[0]*k[1])
