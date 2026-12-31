"""Assemble main phase + gadget views + start; simulate on many grids."""
import sys
from model import simulate, actions
from main2 import rule, Table, W, K
from col0 import main_views
from gadget import dfs, sols, C0
fixed = main_views()
dfs(C0, {}, int(sys.argv[1]) if len(sys.argv) > 1 else 4, {C0})
STARTS = [((0, 0, W), (1, 0, W), (2, 0, K)), ((0, 0, K), (2, 0, W), (3, 0, K))]
for si, sol in enumerate(sols):
    for st0 in STARTS:
        tab = dict(fixed); tab.update(sol)
        res = []
        for m in range(4, 16):
            for n in range(4, 16):
                st, info, used = simulate(list(st0), tab, m, n, 2)
                if st != 'OK': res.append((m, n, st, info)); break
            if res: break
        print(si, st0, 'ALL OK' if not res else res)
