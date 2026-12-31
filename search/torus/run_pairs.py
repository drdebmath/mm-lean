"""Cross-check of tsearch with the Python engine (search.py): run the lazy
exhaustive search on one torus for every initial configuration listed in an
init file (gen_pair.py output).  Usage: run_pairs.py C R INITFILE [cap]"""
import sys, time
sys.setrecursionlimit(100000)
from search import *
C, R = int(sys.argv[1]), int(sys.argv[2])
cap = int(sys.argv[4]) if len(sys.argv) > 4 else 100000
T = Torus(C, R)
t0 = time.time(); nsol = 0; nund = 0; n = 0
for line in open(sys.argv[3]):
    if line.startswith('#'): continue
    a = list(map(int, line.split())); sh = [tuple(a[i:i + 3]) for i in (0, 3, 6)]
    S = Search([T], cap=cap)
    ini = place(T, sh)
    found = S.run([ini], {}, {(0, ini)}, [(0, ini)], {})
    ch = getattr(S, 'caphits', 0)
    n += 1; nsol += bool(found); nund += (not found and ch > 0)
    print('INIT', line.strip(), '| nodes', S.nodes, 'found', found, 'caphits', ch, '%.1fs' % (time.time() - t0), flush=True)
print('# done inits=%d with_solution=%d undecided=%d swap_ok=%s' % (n, nsol, nund, SWAP_OK))
