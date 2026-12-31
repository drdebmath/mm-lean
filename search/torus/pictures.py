"""Print one period of an execution (first adversary option) as pictures.
Usage: pictures.py 'shape' 'rules' C R steps"""
import sys, ast
from search import *
sh = ast.literal_eval(sys.argv[1]); rules = ast.literal_eval(sys.argv[2]); C, R, K = map(int, sys.argv[3:6])
T = Torus(C, R); s = place(T, sh)
snaps = []
for t in range(K):
    occ = {p: c for p, c in s}
    deg = len(T.succ(s, rules))
    rows = ['t=%-2d d%d ' % (t, deg) + ''] + [''.join('.ab'[occ.get(x + y * C, 0)] for x in range(C)) for y in reversed(range(R))]
    snaps.append(rows)
    s = T.succ(s, rules)[0]
for i in range(0, K, 8):
    blk = snaps[i:i + 8]
    for j in range(R + 1):
        print('   '.join(b[j].ljust(9) for b in blk))
    print()
