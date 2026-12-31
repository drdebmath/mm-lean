"""Trace an algorithm on a torus: follow the first adversary option each round
and report the period of the configuration up to translation, its
translation vector and the out-degree statistics of the reachable graph.
Usage: trace.py 'shape' 'rules' C R"""
import sys, ast
from search import *
sh = ast.literal_eval(sys.argv[1]); rules = ast.literal_eval(sys.argv[2])
C, R = int(sys.argv[3]), int(sys.argv[4])
T = Torus(C, R)
s = place(T, sh)
ok, why = check_explore(T, s, rules); print('check', ok, why)
def rel(s):
    best = None
    for p0, _ in s:
        x0, y0 = p0 % C, p0 // C
        k = tuple(sorted((((p % C - x0) % C), ((p // C - y0) % R), c) for p, c in s))
        if best is None or k < best[0]: best = (k, (x0, y0))
    return best
hist = {}
for t in range(400):
    k, org = rel(s)
    print(t, sorted(((p % C, p // C, c) for p, c in s)), 'deg', len(T.succ(s, rules)))
    if k in hist:
        t0, o0 = hist[k]; print('period', t - t0, 'translation', ((org[0]-o0[0]) % C, (org[1]-o0[1]) % R)); break
    hist[k] = (t, org)
    s = T.succ(s, rules)[0]
