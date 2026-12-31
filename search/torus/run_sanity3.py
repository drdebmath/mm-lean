"""Sanity check: with NCOL=3 (no chirality) the engine should find a 3-robot
3-colour algorithm (cf. Darwich et al.'s A2) from a line initial configuration,
and the algorithm must pass verification on all C x R tori, 4 <= C,R <= 10."""
import os, sys, time, ast
os.environ.setdefault('NCOL', '3')
sys.setrecursionlimit(100000)
from search import *
print('NCOL', NCOL, 'chiral', CHIRAL, 'swap_ok', SWAP_OK, 'reps', len(REPS), flush=True)
shapes = [ast.literal_eval(a) for a in sys.argv[1:]] or [
    [(0, 0, 1), (0, 1, 1), (0, 2, 2)],   # F F B (A2's initial shape)
    [(0, 0, 1), (0, 1, 2), (0, 2, 3)],
    [(0, 0, 1), (0, 1, 1), (0, 2, 1)],
]
sizes = [(6, 7), (7, 6), (5, 8), (9, 5)]
tori = [Torus(*z) for z in sizes]
ver = [Torus(C, R) for C in range(4, 11) for R in range(4, 11) if (C, R) not in sizes]
t0 = time.time()
for sh in shapes:
    S = Search(tori, cap=6000, verify=[(T, (lambda T, sh=sh: place(T, sh))) for T in ver])
    inits = [place(T, sh) for T in tori]
    found = S.run(inits, {}, {(i, s) for i, s in enumerate(inits)},
                  [(i, s) for i, s in enumerate(inits)], {})
    print(sh, 'nodes', S.nodes, 'found', found, 'vfail', getattr(S, 'vfail', 0),
          'caphits', getattr(S, 'caphits', 0), '%.1fs' % (time.time() - t0), flush=True)
    if found:
        print('FOUND', sh, S.sols[0], flush=True)
