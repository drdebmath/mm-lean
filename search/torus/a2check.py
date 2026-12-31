"""Sanity check of the semantics: encode Darwich et al.'s A2 (3 robots, 3
colours, no chirality; Figs. 8-9 of the TCS paper) as a rule table of the
engine and check perpetual exploration on all C x R tori, 4 <= C,R <= 12."""
import os
os.environ['NCOL'] = '3'
from search import *
F, B, L = 1, 2, 3
E, N, W, S = 0, 1, 2, 3
def view(own, e=0, n=0, w=0, s=0): return (own, e, n, w, s)
A2_GLOBAL = [  # (global view, global move or None, new colour)
    (view(F, n=F), E, L),          # Fig 8 left (ambiguous E/W)
    (view(F, n=B, s=F), S, L),     # Fig 8 middle
    (view(B, s=F), S, B),          # Fig 8 right
    (view(L, e=L), W, L),          # Fig 9 (a)
    (view(L, n=B, w=L), W, F),     # (b)
    (view(B, s=L), None, B),       # (c)
    (view(L, e=F), W, L),          # (d)
    (view(F, w=L), W, F),          # (e)
    (view(L, e=F, n=B), S, F),     # (f)
    (view(B), None, B),            # isolated landmark stays idle
]
rules = {}
for v, m, c in A2_GLOBAL:
    rep, gs = CANON[v]
    rules[rep] = (None if m is None else gapp(gs[0], m), c)
INIT = [(0, 0, F), (0, 1, F), (0, 2, B)]   # column F F B, B on top
if __name__ == '__main__':
    bad = 0
    for C in range(4, 13):
        row = []
        for R in range(4, 13):
            T = Torus(C, R); ok, why = check_explore(T, place(T, INIT), rules)
            row.append('ok%d' % why if ok else why)
            bad += not ok
        print(C, ' '.join('%6s' % x for x in row))
    print('A2 failures:', bad, '(rules used:', len(rules), ')')
