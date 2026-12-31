"""Check that rules.py (authors) and the referee's transcription of the report's table (refline.py)
give the same action on every view with at most 5 robots."""
import sys, itertools; sys.path.insert(0, '..')
from rules import TABLE
from refline import RULES
def msets(maxk):
    for k in range(maxk + 1):
        for m in itertools.combinations_with_replacement(range(3), k): yield m
diff = 0; nview = 0; sym_move = 0
for X in range(3):
    for S in msets(4):
        for l in msets(4 - len(S)):
            for r in msets(4 - len(S) - len(l)):
                nview += 1
                # referee: set of (nc, delta) with delta -1 towards l, +1 towards r
                mine = set()
                for L, X2, S2, R, nc, mv in RULES:
                    if X2 != X or S2 != S: continue
                    if L == l and R == r: mine.add((nc, mv))
                    if L == r and R == l: mine.add((nc, -mv))
                if len(mine) > 1: sym_move += 1
                A, B = (l, r) if l <= r else (r, l)
                t = TABLE.get((X, S, A, B)); theirs = set()
                if t:
                    nc, mv = t; d = 0 if mv == 0 else (-1 if mv == 'A' else 1)
                    if l > r: d = -d
                    theirs.add((nc, d))
                if mine != theirs: diff += 1; print('DIFF', X, S, l, r, mine, theirs)
print('views', nview, 'differences', diff, 'views with two options', sym_move, 'rules.py entries', len(TABLE))
