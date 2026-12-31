"""Referee's own line/ring stepper for CAT3, from the report's rule table (not rules.py)."""
import itertools
RULES = [  # (L, X, S, R, newcolour, move)  move: -1 towards L, +1 towards R, 0 stay
 ("",0,"1","2",1,0),("",1,"0","2",2,1),("",2,"","01",0,0),("",1,"","02",0,0),("",0,"2","1",1,-1),
 ("",0,"","2",0,1),("0",2,"","1",1,0),("",1,"","2",2,0),("",2,"","0",2,-1),("",0,"","02",0,1),
 ("",2,"0","0",2,-1),("",0,"0","2",0,1),("0",0,"","2",0,1),("",1,"1","0",0,1),("",0,"","11",2,-1),
 ("1",0,"","2",0,1),("",1,"2","0",0,0),("",0,"","12",2,0),("",2,"2","1",0,-1),("",1,"","22",1,1),
 ("1",2,"","1",0,0),("",0,"2","2",1,1),("",2,"","02",1,-1),("1",1,"","2",0,-1),("",1,"","1",2,-1),
 ("",2,"1","0",0,-1),("",2,"","1",1,1),("0",1,"","2",0,0),("",1,"0","0",2,-1),("",1,"0","1",2,1)]
ms = lambda s: tuple(sorted(int(ch) for ch in s))
RULES = [(ms(L), X, ms(S), ms(R), nc, mv) for L, X, S, R, nc, mv in RULES]

def actions(pos, col, n=None):
    """list per robot of the set of possible (newcol, delta); empty = not enabled."""
    occ = {}
    for p, c in zip(pos, col): occ.setdefault(p, []).append(c)
    nb = (lambda p, d: (p + d) % n) if n else (lambda p, d: p + d)
    out = []
    for i, p in enumerate(pos):
        own = list(occ[p]); own.remove(col[i]); own = tuple(sorted(own))
        l = tuple(sorted(occ.get(nb(p, -1), ()))); r = tuple(sorted(occ.get(nb(p, 1), ())))
        opts = set()
        for L, X, S, R, nc, mv in RULES:
            if X != col[i] or S != own: continue
            if L == l and R == r: opts.add((nc, mv))
            if L == r and R == l: opts.add((nc, -mv))
        out.append(opts)
    return out

def show(pos, col, alive, lo, hi, lab):
    cells = {p: [] for p in range(lo, hi + 1)}
    for i, (p, c, a) in enumerate(zip(pos, col, alive)):
        cells.setdefault(p, []).append(lab[i] + str(c) + ('' if a else '*'))
    return ' '.join((','.join(cells[p]) or '.') for p in sorted(cells))
