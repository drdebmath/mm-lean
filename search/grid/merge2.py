"""Colour minimisation: merge colours of alg3 via a map f; the merged algorithm is the table
canon(f(view)) -> f(action), built from all views met on grids lo..hi; it must be consistent, and then it is
re-simulated (with the ambiguity check) on all grids lo2..hi2."""
import sys, itertools
from core import *
from sim import run
import importlib; alg3=importlib.import_module(sys.argv[2])
COLS=sys.argv[3].split(',')
lo,hi=3,9
def record(rule,init,m,n):
    """returns list of (raw canonical view, action in canonical frame, frames) actually used"""
    out={}
    def r2(v):
        a=rule(v); out[v]=a; return a
    res=run(r2,init,m,n)
    assert res[0]=='OK',res[:4]
    return out
base={}
for m in range(lo,hi+1):
    for n in range(lo,hi+1):
        base.update(record(alg3.rule,alg3.INIT,m,n))
print('views',len(base))
def mapview(v,f):
    return tuple(x if x==('~',) else tuple(sorted(f[c] for c in x)) for x in v)
def try_map(f):
    # merged table: canonical merged view -> merged action. Need to re-express action in the merged canonical frame.
    tab={}
    for v,(nk,d) in base.items():
        mv=mapview(v,f)
        # canonical form of mv among the 8 transforms of the *view tuple*
        # reconstruct transforms on view tuples: positions 2..5 = N,E,S,W
        best=None
        for gi,g in enumerate(G):
            perm=[OFF.index(g(o)) for o in OFF]   # canonical slot j looks at original slot perm[j]
            t=(mv[0],)+tuple(mv[1+perm[j]] for j in range(5))
            if best is None or key(t)<key(best[0]) : best=(t,[perm])
            elif key(t)==key(best[0]): best[1].append(perm)
        cv=best[0]
        acts=set()
        for perm in best[1]:
            # action dir d in original frame -> slot index in merged canonical frame
            acts.add((f[nk],perm.index(d)))
        if len(acts)!=1: return None   # merged view symmetric where it was not: move becomes ambiguous
        a=acts.pop()
        if tab.setdefault(key(cv),a)!=a: return None
    return tab
def merged_rule(tab):
    def r(v):
        return tab[v]
    return r
def check(f,tab,hi2):
    init=[(r,c,f[k]) for r,c,k in alg3.INIT]
    for m in range(3,hi2+1):
        for n in range(2,hi2+1):
            res=run(lambda v: tab.get(v,(v[0][0],0)) if True else None,init,m,n)
            if res[0]!='OK': return (m,n,res[:4])
    return None
best=None
K=int(sys.argv[1])
cnt=0
for labels in itertools.product(range(K),repeat=len(COLS)):
    if labels[0]!=0: continue
    # canonical labelling (first occurrences increasing)
    seen=[];ok=True
    for x in labels:
        if x not in seen:
            if x!=len(seen): ok=False;break
            seen.append(x)
    if not ok: continue
    f={c:str(l) for c,l in zip(COLS,labels)}
    tab=try_map(f)
    if tab is None: continue
    bad=check(f,tab,12)
    cnt+=1
    if bad is None:
        print('FOUND',K,'colours:',f); break
print('consistent maps tried',cnt)
