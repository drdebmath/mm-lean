"""Three-robot terminating exploration, FSYNC, phi=1, no chirality (marker + shuttling pair).
Canonical view v = (own, M_self, M_N, M_E, M_S, M_W) in some frame; M = tuple of colours or '~' marker for wall."""
import sys
from core import *
from sim import run, OPP
def parse(v):
    own=v[0][0]
    cells=[None if x==('~',) else x for x in v[1:]]
    return own, cells  # cells[0]=self node, cells[1..4]=N,E,S,W
def where(cells,col):
    return [i for i in range(1,5) if cells[i] is not None and col in cells[i]]
def walls(cells): return [i for i in range(1,5) if cells[i] is None]
def occupied(cells): return [i for i in range(1,5) if cells[i]]
STAY=0
def rule(v):
    own,cells=parse(v)
    me=cells[0]; W=walls(cells); occ_=occupied(cells)
    if len(me)>1:            # in a tower
        others=list(me); others.remove(own)
        o=others[0]
        if set(me)=={'N0','Y'}:   # first column turn, round 2
            uw=where(cells,'u')[0]
            return ('D', [OPP[w] for w in W if OPP[w]!=uw][0]) if own=='Y' else ('d',STAY)
        return (own,STAY)        # final tower {U,u}: stop
    if own=='D':
        dd=where(cells,'d')
        if dd:
            ahead=OPP[dd[0]]
            if ahead in W: return ('X', dd[0])      # south wall: swap with d
            return ('D', ahead)
        return (own,STAY)
    if own=='d':
        if where(cells,'D'): return ('d', where(cells,'D')[0])
        if where(cells,'X'): return ('u', where(cells,'X')[0])
        return (own,STAY)
    if own in ('U','X'):
        uu=where(cells,'u') if own=='U' else where(cells,'d')
        if not uu: return (own,STAY)
        ahead=OPP[uu[0]]
        if ahead not in W: return ('U', ahead)
        # arrival at the north wall (ahead is wall); marker beside?
        m0=where(cells,'N0')
        if m0: return ('Y', m0[0])                 # first column: climb onto the initial marker
        mm=where(cells,'M')
        if not mm: return (own,STAY)
        other=OPP[mm[0]]
        if other in W: return (own,STAY)          # last column: stop
        return ('Y', other)
    if own=='u':
        if where(cells,'U'): return ('u', where(cells,'U')[0])
        if where(cells,'X'): return ('u', where(cells,'X')[0])
        mm=where(cells,'M'); yy=where(cells,'Y')
        if mm and yy: return ('d', yy[0])          # top turn round 2
        T=[i for i in range(1,5) if cells[i] and set(cells[i])=={'N0','Y'}]
        if T: return ('M', STAY)                   # first column turn round 2
        return (own,STAY)
    if own=='Y':
        if where(cells,'u'): return ('D', [i for i in range(1,5) if i not in W and i!=where(cells,'u')[0] and OPP[i] in W][0])
        return (own,STAY)
    if own=='M':
        if where(cells,'u') and not where(cells,'U'): return ('M', where(cells,'u')[0])
        return (own,STAY)
    return (own,STAY)
INIT=[(0,0,'d'),(1,0,'D'),(0,1,'N0')]
if __name__=='__main__':
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    bad=0; allviews=set()
    for m in range(lo,hi+1):
        for n in range(lo,hi+1):
            res=run(rule,INIT,m,n)
            if res[0]!='OK': bad+=1; print(m,n,res[:4] if res[0]!="STOP-UNEXPLORED" else res[:4])
            else: allviews|=res[4]
    print('bad',bad,'distinct views used',len(allviews))
