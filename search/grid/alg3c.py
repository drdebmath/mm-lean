"""Three robots, THREE colours {A,B,M}: terminating exploration of an m x n grid (m>=3, n>=2),
FSYNC, phi=1, no chirality.  A marker robot (colour M) stays on the north wall, just west of the column being
swept; a pair (back A, front B) shuttles down and up that column.  The pair always moves 'from A towards B'
along its own axis, which is deterministic even though its views are mirror-symmetric.  At the south wall the
pair swaps places; at the north wall the marker breaks the east/west symmetry and the trio shifts one column."""
import sys
from core import *
from sim import run, OPP
STAY=0
def parse(v):
    own=v[0][0]
    cells=[None if x==('~',) else x for x in v[1:]]
    return own, cells
def nb(cells,ms):   # directions whose multiset equals ms
    return [i for i in range(1,5) if cells[i] is not None and tuple(sorted(cells[i]))==tuple(sorted(ms))]
def walls(cells): return [i for i in range(1,5) if cells[i] is None]
def occd(cells): return [i for i in range(1,5) if cells[i]]
def rule(v):
    own,cells=parse(v); me=tuple(sorted(cells[0])); W=walls(cells); O=occd(cells)
    if me==('A','B'):                       # tower formed at the north wall after arrival
        mm=nb(cells,('M',))
        if len(mm)==1 and len(O)==1:
            away=OPP[mm[0]]
            if away in W: return (own,STAY)  # NE corner: done
            return ('M' if own=='A' else 'B', away)
        return (own,STAY)
    if me==('B','M'):
        aa=nb(cells,('A',)); mm=nb(cells,('M',))
        if len(aa)==1 and len(O)==1:        # column 0: B climbed onto the marker
            return (own,STAY) if own=='M' else ('A', [OPP[w] for w in W if OPP[w]!=aa[0]][0])
        if len(mm)==1 and len(O)==1:        # split: M-robot becomes back A, B goes down
            if own=='M': return ('A',STAY)
            return ('B',[OPP[w] for w in W if OPP[w]!=mm[0]][0])
        return (own,STAY)
    if len(me)>1: return (own,STAY)
    if own=='A':
        bb=nb(cells,('B',))
        if len(bb)==1: return ('A',bb[0])   # follow the front
        t=nb(cells,('B','M'))
        if len(t)==1 and len(O)==1: return ('B',[OPP[w] for w in W if OPP[w]!=t[0]][0])
        return (own,STAY)
    if own=='B':
        aa=nb(cells,('A',))
        if len(aa)==1:
            ahead=OPP[aa[0]]
            if len(O)==1:
                if ahead in W: return ('B',aa[0])        # south wall: swap
                return ('B',ahead)                       # travel
            mm=nb(cells,('M',))
            if len(O)==2 and mm:
                if mm[0]==ahead: return ('B',ahead)      # column 0: climb onto marker
                if ahead in W: return ('B',STAY)         # arrival at north wall
        return (own,STAY)
    if own=='M':
        t=nb(cells,('A','B'))
        if len(t)==1 and len(O)==1: return ('M',t[0])
        return (own,STAY)
    return (own,STAY)
INIT=[(0,0,'M'),(1,0,'A'),(2,0,'B')]
if __name__=='__main__':
    lo,hi=int(sys.argv[1]),int(sys.argv[2]); n_lo=int(sys.argv[3]) if len(sys.argv)>3 else 2
    bad=0; V=set()
    for m in range(lo,hi+1):
        for n in range(n_lo,hi+1):
            res=run(rule,INIT,m,n)
            if res[0]!='OK': bad+=1; print(m,n,res[:4])
            else: V|=res[4]
    print('bad',bad,'views',len(V))
