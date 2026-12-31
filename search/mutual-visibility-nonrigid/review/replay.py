"""Independent exact replay of the Shrink collision (referee; does not import shrink_sim.py).

Shrink (Algorithm 1 of Di Luna et al., Inf. Comput. 2017), transcribed from the paper:
 4  |V|=3 and H a segment -> move orthogonally (not used here)
 7  r* vertex of H: light := Vertex; if all of V are Vertex: terminate; elif |V|>2:
10-11 a, b = ccw / cw hull neighbours (handedness = adversary's choice)
12-13 u := a/2, gamma := 1/2
14-19 for r in V\\{r*}: r = alpha a + beta b; if alpha+beta < gamma: u:=r, gamma:=alpha+beta
        elif alpha+beta == gamma and r 'closer to b' than u: u := r
20-21 v := gamma b; move to (u+v)/2
22  elif all others Vertex and r* interior of H: move to midpoint of any edge of H
Coordinates are global (Shrink is similarity-invariant apart from handedness and the edge choice).
Tie rule: TIE='euclid' (literal: |r-b| < |u-b|) or TIE='alongv' (|r-v| < |u-v|, intended).
"""
from fractions import Fraction as F
import itertools, sys

def sub(p,q): return (p[0]-q[0], p[1]-q[1])
def add(p,q): return (p[0]+q[0], p[1]+q[1])
def mul(k,p): return (k*p[0], k*p[1])
def cross(p,q): return p[0]*q[1]-p[1]*q[0]
def d2(p,q): d=sub(p,q); return d[0]*d[0]+d[1]*d[1]
def mid(p,q): return mul(F(1,2), add(p,q))

def hull(P):  # strict hull vertices, ccw (monotone chain, collinear points dropped)
    P = sorted(set(P))
    def half(pts):
        h=[]
        for p in pts:
            while len(h)>=2 and cross(sub(h[-1],h[-2]), sub(p,h[-2]))<=0: h.pop()
            h.append(p)
        return h
    lo=half(P); up=half(P[::-1]); return lo[:-1]+up[:-1]

def on_seg(p,a,b):
    return cross(sub(b,a),sub(p,a))==0 and min(a[0],b[0])<=p[0]<=max(a[0],b[0]) and min(a[1],b[1])<=p[1]<=max(a[1],b[1])

def visible(pos,i):
    return [j for j in range(len(pos)) if j==i or not any(on_seg(pos[k],pos[i],pos[j]) for k in range(len(pos)) if k not in (i,j))]

def interior(p,H):
    n=len(H); return all(cross(sub(H[(k+1)%n],H[k]),sub(p,H[k]))>0 for k in range(n))

def shrink(pos, light, i, mirror, edge_k, tie='euclid', trace=False):
    V = visible(pos,i); P=[pos[j] for j in V]; H=hull(P); me=pos[i]
    if me in H:
        newlight='V'
        if all((light[j] if j!=i else 'V')=='V' for j in V): return ('terminate',me,newlight)
        k=H.index(me); n=len(H)
        a=sub(H[(k+1)%n],me); b=sub(H[(k-1)%n],me)   # ccw / cw neighbours in a ccw frame
        if mirror: a,b=b,a                            # adversary flips handedness
        u=mul(F(1,2),a); g=F(1,2)
        det=cross(a,b)
        for j in V:
            if j==i: continue
            r=sub(pos[j],me); al=cross(r,b)/det; be=cross(a,r)/det; lev=al+be
            if trace: print('   robot',j,'alpha',al,'beta',be,'level',lev)
            if lev<g: u=r; g=lev
            elif lev==g:
                ref = b if tie=='euclid' else mul(g,b)
                if d2(r,ref)<d2(u,ref): u=r
        v=mul(g,b); dest=add(me,mid(u,v))
        return ('move',dest,newlight)
    if all(light[j]=='V' for j in V if j!=i) and interior(me,H):
        n=len(H); e=(H[edge_k%n],H[(edge_k+1)%n]); return ('move',mid(*e),light[i])
    return ('stay',me,light[i])

if __name__=='__main__':
  for tie in ('euclid','alongv'):
    print('=== tie rule:',tie)
    C,A,B=(F(0),F(0)),(F(10),F(0)),(F(3),F(9))
    Q=add(add(mul(F(3,8),C),mul(F(11,40),A)),mul(F(7,20),B))
    assert Q==(F(19,5),F(63,20))
    pos=[C,A,B,Q]; light=['O']*4
    # round 0: C,A,B active, both handedness choices must agree (default move symmetric)
    new=list(pos); nl=list(light)
    for i in (0,1,2):
        outs={shrink(pos,light,i,m,0,tie) for m in (False,True)}
        assert len(outs)==1, outs
        act,d,l=outs.pop(); print('round0',i,act,d,l); new[i]=d; nl[i]=l
    pos,light=new,nl
    C1,A1,B1,Q1=pos
    H=hull(pos); print('hull after round 0',H,'Q interior',interior(Q1,H),'Q visible to all', all(3 in visible(pos,i) for i in range(3)))
    # round 1: Q's options
    M=mid(C1,B1)
    opts=[shrink(pos,light,3,False,k,tie) for k in range(3)]
    print('Q options',[o[1] for o in opts],' M=',M,' M selectable',any(o[1]==M for o in opts))
    print('Q sq dist to the three midpoints', sorted((d2(Q1,mid(H[k],H[(k+1)%3])),mid(H[k],H[(k+1)%3])) for k in range(3)))
    for m in (False,True):
        print(' C, mirror',m); act,dC,_=shrink(pos,light,0,m,0,tie,trace=True); print('  C dest',dC)
        stop=mid(Q1,M)
        print('  Q stopped at',stop,' travelled^2',d2(Q1,stop),' collision', stop==dC)
