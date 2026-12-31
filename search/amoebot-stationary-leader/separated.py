"""Enumerate small connected configurations (fixed polyhexes = node sets of the
triangular lattice) and classify their non-trivial rotational symmetries.

For a symmetry tau of order m we test
  * free:      no particle is fixed by tau (centre not occupied)
  * separated: for every particle p and 0<j<m, no particle lies in N[p] cap N[tau^j p]
               (closed lattice neighbourhoods), i.e. activations of p and tau^j p
               neither read nor write a common particle's memory.
Separated => no deterministic stationary algorithm elects a unique leader even under
the strong sequential fair scheduler (report, Theorem 2). Free => impossible under
a weak scheduler without locks (Theorem 1).
Axial coordinates; neighbours below; R = rotation by 60 degrees about the origin.
"""
import sys
from collections import Counter
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def R(v): x,y=v; return (-y, x+y)
def Rj(v,j):
    for _ in range(j): v=R(v)
    return v
def norm(S):
    mx=min(x for x,y in S); my=min(y for x,y in S if x==mx)
    return frozenset((x-mx,y-my) for x,y in S)
def nbhd(v): return [v]+[(v[0]+a,v[1]+b) for a,b in D]
def has_hole(S):
    xs=[x for x,y in S]; ys=[y for x,y in S]
    lo=(min(xs)-1,min(ys)-1); hi=(max(xs)+1,max(ys)+1)
    inb=lambda v: lo[0]<=v[0]<=hi[0] and lo[1]<=v[1]<=hi[1]
    seen={lo}; st=[lo]
    while st:
        v=st.pop()
        for w in nbhd(v)[1:]:
            if inb(w) and w not in S and w not in seen: seen.add(w); st.append(w)
    tot=(hi[0]-lo[0]+1)*(hi[1]-lo[1]+1)
    return len(seen)+len(S) < tot
def symmetries(S):
    S=set(S); p0=next(iter(S)); out=[]
    for j in range(1,6):
        r0=Rj(p0,j)
        for q in S:
            t=(q[0]-r0[0],q[1]-r0[1])
            f=lambda v,j=j,t=t:(Rj(v,j)[0]+t[0],Rj(v,j)[1]+t[1])
            if all(f(v) in S for v in S): out.append((j,f)); break
    return out
def classify(S):
    S=set(S); res=[]
    for j,f in symmetries(S):
        m={1:6,2:3,3:2,4:3,5:6}[j]
        free=all(f(p)!=p for p in S)
        sep=True
        for p in S:
            q=p
            for _ in range(m-1):
                q=f(q)
                common=set(nbhd(p))&set(nbhd(q))&S
                if common: sep=False
        res.append((m,free,sep))
    return res
def grow(N):
    level={norm({(0,0)})}
    yield 1,level
    for n in range(2,N+1):
        nxt=set()
        for S in level:
            for v in S:
                for w in nbhd(v)[1:]:
                    if w not in S: nxt.add(norm(S|{w}))
        level=nxt; yield n,level
if __name__=="__main__":
    N=int(sys.argv[1]) if len(sys.argv)>1 else 8
    for n,level in grow(N):
        c=Counter(); ex={}
        for S in level:
            cl=classify(S)
            if not cl: continue
            h=has_hole(S)
            anyfree=any(fr for m,fr,se in cl); anysep=any(se for m,fr,se in cl)
            key=(h,anyfree,anysep); c[key]+=1; ex.setdefault(key,sorted(S))
        print(n,len(level),dict(c))
        for k,v in ex.items():
            if k[2]: print('  separated example',k,v)
