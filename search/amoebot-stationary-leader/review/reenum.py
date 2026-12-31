"""Independent re-implementation (referee) of the enumeration in ../separated.py.
Different methods: canonical form by sorted tuple after translation; symmetry centre
from the centroid (exact fractions); hole test by counting empty components of a
padded hexagonal-ball window; separation via explicit common-neighbour search.
Axial coords; R = rotation by 60 deg: (x,y)->(-y,x+y)."""
import sys
from fractions import Fraction as F
from collections import Counter
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def canon(S):
    mx=min(S); return tuple(sorted((x-mx[0],y-mx[1]) for x,y in S))
def rot(v,c,j):
    x,y=v[0]-c[0],v[1]-c[1]
    for _ in range(j): x,y=-y,x+y
    return (x+c[0],y+c[1])
def syms(S):
    n=len(S); c=(F(sum(x for x,_ in S),n),F(sum(y for _,y in S),n)); Ss=set(S); out=[]
    for j in (1,2,3):          # generators of orders 6,3,2
        img=[rot(v,c,j) for v in S]
        if all(a.denominator==1 and b.denominator==1 for a,b in img) and {(int(a),int(b)) for a,b in img}==Ss:
            out.append((j,c))
    return out
def holes(S):
    Ss=set(S); xs=[x for x,_ in S]; ys=[y for _,y in S]
    W=[(x,y) for x in range(min(xs)-2,max(xs)+3) for y in range(min(ys)-2,max(ys)+3) if (x,y) not in Ss]
    Wset=set(W); seen=set(); comps=0
    for s in W:
        if s in seen: continue
        comps+=1; st=[s]; seen.add(s)
        while st:
            v=st.pop()
            for a,b in D:
                w=(v[0]+a,v[1]+b)
                if w in Wset and w not in seen: seen.add(w); st.append(w)
    return comps-1
def N(v): return {v}|{(v[0]+a,v[1]+b) for a,b in D}
def classify(S,j,c):
    Ss=set(S); m={1:6,2:3,3:2}[j]
    centre_occ = c[0].denominator==1 and c[1].denominator==1 and (int(c[0]),int(c[1])) in Ss
    sep=True
    for p in S:
        for i in range(1,m):
            q=rot(p,c,j*i); q=(int(q[0]),int(q[1]))
            if N(p)&N(q)&Ss: sep=False
    return m,not centre_occ,sep
def gen(Nmax):
    lvl={((0,0),)}
    yield 1,lvl
    for n in range(2,Nmax+1):
        nx=set()
        for S in lvl:
            Ss=set(S)
            for v in S:
                for a,b in D:
                    w=(v[0]+a,v[1]+b)
                    if w not in Ss: nx.add(canon(S+(w,)))
        lvl=nx; yield n,lvl
if __name__=="__main__":
    Nmax=int(sys.argv[1])
    for n,lvl in gen(Nmax):
        c=Counter(); ex={}
        for S in lvl:
            sy=syms(S)
            if not sy: continue
            h=holes(S)>0
            cl=[classify(S,j,cc) for j,cc in sy]
            free=any(f for _,f,_ in cl); sep=any(s for *_,s in cl); occ=any(not f for _,f,_ in cl)
            key=('hole' if h else 'nohole', 'free' if free else '-', 'sep' if sep else '-', 'occ' if occ else '-')
            c[key]+=1; ex.setdefault(key,S)
        print(n,len(lvl),dict(sorted(c.items())),flush=True)
        for k in sorted(ex):
            if k[0]=='hole': print('   ',k,ex[k])
