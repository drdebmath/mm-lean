"""Generate adversary certificates (lassos) on the line, robots confined to +-1 of their start.
pattern p = start positions (p0=0). table = canonical decisions on 7 views."""
import itertools, collections, json, sys
VIEWS = [(1,0,0),(1,0,1),(1,0,2),(1,1,1),(2,0,0),(2,0,1),(3,0,0)]
def opts(v): return ['S','M'] if v[1]==v[2] else ['S','A','B']
FAR=100
def patterns():
    ks=range(-3,4); P=set()
    for k1 in ks:
        for k2 in ks: P.add((0,k1,k2))
        for k3 in ks:
            if abs(k1+k3)>=4: P.add((0,k1,k1+k3)); P.add((0,k1-k3+0,k1) if False else (0,k1-k3,k1))
        P.add((0,k1,FAR)); P.add((0,FAR,k1)); P.add((0,FAR,FAR+k1))
    P.add((0,FAR,2*FAR))
    return sorted(P)
def cnt(pos,y): return sum(1 for q in pos if q==y)
def view(pos,i):
    x=pos[i]; o,l,r=cnt(pos,x),cnt(pos,x-1),cnt(pos,x+1)
    return (o,min(l,r),max(l,r)), l, r
def moves(T,pos,i):
    """list of (target, view used)"""
    v,l,r=view(pos,i); x=pos[i]
    if v not in T: return None, v
    d=T[v]
    if d=='S': return [x], v
    if l==r: return [x-1,x+1], v
    lowleft = l<r
    if d=='A': return [x-1] if lowleft else [x+1], v
    return [x+1] if lowleft else [x-1], v
def succ(T,p,dl):
    pos=tuple(p[i]+dl[i] for i in range(3))
    mv=[moves(T,pos,i)[0] for i in range(3)]
    known=[i for i in range(3) if mv[i] is not None]
    for m in range(1,len(known)+1):
        for S in itertools.combinations(known,m):
            for ds in itertools.product(*[mv[i] for i in S]):
                nd=list(dl)
                for i,t in zip(S,ds): nd[i]=t-p[i]
                if all(abs(z)<=1 for z in nd): yield S, tuple(nd)
def find_lasso(T,p):
    start=(0,0,0)
    par={start:None}; q=collections.deque([start]); order=[]
    while q:
        s=q.popleft(); order.append(s)
        for S,t in succ(T,p,s):
            if t not in par: par[t]=(s,S); q.append(t)
    best=None
    for s in order:
        # cycle search from s
        st=(s,frozenset()); cp={st:None}; q=collections.deque([st]); found=None
        while q and not found:
            u,cov=q.popleft()
            for S,t in succ(T,p,u):
                nc=cov|set(S); k=(t,nc)
                if t==s and nc=={0,1,2}: found=((u,cov),S,t); break
                if k not in cp: cp[k]=((u,cov),S); q.append(k)
        if found:
            (u,cov),S,t=found; cyc=[(S,t)]; k=(u,cov)
            while cp[k] is not None: (k2,S2)=cp[k]; cyc.append((S2,k[0])); k=k2
            cyc.reverse()
            pre=[]; x=s
            while par[x] is not None: y,S2=par[x]; pre.append((S2,x)); x=y
            pre.reverse()
            L=(pre,cyc)
            if best is None or len(pre)+len(cyc)<sum(map(len,best)): best=L
            if not pre: break
    return best
def used_views(T,p,L):
    U=set(); s=(0,0,0)
    for S,t in L[0]+L[1]:
        pos=tuple(p[i]+s[i] for i in range(3))
        for i in S: U.add(view(pos,i)[0])
        s=t
    return U
def build(p, pi, k, cache):
    """decision tree over views in VIEWS order, partial assignment pi"""
    # try: lasso valid with only pi
    L=find_lasso(pi,p)
    if L is not None: return ('leaf', L, dict(pi))
    if k==len(VIEWS): raise Exception('no lasso for full table %s %s'%(p,pi))
    v=VIEWS[k]
    return ('node', v, {d: build(p, {**pi, v:d}, k+1, cache) for d in opts(v)})
def leaves(t):
    return 1 if t[0]=='leaf' else sum(leaves(c) for c in t[2].values())
if __name__=='__main__':
    P=patterns(); print(len(P),'patterns')
    tot=0; trees={}
    for p in P:
        t=build(p,{},0,{}); trees[p]=t; tot+=leaves(t)
    print('total leaves',tot)
    import pickle; pickle.dump(trees,open('trees.pkl','wb'))
