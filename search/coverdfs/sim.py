"""Simulate CoverDFS.rule (MobilityMatters/Survey/Dispersion/CoverDFS.lean) on the engine semantics."""
import random, sys
from dataclasses import dataclass, replace, fields

@dataclass(frozen=True)
class St:
    clk:int=0; set:bool=False; par:object=None; ps:object=None; lc:object=None; cov:object=None
    lcu:object=None; pu:object=None; stp:bool=False; mode:int=0; base:int=0; cnt:int=0
    lcH:object=None; dep:object=None; ptr:object=None; pH:object=None; pp:object=None; rp:int=0; ob:bool=False
# dep: None or ('some', o)

def tick(s): return replace(s, clk=(s.clk+1)%4)
def Fc(all_): return sum(1 for (_,a) in all_ if not a.set)
def rk(me, all_): return sum(1 for (l,a) in all_ if (not a.set) and l < me[0])
def sOf(O):
    for (_,a) in O:
        if a.set: return a
    return None
def vOf(O):
    for (_,a) in O:
        if a.set and a.cov is not None and not a.stp: return a
    return None
def fOf(O):
    for (_,a) in O:
        if not a.set: return a
    return None
def minU(all_):
    u=[a.pp for (_,a) in all_ if (not a.set) and (not a.ob) and a.pp is not None]
    return min(u) if u else None
def fwdOf(O):
    g=fOf(O)
    if g is None: return None
    return minU(O) if g.mode==1 else None
def mkSet(c,par,ps,stp): return St(clk=c,set=True,par=par,ps=ps,stp=stp)
def setRule(arr,s,O):
    if s.clk==0:
        g=fOf(O)
        if g is not None and g.dep is not None: return (replace(tick(s),lcu=g.dep[1]),'stay')
        return (tick(s),'stay')
    if s.clk==1:
        return (tick(s), ('leave', s.cov if s.cov is not None else 0) if (s.cov is not None and not s.stp) else 'stay')
    if s.clk==2:
        if s.cov is not None and not s.stp:
            return (replace(tick(s), stp=any(a.set for (_,a) in O)), ('leave', s.pu if s.pu is not None else 0))
        return (tick(s),'stay')
    q=fwdOf(O)
    if q is not None:
        if s.cov is not None: return (replace(tick(s),lc=q),'stay')
        return (replace(tick(s),lc=q,cov=q,pu=arr(q)),'stay')
    return (tick(s),'stay')
def probe(deg,arr,s,b,r):
    if b+r<deg:
        return (replace(tick(s),mode=1,base=b,pp=b+r,rp=arr(b+r),ob=False,dep=None),('leave',b+r))
    return (replace(tick(s),mode=1,base=b,pp=None,dep=None),'stay')
def ee(O): return 0 if sOf(O) is not None else 1
def free0(deg,arr,me,all_):
    s=me[1]
    if s.mode==0:
        if rk(me,all_)==0: return (mkSet(1,None,None,False),'stay')
        return probe(deg,arr,replace(s,cnt=0,lcH=None),0,rk(me,all_)-1)
    if s.mode==1:
        e=ee(all_[1:])
        if rk(me,all_)<e: return (replace(tick(s),mode=1,pp=None,dep=None),'stay')
        return probe(deg,arr,s,s.base,rk(me,all_)-e)
    return (replace(tick(s),dep=None),'stay')
def free1(s,O):
    if s.pp is not None: return (replace(tick(s),ob=any(a.set for (_,a) in O)),'stay')
    return (tick(s),'stay')
def free2(s,O):
    if s.pp is not None:
        return (replace(tick(s),ob=s.ob or any(a.set for (_,a) in O)),('leave',s.rp))
    v=vOf(O)
    return (replace(tick(s),pH=(v.pu if v is not None else None)),'stay')
def parOf(s0,pH): return s0.par if s0 is not None else pH
def gpH(all_):
    for (_,a) in all_:
        if (not a.set) and a.pH is not None: return a.pH
    return None
def free3(deg,arr,me,O):
    s=me[1]; all_=[me]+O; s0=sOf(O); F=Fc(all_); e=0 if s0 is not None else 1; pH=gpH(all_)
    s2=replace(tick(s),pp=None,ob=False,pH=None,rp=0)
    if s.mode==1:
        q=minU(all_)
        if q is not None:
            if s0 is not None and s0.cov is None:
                if F==s.cnt+1: return (replace(s2,mode=2,ptr=None,cnt=s.cnt+1),('leave',q))
                return (replace(s2,mode=1,base=0,lcH=None,cnt=s.cnt+1),('leave',q))
            if rk(me,all_)==0: return (mkSet(0,arr(q),s.lcH,False),('leave',q))
            if F==s.cnt+1: return (replace(s2,mode=2,ptr=None),('leave',q))
            return (replace(s2,mode=1,base=0,lcH=None),('leave',q))
        if deg <= s.base+F-e:
            b=parOf(s0,pH)
            if b is not None:
                return (replace(s2,mode=1,base=arr(b)+1,lcH=arr(b),dep=(None if s0 is not None else ('some',s.lcH))),('leave',b))
            return (s2,'stay')
        return (replace(s2,base=s.base+F-e),'stay')
    if s.mode in (2,3):
        if s.mode==2: q = s0.lc if s0 is not None else s.ptr
        else: q = s.ptr
        if q is not None:
            ptr = (s0.lcu if s0.cov==q else None) if s0 is not None else None
            return (replace(s2,mode=2,ptr=ptr),('leave',q))
        if s0 is None and rk(me,all_)==0: return (mkSet(0,None,None,True),'stay')
        b=parOf(s0,pH)
        if b is not None:
            return (replace(s2,mode=3,ptr=(s0.ps if s0 is not None else None)),('leave',b))
        return (s2,'stay')
    return (s2,'stay')
def rule(deg,arr,me,O):
    if me[1].set: return setRule(arr,me[1],O)
    c=me[1].clk
    if c==0: return free0(deg,arr,me,[me]+O)
    if c==1: return free1(me[1],O)
    if c==2: return free2(me[1],O)
    return free3(deg,arr,me,O)

def rand_graph(n, p, rng):
    while True:
        adj={v:set() for v in range(n)}
        for u in range(n):
            for v in range(u+1,n):
                if rng.random()<p: adj[u].add(v); adj[v].add(u)
        # connected?
        seen={0}; st=[0]
        while st:
            x=st.pop()
            for y in adj[x]:
                if y not in seen: seen.add(y); st.append(y)
        if len(seen)==n: break
    nbr={}
    for v in range(n):
        l=list(adj[v]); rng.shuffle(l); nbr[v]=l
    return nbr

def maxfield(s):
    m=0
    for f in fields(s):
        x=getattr(s,f.name)
        if isinstance(x,bool): x=int(x)
        if x is None: x=0
        if isinstance(x,tuple): x=(x[1] or 0)+2 if x[1] is not None else 1
        m=max(m,x)
    return m

def run(nbr,k,root,rng,maxT=None):
    n=len(nbr)
    labels=list(range(k)); rng.shuffle(labels)
    pos=[root]*k; st=[St() for _ in range(k)]
    D=max(len(v) for v in nbr.values())
    if maxT is None: maxT=200*k+100
    lastchange=None; maxf=0
    for t in range(maxT):
        newpos=list(pos); newst=list(st)
        for i in range(k):
            v=pos[i]; deg=len(nbr[v])
            def arr(p,v=v):
                if p<deg: return nbr[nbr[v][p]].index(v)
                return 0
            O=[(labels[j],st[j]) for j in range(k) if j!=i and pos[j]==v]
            s,a=rule(deg,arr,(labels[i],st[i]),O)
            newst[i]=s
            if a!='stay':
                p=a[1]
                if p>=deg: return ('badport',t,i,p,deg)
                newpos[i]=nbr[v][p]
        if newpos!=pos: lastchange=t+1
        pos,st=newpos,newst
        maxf=max(maxf,max(maxfield(s) for s in st))
    disp=len(set(pos))==k
    return ('ok' if disp else 'notdisp', lastchange, maxf, D)

if __name__=='__main__':
    rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    worst=0
    for trial in range(400):
        n=rng.randint(1,14); p=rng.choice([0.15,0.3,0.6,1.0])
        nbr=rand_graph(n,p,rng); k=rng.randint(1,n); root=rng.randrange(n)
        r=run(nbr,k,root,rng)
        if r[0]!='ok':
            print('FAIL',r,n,k,nbr,root); break
        worst=max(worst,(r[1] or 0)/k)
    print('done, worst rounds/k =',worst)
