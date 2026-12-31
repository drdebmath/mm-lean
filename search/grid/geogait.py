"""Geometric gait search with 'generic' colours (every robot may have a fresh colour at each step, so
consistency of the rule table never binds).  In the interior of the grid, a robot's view is then symmetric
exactly under the reflections fixing each occupied neighbour node; a deterministic move must be fixed by that
stabiliser:  no occupied neighbour -> stay; occupied neighbours all on one axis -> stay or move along it;
otherwise -> any move.  We look for a cycle of configurations (up to translation) with nonzero displacement
that never puts all robots on one row or column (such configurations are mirror-symmetric, so the side of the
sweep is lost)."""
import sys, itertools
K=int(sys.argv[1]); D=int(sys.argv[2])
DIRS=[(0,0),(-1,0),(0,1),(1,0),(0,-1)]
def norm(ps):
    r0=min(p[0] for p in ps); c0=min(p[1] for p in ps)
    return tuple(sorted((p[0]-r0,p[1]-c0) for p in ps)),(r0,c0)
def allowed(ps,i):
    p=ps[i]; S=set(ps)
    nb=[d for d in DIRS[1:] if (p[0]+d[0],p[1]+d[1]) in S]
    if not nb: return [(0,0)]
    if all(d[1]==0 for d in nb): return [(0,0),(-1,0),(1,0)]
    if all(d[0]==0 for d in nb): return [(0,0),(0,1),(0,-1)]
    return DIRS
def collinear(ps):
    return len({p[0] for p in ps})==1 or len({p[1] for p in ps})==1
def succ(ps):
    for mv in itertools.product(*[allowed(ps,i) for i in range(len(ps))]):
        q=[(p[0]+d[0],p[1]+d[1]) for p,d in zip(ps,mv)]
        n,o=norm(q)
        if collinear(n): continue
        if max(max(x[0] for x in n),max(x[1] for x in n))>D: continue
        yield n,o
# all starting shapes in a DxD box
starts=set()
cells=[(r,c) for r in range(D+1) for c in range(D+1)]
for ps in itertools.combinations_with_replacement(cells,K):
    n,_=norm(ps)
    if not collinear(n): starts.add(n)
edges={}
for s in starts:
    edges[s]=list({(n,o) for n,o in succ(list(s))})
# SCCs via iterative Tarjan
import sys
sys.setrecursionlimit(100000)
idx={};low={};st=[];on=set();sccs=[];c=[0]
def tarjan(v):
    idx[v]=low[v]=c[0];c[0]+=1;st.append(v);on.add(v)
    for w,_ in edges[v]:
        if w not in idx: tarjan(w);low[v]=min(low[v],low[w])
        elif w in on: low[v]=min(low[v],idx[w])
    if low[v]==idx[v]:
        comp=[]
        while True:
            w=st.pop();on.discard(w);comp.append(w)
            if w==v:break
        sccs.append(comp)
for v in edges:
    if v not in idx: tarjan(v)
bad=0
for comp in sccs:
    cs=set(comp)
    if len(comp)==1 and not any(w==comp[0] for w,_ in edges[comp[0]]): continue
    pot={comp[0]:(0,0)};stack=[comp[0]];incons=None
    while stack:
        v=stack.pop()
        for w,o in edges[v]:
            if w not in cs: continue
            pw=(pot[v][0]+o[0],pot[v][1]+o[1])
            if w not in pot: pot[w]=pw;stack.append(w)
            elif pot[w]!=pw: incons=(v,w,o)
    if incons:
        bad+=1; print('SCC with translating cycle, size',len(comp),'example',incons); 
print('states',len(edges),'nontrivial SCCs',sum(1 for x in sccs if len(x)>1),'translating SCCs',bad)
