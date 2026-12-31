"""Sequential (one robot per step) gait search, generic colours, interior of the grid, phi = 1.
A step moves ONE robot by a direction fixed by the symmetry group of its view (positions of occupied
neighbour nodes; with generic colours every occupied neighbour is distinguishable, so the stabiliser is:
no occupied neighbour -> D4 (no deterministic move); all occupied neighbours on one axis -> only moves
along that axis; otherwise trivial -> any move).  We look for a cycle of configurations (up to
translation) with nonzero net displacement, never passing through an ALIGNED configuration (all robots
on one row or one column: such a configuration is mirror-symmetric about that line, so the side /
forward information is lost).  Option 'conn' also requires the visibility graph to stay connected.
usage: python seqgait.py K D [conn]"""
import sys, itertools
K=int(sys.argv[1]); D=int(sys.argv[2]); CONN=len(sys.argv)>3
DIRS=[(-1,0),(0,1),(1,0),(0,-1)]
def norm(ps):
    r0=min(p[0] for p in ps); c0=min(p[1] for p in ps)
    return tuple(sorted((p[0]-r0,p[1]-c0) for p in ps)),(r0,c0)
def allowed(ps,i):
    p=ps[i]; S=set(ps[:i]+ps[i+1:])
    nb=[d for d in DIRS if (p[0]+d[0],p[1]+d[1]) in S]
    if not nb: return []
    if all(d[1]==0 for d in nb): return [(-1,0),(1,0)]
    if all(d[0]==0 for d in nb): return [(0,1),(0,-1)]
    return DIRS
def aligned(ps):
    return len({p[0] for p in ps})==1 or len({p[1] for p in ps})==1
def connected(ps):
    seen={0};st=[0]
    while st:
        i=st.pop()
        for j in range(len(ps)):
            if j not in seen and abs(ps[i][0]-ps[j][0])+abs(ps[i][1]-ps[j][1])<=1: seen.add(j);st.append(j)
    return len(seen)==len(ps)
def ok(n):
    if aligned(n): return False
    if max(max(x[0] for x in n),max(x[1] for x in n))>D: return False
    if CONN and not connected(n): return False
    return True
def succ(ps):
    ps=list(ps)
    for i in range(len(ps)):
        for d in allowed(ps,i):
            q=ps[:]; q[i]=(ps[i][0]+d[0],ps[i][1]+d[1])
            n,o=norm(q)
            if ok(n): yield n,o
cells=[(r,c) for r in range(D+1) for c in range(D+1)]
starts=set()
for ps in itertools.combinations_with_replacement(cells,K):
    n,_=norm(ps)
    if ok(n): starts.add(n)
edges={s:list(set(succ(s))) for s in starts}
sys.setrecursionlimit(1000000)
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
    if len(comp)==1: continue
    pot={comp[0]:(0,0)};stack=[comp[0]];incons=None
    while stack:
        v=stack.pop()
        for w,o in edges[v]:
            if w not in cs: continue
            pw=(pot[v][0]+o[0],pot[v][1]+o[1])
            if w not in pot: pot[w]=pw;stack.append(w)
            elif pot[w]!=pw: incons=(v,w,o)
    if incons:
        bad+=1
        if bad<=3: print('translating SCC size',len(comp),'e.g.',incons)
print('K',K,'D',D,'conn',CONN,'states',len(edges),'nontrivial SCCs',sum(1 for x in sccs if len(x)>1),'translating SCCs',bad)
