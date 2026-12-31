import sys, random
sys.path.insert(0,'search/coverdfs')
from sim import run, rand_graph
rng=random.Random(7)
def mk(adj, order):
    nbr={}
    for v in adj:
        l=sorted(adj[v]) if order=='sorted' else (sorted(adj[v],reverse=True) if order=='rev' else rng.sample(sorted(adj[v]),len(adj[v])))
        nbr[v]=l
    return nbr
def add(adj,u,v): adj[u].add(v); adj[v].add(u)
worst=0
for m in []:
  for tail in [5,30]:
    n=m+tail+m
    adj={v:set() for v in range(n)}
    # root 0 .. path of length tail to clique A (m nodes), and root also attached to clique B
    for i in range(tail): add(adj,i,i+1)
    A=list(range(tail+1,tail+1+m)); B=list(range(tail+1+m,n))
    add(adj,tail,A[0])
    for x in A:
        for y in A:
            if x<y: add(adj,x,y)
    add(adj,0,B[0])
    for x in B:
        for y in B:
            if x<y: add(adj,x,y)
    for order in ['sorted','rev','shuf']:
        for k in [m+tail, m+tail+m//2, n]:
            r=run(mk(adj,order),k,0,rng,maxT=60*k+200)
            assert r[0]=='ok', (r,m,tail,order,k)
            worst=max(worst,r[1]/k)
print('lollipops ok, worst rounds/k', worst)
w2=0
for trial in range(120):
    n=rng.randint(2,40); p=rng.choice([0.05,0.1,0.3,0.7,1.0])
    adj0=rand_graph(n,p,rng); adj={v:set(adj0[v]) for v in adj0}
    for order in ['sorted','rev','shuf']:
        k=rng.randint(1,n)
        r=run(mk(adj,order),k,rng.randrange(n),rng,maxT=60*k+200)
        assert r[0]=='ok',(r,n,adj,order,k)
        w2=max(w2,(r[1] or 0)/k)
print('random ok, worst rounds/k', w2)
