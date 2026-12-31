import sys, random
sys.path.insert(0,'search/coverdfs')
from sim import run
rng=random.Random(5)
for n in [20,40,80,160]:
    nbr={v:[u for u in range(n) if u!=v] for v in range(n)}
    for k in [n//2, n-1, n]:
        r=run(nbr,k,0,rng,maxT=60*k+100)
        print('clique',n,k,r, 'rounds/k=%.2f'%((r[1] or 0)/k))
# path-of-cliques / star-like / binary trees
for n in [60,120]:
    # complete bipartite-ish & random dense
    nbr={}
    adj={v:set() for v in range(n)}
    for u in range(n):
        for v in range(u+1,n):
            if rng.random()<0.5: adj[u].add(v); adj[v].add(u)
    for v in range(n): adj[v].add((v+1)%n); adj[(v+1)%n].add(v)
    for v in range(n): l=sorted(adj[v]); nbr[v]=l
    r=run(nbr,n,0,rng,maxT=60*n+100); print('dense',n,r,'%.2f'%(r[1]/n))
