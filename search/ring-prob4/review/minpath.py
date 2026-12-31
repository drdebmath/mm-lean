"""Referee check 4: minimum over schedulers AND coin outcomes (shortest path) of Phase I moves
from (0,k,0,k), n = 2k+4, and from (0,k,0,k+1), n = 2k+5 -- lower bound of Theorem 4.3(3)."""
import heapq
from indep import actions, rules
def start(gs, n):
    pos=[0]; 
    for g in gs[:3]: pos.append(pos[-1]+g+1)
    return tuple(pos)
for n in range(10, 31):
    k=(n-4)//2
    gs=(0,k,0,k) if n%2==0 else (0,k,0,k+1)
    s0=start(gs,n); dist={s0:0}; pq=[(0,s0)]; best=None
    while pq:
        d,s=heapq.heappop(pq)
        if d>dist[s]: continue
        if rules(s,n,True) is None: best=d; break
        for S,outs in actions(s,n,True):
            for p,c,t in outs:
                if c==0: continue
                if d+c<dist.get(t,1e9): dist[t]=d+c; heapq.heappush(pq,(d+c,t))
    print(n, gs, 'min PhaseI moves over all executions', best, 'claimed', 2*k, 'total>=', best+1+n-5, '(claim', 2*n-8 if n%2==0 else 2*n-9, ')')
