"""Local progress lemma check: from every configuration C (not legit, not the block), the
deterministic sequence of rule moves reaches L or a configuration whose max gap exceeds M(C).
Reports the maximal number of steps needed, and the worst configurations (as gap words)."""
import sys, itertools
from algo5 import rule, gaps_from, L_MOVER
def maxgap(S,n): return max(gaps_from(S,n,x,1)[0] for x in S)
def canon(S,n):
    return min(min(gaps_from(S,n,x,1),gaps_from(S,n,x,-1)) for x in S)
def legit(S,n):
    g=sorted((gaps_from(S,n,x,1)[0] for x in S),reverse=True)
    if g[0]==g[1]: return False
    for x in S:
        if gaps_from(S,n,x,1)[0]==g[0]:
            hf=gaps_from(S,n,(x+g[0]+1)%n,1)[:4]
            return hf in L_MOVER or hf[::-1] in L_MOVER
def step(S,n):
    r=rule(S,n); x=min(r); t=min(r[x]); return (S-{x})|{t}
for n in map(int,sys.argv[1:]):
    seen={}; worst=(0,None)
    for c in itertools.combinations(range(n),5):
        S=frozenset(c); k=canon(S,n)
        if k in seen: continue
        seen[k]=1
        if legit(S,n) or k==(0,0,0,0,n-5): continue
        M=maxgap(S,n); T=S; steps=0
        while True:
            T=step(T,n); steps+=1
            if legit(T,n) or maxgap(T,n)>M: break
            assert steps<50,(k,)
        if steps>worst[0]: worst=(steps,k)
    print(n,len(seen),worst,flush=True)
