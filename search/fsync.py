import itertools, sys
from ring3 import ALGOS, moves, sccs
def analyse_f(alg, n, start):
    seen={start}; stack=[start]; G={}
    while stack:
        s=stack.pop()
        opts=[moves(alg,n,s,r) for r in range(3)]
        G[s]=[tuple(d) for d in itertools.product(*opts)]
        for t in G[s]:
            if t not in seen: seen.add(t); stack.append(t)
    for x in range(n):
        ns={s for s in seen if x not in s}
        for comp in sccs(list(ns), lambda s:[t for t in G[s] if t in ns]):
            cs=set(comp)
            if len(comp)>1 or any(t in cs for t in G[comp[0]]): return x
    return None
n=int(sys.argv[1])
starts=sorted({tuple(sorted(p)) for p in itertools.product(range(n),repeat=3)})
for i,alg in enumerate(ALGOS):
    w=[s for s in starts if analyse_f(alg,n,s) is None]
    if w: print(i, {''.join(map(str,k)):v for k,v in alg.items()}, w[:4])
