import itertools, collections
from ring3 import ALGOS
from lasso import steps, disabled, short_cycle
def name(a): return ' '.join(f"{''.join(map(str,k))}:{v}" for k,v in a.items())
G=4; hard=collections.defaultdict(list)
for i,alg in enumerate(ALGOS):
    for g1 in range(G+1):
        for g2 in range(g1,G+1):
            init=(0,g1,g1+g2)
            if disabled(alg,init)=={0,1,2}: continue
            c=short_cycle(alg,init)
            if c is None or len(c)>2: hard[(g1,g2)].append((i, None if c is None else len(c)))
for k,v in sorted(hard.items()): print(k, len(v), collections.Counter(x[1] for x in v))
