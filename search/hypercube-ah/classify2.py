import random, sys, collections
from sim import *
import os
use_fix(os.environ.get('SOURCE')!='1')
d=int(sys.argv[1]); trials=int(sys.argv[2]); kmax=int(sys.argv[3]); seed=int(sys.argv[4])
rng=random.Random(seed); c=Cube(d); C=collections.Counter(); worst=0; ok=0; maxb=collections.Counter()
def bdim(occ): return len(c.mbh(occ)[0])
for t in range(trials):
    pos=random_start(c,rng,kmax)
    ep,bad=run(c,pos,random.Random(rng.random()),30*d)
    if ep is None:
        occ=set(bad); C[(len(occ),bdim(occ),c.moves(occ,bad[0])[0])]+=1
    else: ok+=1; worst=max(worst,ep)
print("d",d,"ok",ok,"worst",worst,"fails",sum(C.values())); print(C.most_common(10))
