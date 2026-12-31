import random, sys, collections
from sim import *
d=int(sys.argv[1]); trials=int(sys.argv[2]); kmax=int(sys.argv[3]) if len(sys.argv)>3 else 10
rng=random.Random(5); c=Cube(d); C=collections.Counter(); S=collections.Counter(); worst=0
for t in range(trials):
    pos=random_start(c,rng,kmax)
    ep,bad=run(c,pos,random.Random(rng.random()),30*d)
    if ep is None:
        occ=set(bad); task,_=c.moves(occ,bad[0]); C[(len(occ),task)]+=1
        st=set(pos); S[(len(st), c.moves(st,pos[0])[0])]+=1
    else: worst=max(worst,ep)
print("worst",worst,"fails",sum(C.values())); print("final",C.most_common(12)); print("start",S.most_common(12))
