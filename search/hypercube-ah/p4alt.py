import random, itertools, collections
import sim
from sim import *
a,u,v,b=N(0,0,1),N(0,0,0),N(0,1,0),N(1,1,0)
opts={'u->v':(u,v),'u->a':(u,a),'u->out':(u,N(1,0,0)),'a->u':(a,u),'a->101':(a,N(1,0,1)),'a->011':(a,N(0,1,1))}
rep=sim.T1["4.4"][0]
c0=None
for r in [1,2]:
  for combo in itertools.combinations(opts,r):
    if len({opts[k][0] for k in combo})<r: continue
    sim.T1["4.4"]=(rep,[opts[k] for k in combo])
    c=Cube(3); rng=random.Random(11); C=collections.Counter(); worst=0
    for t in range(1500):
        pos=random_start(c,rng,10)
        ep,bad=run(c,pos,random.Random(rng.random()),60)
        if ep is None:
            occ=set(bad); C[c.moves(occ,bad[0])[0]]+=1
        else: worst=max(worst,ep)
    print(combo,"fails",sum(C.values()),dict(C.most_common(3)),"worst",worst)
