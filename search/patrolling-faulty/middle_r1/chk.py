import numpy as np, random, time
from sched import objective
random.seed(3); np.random.seed(3)
t0=time.time(); worst=1e9; cnt=0
while time.time()-t0<15:
    nrt=random.randint(1,2); types=[]
    for i in range(nrt):
        for c in 'XY':
            types.append(c)
            for _ in range(random.randint(0,2)): types.append(random.choice('LR'))
    nb=sum(1 for t in types if t in 'LR')
    if nb==0: continue
    x=np.concatenate([np.random.rand(nb), np.zeros(len(types))])
    v=objective(types,x,3); cnt+=1
    if v<worst: worst=v; print(''.join(types), np.round(x[:nb],3), round(v,4))
print('evaluated',cnt,'min',worst)
