# Single X-chain relaxation: after X_j ends at time 0 at position 1, a sequence of excursions;
# each b needs K services (first-visit times) by deadline mu-1+b. Minimize required mu.
import numpy as np, itertools, time
from scipy.optimize import minimize
K=3
def req_mu(types, hs):
    t=0.0; ex=[]
    for ty,h in zip(types,hs):
        ex.append((ty,t,h)); t+= 1.0 if ty in 'XY' else 2*h
    pts={0.0,1.0,0.5}
    for ty,h in zip(types,hs):
        if ty=='L': pts|={h, min(h+1e-9,1)}
        if ty=='R': pts|={1-h, max(1-h-1e-9,0)}
    pts|=set(np.linspace(0,1,21))
    worst=-1e9
    for b in pts:
        if b<0 or b>1: continue
        serv=[]
        for ty,s,h in ex:
            if ty=='X': serv.append(s+b)
            elif ty=='Y': serv.append(s+1-b)
            elif ty=='L' and b<=h: serv.append(s+b)
            elif ty=='R' and b>=1-h: serv.append(s+1-b)
        if len(serv)<K: return 1e9
        serv.sort()
        worst=max(worst, serv[K-1]-b+1)
    return worst
def seqs(maxb):
    base=['Y','X','Y']
    out=set()
    for nb in range(0,maxb+1):
        for slots in itertools.product(range(4), repeat=nb):  # slot k = before base[k] (3 = after last)
            for kinds in itertools.product('LR', repeat=nb):
                seq=[]
                for k in range(4):
                    seq += [kinds[i] for i in range(nb) if slots[i]==k]
                    if k<3: seq.append(base[k])
                out.add(tuple(seq))
    return sorted(out,key=len)
np.random.seed(0)
t0=time.time(); best=(1e9,None)
S=seqs(3)
print(len(S),'sequences')
for types in S:
    nb=sum(1 for t in types if t in 'LR')
    if nb==0:
        v=req_mu(types,[0]*len(types)); 
        if v<best[0]: best=(v,types,None)
        continue
    bb=1e9; bx=None
    for trial in range(4):
        x0=np.random.rand(nb)
        def f(x):
            it=iter(np.clip(x,0,1)); hs=[next(it) if t in 'LR' else 0 for t in types]
            return req_mu(types,hs)
        r=minimize(f,x0,method='Nelder-Mead',options={'maxiter':300,'xatol':1e-5,'fatol':1e-6})
        if r.fun<bb: bb=r.fun; bx=np.clip(r.x,0,1)
    if bb<best[0]: best=(bb,types,bx)
    if bb<3.999: print('BELOW 4:',''.join(types),bb,bx,flush=True)
print('best',best, 'time',time.time()-t0)
