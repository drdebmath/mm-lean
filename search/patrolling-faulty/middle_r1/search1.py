import numpy as np, itertools, random, time
from scipy.optimize import minimize
from sched import objective
random.seed(1); np.random.seed(1)
K=3
def seqs(nrt, maxb):
    base=[]
    for i in range(nrt): base += ['X','Y']
    slots=len(base)  # slot after each crossing
    res=set()
    def rec(slot, cur, nb):
        if slot==slots:
            res.add(tuple(cur)); return
        # choose a sequence of bounces (0..maxb-nb) in this slot
        for k in range(0, maxb-nb+1):
            for combo in itertools.product('LR', repeat=k):
                rec(slot+1, cur+[base[slot]]+list(combo), nb+k)
    rec(0,[],0)
    return sorted(res, key=len)
t0=time.time()
best_overall=(1e9,None)
for nrt,maxb in [(1,3),(2,3)]:
    for types in seqs(nrt,maxb):
        nb=sum(1 for t in types if t in 'LR')
        nvar=nb+len(types)
        best=(1e9,None)
        for trial in range(6):
            x0=np.concatenate([np.random.rand(nb)*0.6, np.random.rand(len(types))*0.05])
            r=minimize(lambda x: objective(list(types),x,K), x0, method='Nelder-Mead', options={'maxiter':600,'xatol':1e-6,'fatol':1e-7})
            if r.fun<best[0]: best=(r.fun,r.x)
        if best[0]<4.0-1e-6 or best[0]<best_overall[0]:
            print(''.join(types), round(best[0],5), np.round(best[1],3), flush=True)
        if best[0]<best_overall[0]: best_overall=(best[0],types)
    print('elapsed',time.time()-t0, flush=True)
print('best overall', best_overall)
