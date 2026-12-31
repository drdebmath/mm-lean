import numpy as np, itertools, random, sys
from scipy.optimize import minimize

EPS=1e-9
def build(types, params, gaps):
    # types: list of 'X','Y','L','R'; params: depth for L/R (ignored for X/Y); gaps: gap after each excursion
    exc=[]; t=0.0
    for ty,h,g in zip(types,params,gaps):
        dur = 1.0 if ty in 'XY' else 2*h
        exc.append((ty,t,h)); t += dur + g
    return exc, t

def visits(exc, b):
    out=[]
    for idx,(ty,s,h) in enumerate(exc):
        if ty=='X': out.append((s+b,s+b,idx))
        elif ty=='Y': out.append((s+1-b,s+1-b,idx))
        elif ty=='L':
            if b<=h+1e-15: out.append((s+b,s+2*h-b,idx))
        elif ty=='R':
            if b>=1-h-1e-15: out.append((s+1-b,s+2*h-(1-b),idx))
    return out

def maxchain(exc, P, K, bs):
    worst=-1; arg=None
    for b in bs:
        v=visits(exc,b)
        if len(v)==0: return 1e9,(b,None)
        n=len(v)
        reps=K//n+3
        allv=[]
        for r in range(reps):
            for (f,l,idx) in v: allv.append((f+r*P,l+r*P,idx))
        allv.sort()
        for i in range(n):
            c=allv[i+K][0]-allv[i][1]
            if c>worst: worst=c; arg=(b,i)
    return worst,arg

def evalpts(types, params):
    pts={0.0,1.0,0.5}
    for ty,h in zip(types,params):
        if ty=='L':
            pts.add(min(max(h,0),1)); pts.add(min(h+EPS,1))
        if ty=='R':
            pts.add(max(1-h,0)); pts.add(max(1-h-EPS,0))
    pts |= set(np.linspace(0,1,41))
    return sorted(p for p in pts if 0<=p<=1)

def objective(types, x, K):
    nb = sum(1 for t in types if t in 'LR')
    hs = list(np.clip(x[:nb],0,1)); gs=list(np.abs(x[nb:]))
    params=[]; it=iter(hs)
    for t in types: params.append(next(it) if t in 'LR' else 0.0)
    exc,P=build(types,params,gs)
    bs=evalpts(types,params)
    return maxchain(exc,P,K,bs)[0]

if __name__=='__main__':
    K=3
    # sanity: pure crossings
    print(objective(['X','Y'],np.array([0.0,0.0]),K))
    print(objective(['X','Y','L','R'],np.array([0.5,0.5,0,0,0,0]),K))
    print(objective(['X','L','Y','R'],np.array([0.1,0.1,0,0,0,0]),K))
