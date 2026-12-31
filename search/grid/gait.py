"""Search for interior gaits: deterministic periodic motion of k robots with net translation (no walls)."""
import sys, itertools
from core import *
K=int(sys.argv[1]); C=int(sys.argv[2]); MAXP=int(sys.argv[3])
def norm(conf):
    r0=min(x[0] for x in conf); c0=min(x[1] for x in conf)
    return tuple(sorted((r-r0,c-c0,k) for r,c,k in conf)), (r0,c0)
def step_options(conf, table):
    """returns list of (newconf, newtable) for all lazy assignments (deterministic moves only)"""
    M=occ(conf)
    infos=[]
    for (r,c,k) in conf:
        v,fr=canon(M,(r,c),k,None)
        infos.append((v,fr))
    results=[]
    def rec(i,table,acc):
        if i==len(conf):
            results.append((tuple(acc),table)); return
        r,c,k=conf[i]; v,fr=infos[i]
        if v in table: choices=[table[v]]
        else: choices=[(nk,d) for nk in range(C) for d in allowed_dirs(fr)]
        for (nk,d) in choices:
            e=fr[0](OFF[d])
            t=table if v in table else {**table, v:(nk,d)}
            rec(i+1,t,acc+[(r+e[0],c+e[1],nk)])
    rec(0,table,[])
    return results
found=0
def symmetric(n):
    for g in G[1:]:
        m,_=norm(tuple((*g((r,c)),k) for r,c,k in n))
        if m==n: return True
    return False
def dfs(conf, table, hist, pos):
    global found
    n,off=norm(conf)
    if n in hist:
        j,o=hist[n]
        disp=(off[0]-o[0],off[1]-o[1])
        if disp!=(0,0):
            found+=1
            if found<=5:
                print('GAIT period',len(hist)-j,'disp',disp)
                for x in list(hist)[j:]: print('  ',x)
            return True
        return False
    if len(hist)>=MAXP: return False
    if symmetric(n): return False
    hist=dict(hist); hist[n]=(len(hist),off)
    for nc,t in step_options(conf,table):
        if dfs(tuple(sorted(nc)),t,hist,pos): return True
    return False
# start configs: 3 robots within a 2x3 box, connected-ish
cells=[(r,c) for r in range(2) for c in range(3)]
seen=set();cnt=0
for ps in itertools.combinations_with_replacement(cells,K):
    for cols in itertools.product(range(C),repeat=K):
        conf=tuple(sorted((p[0],p[1],k) for p,k in zip(ps,cols)))
        n,_=norm(conf)
        if n in seen: continue
        seen.add(n)
        if dfs(n,{},{},None):
            cnt+=1
            if cnt>=3: sys.exit()
print('done, found',found)
