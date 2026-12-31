import sys, time, ast
sys.setrecursionlimit(10000)
from search import *
shapes = init_shapes(3)
def swapkey(sh):
    return tuple(sorted((x,y,3-c) for x,y,c in sh))
done=set()
for line in open('nochiral_part1.log'):
    if line.startswith('[('):
        done.add(tuple(map(tuple,ast.literal_eval(line[:line.index(']')+1]))))
keys=set(); todo=[]
for sh in shapes:
    k=tuple(map(tuple,sh))
    if k in keys: continue
    keys.add(k)
    # canonical swap class: skip if colour-swapped version already taken
    sw = tuple(map(tuple, init_shapes.__globals__['init_shapes'] and sh))
    todo.append(sh)
# colour-swap dedup via normal form
from search import G
def norm(sh):
    best=None
    for g in G:
        k,r=g; pts=[]
        for x,y,c in sh:
            X,Y=(x,-y) if r else (x,y)
            for _ in range(k): X,Y=-Y,X
            pts.append((X,Y,c))
        mx=min(p[0] for p in pts); my=min(p[1] for p in pts)
        key=tuple(sorted((X-mx,Y-my,c) for X,Y,c in pts))
        best=key if best is None or key<best else best
    return best
cls={}
for sh in shapes:
    a=norm(sh); b=norm([(x,y,3-c) for x,y,c in sh])
    cls.setdefault(min(a,b),[]).append(tuple(map(tuple,sh)))
print('classes',len(cls))
sizes=[(6,7)]
tori=[Torus(*z) for z in sizes]
ver=[Torus(C,R) for C in range(4,11) for R in range(4,11) if (C,R) not in sizes]
t0=time.time()
for rep,members in cls.items():
    if any(m in done for m in members):
        print('skip(done)', rep); continue
    sh=list(rep)
    S=Search(tori,cap=3000,verify=[(T,(lambda T,sh=sh: place(T,sh))) for T in ver])
    inits=[place(T,sh) for T in tori]
    found=S.run(inits,{},{(i,s) for i,s in enumerate(inits)},[(i,s) for i,s in enumerate(inits)],{})
    print(sh,'nodes',S.nodes,'found',found,'vfail',getattr(S,'vfail',0),'%.1fs'%(time.time()-t0),flush=True)
    if found: print('FOUND',sh,S.sols[0],flush=True)
