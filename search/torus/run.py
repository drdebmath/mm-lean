import sys, time
sys.setrecursionlimit(10000)
from search import *
print('chiral', CHIRAL, 'reps', len(REPS), 'prod', __import__('math').prod(len(CH[r]) for r in REPS))
shapes = init_shapes(int(sys.argv[1]) if len(sys.argv)>1 else 3)
print('shapes', len(shapes))
sizes = [(6,7)]
tori = [Torus(*z) for z in sizes]
ver = [(Torus(C,R), None) for C in range(4,11) for R in range(4,11) if (C,R) not in sizes]
t0=time.time(); total=0
for sh in shapes:
    S = Search(tori, cap=int(sys.argv[2]) if len(sys.argv)>2 else 3000,
               verify=[(T,(lambda T,sh=sh: place(T,sh))) for T,_ in ver])
    inits=[place(T,sh) for T in tori]
    seen={(i,s) for i,s in enumerate(inits)}
    found=S.run(inits,{},seen,[(i,s) for i,s in enumerate(inits)],{})
    total+=S.nodes
    if found:
        print('FOUND', sh, S.sols[0]); 
    print(sh, 'nodes', S.nodes, 'found', found, '%.1fs'%(time.time()-t0), flush=True)
print('total nodes', total)
