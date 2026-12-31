# exhaustive per-init search on given torus sizes, no verification; reports cap hits
import sys, time, ast
sys.setrecursionlimit(10000)
from search import *
which = sys.argv[1]  # 'part1' or 'all'
cap = int(sys.argv[2]); sizes = ast.literal_eval(sys.argv[3])
shapes=[]
if which=='part1':
    for line in open('nochiral_part1.log'):
        if line.startswith('[('): shapes.append(ast.literal_eval(line[:line.index(']')+1]))
else:
    shapes=init_shapes(int(which))
tori=[Torus(*z) for z in sizes]
t0=time.time()
for sh in shapes:
    S=Search(tori,cap=cap)
    inits=[place(T,sh) for T in tori]
    found=S.run(inits,{},{(i,s) for i,s in enumerate(inits)},[(i,s) for i,s in enumerate(inits)],{})
    print(sh,'nodes',S.nodes,'found',found,'caphits',getattr(S,'caphits',0),'%.1fs'%(time.time()-t0),flush=True)
    if found: print('FOUND',sh,S.sols[0],flush=True)
