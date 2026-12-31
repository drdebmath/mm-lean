"""Referee spot checks: triangular 9-ring, hexagonal rings r=1..4, residue at n=9."""
from reenum import *
def ring(r):
    out=[]; v=(r,0)
    for d in [(-1,1),(-1,0),(0,-1),(1,-1),(1,0),(0,1)]:
        for _ in range(r): out.append(v); v=(v[0]+d[0],v[1]+d[1])
    return canon(out)
for r in range(1,5):
    S=ring(r); print('hex ring r=%d n=%d holes=%d'%(r,len(S),holes(S)),[classify(S,j,c) for j,c in syms(S)])
T=canon([(x,y) for x in range(4) for y in range(4) if x+y<=3 and (x,y)!=(1,1)])
print('tri ring n=9 holes',holes(T),[classify(T,j,c) for j,c in syms(T)])
for n,l in gen(9):
    if n==9:
        for S in l:
            sy=syms(S)
            if sy and holes(S)>0:
                print(S,[classify(S,j,c) for j,c in sy], 'tri' if S==T else '')
