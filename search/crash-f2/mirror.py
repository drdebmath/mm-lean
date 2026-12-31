"""Necessary condition for a caterpillar colour schedule: no first-abnormal configuration
(after one crash) is the mirror image (crash marks included) of another one, or of itself
with a crashed robot not on the mirror axis.  Robots act mirror-equivariantly, so two
mirror-image situations evolve as mirror images, and their survivors cannot both go forward."""
import itertools
def situations(c):
    (b0,m0,f0),(b1,m1,f1),(b2,m2,f2) = c
    S = []
    # (list of (pos, colour, crashed)), forward = +
    S.append([(0,b0,1),(1,m1,0),(1,f1,0)])           # P0 back crash
    S.append([(0,b1,0),(0,m0,1),(1,f1,0)])           # P0 mid crash a
    S.append([(0,b1,0),(0,m1,1),(1,f1,0)])           # P0 mid crash b
    S.append([(0,b1,0),(1,m1,0),(1,f0,1)])           # P0 front crash
    S.append([(0,b1,1),(1,m2,0),(2,f2,0)])           # P1 back crash
    S.append([(0,b2,0),(1,m1,1),(2,f2,0)])           # P1 mid crash
    S.append([(0,b2,0),(1,m2,0),(1,f1,1)])           # P1 front crash a
    S.append([(0,b2,0),(1,m2,0),(1,f2,1)])           # P1 front crash b
    S.append([(0,b2,1),(1,m0,0),(2,f0,0)])           # P2 back crash a
    S.append([(0,b0,1),(1,m0,0),(2,f0,0)])           # P2 back crash b
    S.append([(1,b0,0),(1,m2,1),(2,f0,0)])           # P2 mid crash
    S.append([(1,b0,0),(1,m0,0),(2,f2,1)])           # P2 front crash
    return S
def key(s):
    m=min(p for p,_,_ in s); return tuple(sorted((p-m,c,d) for p,c,d in s))
def mirror(s):
    M=max(p for p,_,_ in s); return key([(M-p,c,d) for p,c,d in s])
def conflicts(c):
    S=situations(c); ks=[key(s) for s in S]; ms=[mirror(s) for s in S]
    bad=[]
    for i in range(len(S)):
        for j in range(len(S)):
            if ms[i]==ks[j]: bad.append((i,j))
    return bad
if __name__=='__main__':
    import team3
    perms=list(itertools.permutations(range(3)))
    for c1 in perms:
        for c2 in perms:
            c=((0,1,2),c1,c2)
            pairs=[(e,o) for e,o in itertools.permutations(range(3),2) if team3.build(c[0],c1,c2,e,o) is not None]
            if not pairs: continue
            bad=conflicts(c)
            print(c, 'pairs',pairs, 'mirror-conflicts', bad)

def appear(s):
    m=min(p for p,_,_ in s); a=tuple(sorted((p-m,c) for p,c,_ in s))
    M=max(p for p,_,_ in s)-m; b=tuple(sorted((M-(p-m),c) for p,c,_ in s))
    return min(a,b)
def normals(c):
    (b0,m0,f0),(b1,m1,f1),(b2,m2,f2)=c
    return [[(0,b0,0),(0,m0,0),(1,f0,0)],[(0,b1,0),(1,m1,0),(1,f1,0)],[(0,b2,0),(1,m2,0),(2,f2,0)]]
def good(c):
    if conflicts(c): return False
    N=set(appear(s) for s in normals(c))
    return all(appear(s) not in N for s in situations(c))
