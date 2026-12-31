"""Position-only enumeration of periodic gaits of 3 labelled robots (moves in {0,+1}) such
that every single non-move (crash of a mover) leaves the two survivors 'in contact':
  - on adjacent distinct nodes, or
  - on one node, with the crashed robot adjacent (so the survivors' view is asymmetric), or
  - at distance 2 with the crashed robot alone on the middle node.
States: footprints of 3 robots up to translation, connected for phi = 1."""
import itertools
def states():
    out=[]
    for ps in itertools.product(range(3),repeat=3):
        if min(ps)!=0: continue
        occ=sorted(set(ps))
        if occ!=list(range(len(occ))): continue
        out.append(ps)
    return out
def normal(ps):
    m=min(ps); return tuple(p-m for p in ps)
def contact(ps,r):
    s=[i for i in range(3) if i!=r]
    a,b=ps[s[0]],ps[s[1]]
    if abs(a-b)==1: return True
    if a==b: return abs(ps[r]-a)==1
    if abs(a-b)==2:
        mid=(a+b)//2
        return ps[r]==mid
    return False
S=states()
trans={}
for st in S:
    for mv in itertools.product((0,1),repeat=3):
        if not any(mv): continue
        new=tuple(p+d for p,d in zip(st,mv))
        nn=normal(new)
        if nn not in S: continue
        def asym(st,i):
            p=st[i]
            L=frozenset(j for j in range(3) if st[j]==p-1); R=frozenset(j for j in range(3) if st[j]==p+1)
            return L!=R
        if not all(asym(st,i) for i in range(3) if mv[i]): continue
        ok=all(contact(tuple(p+(0 if i==r else d) for i,(p,d) in enumerate(zip(st,mv))),r) for r in range(3) if mv[r])
        if ok:
            trans.setdefault(st,[]).append((mv,nn))
for st in S:
    print(st, trans.get(st,[]))
# find cycles with positive drift (drift = sum moves of robot 0 over the cycle) via DFS up to length 4
cyc=set()
def dfs(path,moves):
    st=path[-1]
    for mv,nn in trans.get(st,[]):
        if nn==path[0]:
            cyc.add((tuple(path),tuple(moves+[mv])))
        elif nn not in path and len(path)<5:
            dfs(path+[nn],moves+[mv])
for st in S: dfs([st],[])
for c in sorted(cyc,key=lambda x:len(x[0])): print(c)
