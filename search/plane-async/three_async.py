# Event-level ASYNC search for the library's three-colour program (ThreeColourWitness.threeColourRule).
# Rigid arrivals plus optional half-way progress; looks for a stuck idle configuration that is not gathered.
from fractions import Fraction as Fr
import sys, itertools
A,B,C=0,1,2
def centre(pts):
    pts=list(pts); n=len(pts)
    return (sum(p[0] for p in pts)/n, sum(p[1] for p in pts)/n)
def rule(own, owncol, others):  # others: list of (pos,col) of the other robots
    pts=lambda c: {p for p,cc in others if cc==c}
    a,b,c=pts(A),pts(B),pts(C)
    if c: return (C,own) if owncol==C else (owncol,centre(c))
    if not b: return (B,own)
    if not a:
        seen={own}|{p for p,_ in others}
        return (A,centre(seen))
    if owncol==B: return (B,own)
    if owncol==A:
        return (C,own) if own==centre(b) else (A,centre(b))
    return (owncol,own)
def view(st,i):
    pos,col,ph=st
    return [(pos[j],col[j]) for j in range(3) if j!=i]
def step(st,e):
    pos,col,ph=st; pos=list(pos); col=list(col); ph=list(ph)
    kind,i=e
    if kind=='look' and ph[i][0]=='idle': ph[i]=('looked',pos[i],col[i],tuple(view(st,i)))
    elif kind=='compute' and ph[i][0]=='looked':
        _,own,oc,oth=ph[i]; nc,d=rule(own,oc,list(oth)); col[i]=nc; ph[i]=('moving',d)
    elif kind=='half' and ph[i][0]=='moving':
        d=ph[i][1]; pos[i]=((pos[i][0]+d[0])/2,(pos[i][1]+d[1])/2)
    elif kind=='arrive' and ph[i][0]=='moving': pos[i]=ph[i][1]; ph[i]=('idle',)
    else: return None
    return (tuple(pos),tuple(col),tuple(ph))
def stuck(st):
    pos,col,ph=st
    if any(p[0]!='idle' for p in ph): return False
    for i in range(3):
        nc,d=rule(pos[i],col[i],view(st,i))
        if nc!=col[i] or d!=pos[i]: return False
    return True
def gathered(st): return len(set(st[0]))==1
EV=[(k,i) for k in ('look','compute','arrive','half') for i in range(3)]
starts=[((Fr(0),Fr(0)),(Fr(4),Fr(0)),(Fr(1),Fr(3))), ((Fr(0),Fr(0)),(Fr(2),Fr(0)),(Fr(4),Fr(0))),
        ((Fr(0),Fr(0)),(Fr(6),Fr(0)),(Fr(3),Fr(1)))]
found=None; seen=set(); cnt=0
def dfs(st,depth,path):
    global found,cnt
    if found: return
    if st in seen: return
    seen.add(st); cnt+=1
    if stuck(st) and not gathered(st): found=(st,path); return
    if depth==0: return
    for e in EV:
        s2=step(st,e)
        if s2 is not None: dfs(s2,depth-1,path+[e])
D=int(sys.argv[1]) if len(sys.argv)>1 else 14
for s in starts:
    seen.clear()
    st=(s,(A,A,A),(('idle',),)*3)
    dfs(st,D,[])
    print('start',s,'states',cnt, 'found' if found else 'none')
    if found:
        print(found[0][0], found[0][1]); print(found[1]); break

# Replay of the run found (also checks that the end state is stuck under every further event).
if __name__=='__main__' and len(sys.argv)>2 and sys.argv[2]=='replay':
    st=(starts[0],(A,A,A),(('idle',),)*3)
    run=[('look',1),('look',2),('compute',1),('look',0),('compute',0),('compute',2),('arrive',0),
         ('look',0),('compute',0),('arrive',0),('arrive',1),('arrive',2)]
    for e in run: st=step(st,e); print(e,[tuple(map(str,p)) for p in st[0]],st[1])
    # every robot's full cycle from the end state changes nothing
    for i in range(3):
        s2=step(step(step(st,('look',i)),('compute',i)),('arrive',i)); assert s2==st
    print('stuck:',stuck(st),'gathered:',gathered(st))
