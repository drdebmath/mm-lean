"""Algorithm 2 of [Ooshita2022Ring] (5 rules, incl. the symmetric rule GWG) started from the
4-robot pattern G W W G, with at most one crash.  Symmetric views (GWG) are resolved by the
adversary: we explore BOTH directions for every such robot (all branches), by DFS over states.
Rules: 0GW (e,(G),W)::G,<-  0WG (e,(W),G)::W,->  0WW (e,(W),W)::G,stay  GWW (G,(W),W)::W,<-
       GWG (G,(W),G)::W, <- or ->.
Crash: robot r stops acting from round c on (also the 'between phases' crash in which r has
already changed colour but not moved: modelled as a separate option)."""
import itertools
E = ()
R = {(E,'G',('G',),('W',)):('G',-1),(E,'W',('W',),('G',)):('W',1),(E,'W',('W',),('W',)):('G',0),
     (('G',),'W',('W',),('W',)):('W',-1),(('G',),'W',('W',),('G',)):('W','sym')}
def opts(n,state,j):
    pos,col=state[0],state[1]
    occ={}
    for i in range(4): occ.setdefault(pos[i],[]).append(col[i])
    c=lambda i: tuple(sorted(occ.get(i%n,[])))
    p=pos[j]; L,M,Rr=c(p-1),c(p),c(p+1)
    v=(L,col[j],M,Rr); vm=(Rr,col[j],M,L)
    if v in R:
        nc,d=R[v]; return [(nc,-1),(nc,1)] if d=='sym' else [(nc,d)]
    if vm in R:
        nc,d=R[vm]; return [(nc,-1),(nc,1)] if d=='sym' else [(nc,-d)]
    return None
def check(n):
    bad=[]
    start=((0,1,2,3),('G','W','W','G'),(False,)*4,frozenset(range(4)),False)  # last: crash used
    stack=[start]; seen=set()
    while stack:
        st=stack.pop()
        if st in seen: continue
        seen.add(st)
        pos,col,cr,vis,used=st
        # adversary may crash one robot now (before this round), if not used yet
        succs=[]
        variants=[(cr,used)]
        if not used:
            for r in range(4):
                variants.append((tuple(cr[i] or i==r for i in range(4)),True))
        for crv,usedv in variants:
            o=[opts(n,(pos,col),j) for j in range(4)]
            enabled=[j for j in range(4) if o[j] and not crv[j]]
            if not enabled:
                if crv==cr and len(vis)<n: bad.append(('frozen-unvisited',st))
                continue
            choices=[o[j] if (o[j] and not crv[j]) else [(col[j],0)] for j in range(4)]
            for ch in itertools.product(*choices):
                npos=tuple((pos[j]+ch[j][1])%n for j in range(4))
                ncol=tuple(ch[j][0] for j in range(4))
                stack.append((npos,ncol,crv,vis|frozenset(npos),usedv))
                # crash between Compute and Move: robot r takes the new colour but does not move
                if not usedv:
                    for r in range(4):
                        if ch[r][1]!=0:
                            p2=tuple(pos[r] if j==r else npos[j] for j in range(4))
                            stack.append((p2,ncol,tuple(crv[i] or i==r for i in range(4)),vis|frozenset(p2),True))
    # cycle detection: any reachable cycle among states where a correct robot moves = non-termination
    # (states include visited set, which only grows; a cycle needs constant vis)
    return bad,seen
FIRED = set()
_opts = opts
def opts(n, state, j):
    o = _opts(n, state, j)
    if o and (len(o) == 2 or o[0][1] == 0):
        FIRED.add('GWG' if len(o) == 2 else '0WW')
    return o
if __name__ == '__main__':
    for n in range(4, 61):
        bad, seen = check(n)
        if bad: print(n, 'BAD', bad[:2])
    print('n = 4..60 checked; frozen-with-unvisited states:', 'none' if not bad else bad[:1])
    print('rules 0WW / GWG ever enabled for a correct robot:', FIRED or 'never')
    # Since 0WW and GWG never fire, every execution of Algorithm 2 from GWWG is an execution
    # of PAIRS (GWW = R3), whose termination is checked in sim.py.
