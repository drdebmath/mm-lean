"""Referee end-to-end check of Lemma P / Theorem A's tree T_L (independent of pump.py).
Core C = ball of radius r in Gamma (port = colour), or a random tree with random ports.
A path v_1..v_L hangs at a leaf ell (ell: port 0 to parent, port 1 to v_1; v_i: port 0 back,
port 1 forward; tip: port 0).  Moore robot, start at another leaf w0 (leaves by port 0).
Claim checked: for L0 >= K+2, the runs for L0, L0+Lam, L0+2Lam have the same halting status and
the same sequence of (core node, state) pairs (the 'same order and same states' of Lemma P)."""
import random, sys
from math import gcd
def lcm_upto(K):
    r=1
    for i in range(2,K+1): r=r*i//gcd(r,i)
    return r
def ball(r):
    # nodes as reduced colour words; nbr[v][c] for c in 0..2 if exists
    words=[()]; idx={():0}; nbr=[[None]*3]
    frontier=[()]
    for _ in range(r):
        nf=[]
        for w in frontier:
            for c in range(3):
                if w and w[-1]==c: continue
                u=w+(c,); idx[u]=len(words); words.append(u); nbr.append([None]*3)
                nbr[idx[w]][c]=idx[u]; nbr[idx[u]][c]=idx[w]; nf.append(u)
        frontier=nf
    # convert to port lists: internal node ports = colours; leaf: single port 0
    ports=[]
    for v in range(len(words)):
        ps=[x for x in nbr[v] if x is not None]
        ports.append(list(nbr[v]) if len(ps)==3 else ps)
    leaves=[v for v in range(len(words)) if len(ports[v])==1]
    return ports, leaves
def rand_tree(rng,m):
    adj=[[] for _ in range(m)]
    for v in range(1,m):
        while True:
            u=rng.randrange(v)
            if len(adj[u])<3: break
        adj[u].append(v); adj[v].append(u)
    for a in adj: rng.shuffle(a)
    return adj
def attach(core, ell, L, front):
    """front: True -> v_1 gets port at the end of ell's list; else at the front (port 0)."""
    P=[list(x) for x in core]; m=len(core)
    if front: P[ell]=[m]+P[ell]
    else: P[ell]=P[ell]+[m]
    for i in range(L):
        v=m+i; P.append([ell if i==0 else v-1]+([v+1] if i+1<L else []))
    return P
TIP=[0]
def run(P, m, lam, delta, final, start, cap=10**7):
    v,s,first=start,0,True
    trace=[(v,s)]; seen=set()
    for _ in range(cap):
        if s in final: return True, trace
        if (v,s) in seen: return False, trace
        seen.add((v,s))
        d=len(P[v]); p=0 if first else lam[s]%d; first=False
        w=P[v][p]; e=P[w].index(v); s=delta[(s,e,len(P[w]))]; v=w
        if v<m: trace.append((v,s))
        elif len(P[v])==1: TIP[0]+=1
    raise RuntimeError
def main(trials, seed):
    rng=random.Random(seed); bad=0; halts=0; entered=0; tipruns=0; tiphalt=0
    for t in range(trials):
        K=rng.randrange(1,7); Lam=lcm_upto(K)
        if rng.random()<0.5:
            core,leaves=ball(rng.randrange(1,4)); ell,w0=rng.sample(leaves,2); front=False
        else:
            m=rng.randrange(2,12); core=rand_tree(rng,m)
            c=[v for v in range(m) if len(core[v])<=2]; ell=rng.choice(c)
            w0=rng.randrange(m); front=rng.random()<0.5
        m=len(core)
        lam=[rng.randrange(6) for _ in range(K)]
        delta={(q,i,d):rng.randrange(K) for q in range(K) for d in (1,2,3) for i in range(d)}
        final={q for q in range(1,K) if rng.random()<0.2}
        L0=K+2+rng.randrange(Lam)
        ref=None; TIP[0]=0
        for j in range(3):
            P=attach(core,ell,L0+j*Lam,front)
            h,tr=run(P,m,lam,delta,final,w0)
            if ref is None: ref=(h,tr)
            elif (h,tr)!=ref: bad+=1
        halts+=ref[0]; tipruns+=TIP[0]>0; tiphalt+=(TIP[0]>0 and ref[0])
        # did the run enter the path? (ell followed by ell means a round trip through the path)
        entered+=any(a[0]==ell for a in ref[1])
    print(dict(trials=trials,halting=halts,visited_ell=entered,violations=bad,reached_tip=tipruns,reached_tip_and_halted=tiphalt))
if __name__=='__main__': main(int(sys.argv[1]),int(sys.argv[2]))
