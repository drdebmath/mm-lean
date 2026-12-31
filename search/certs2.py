import itertools, collections, pickle, sys
from certs import VIEWS, find_lasso, used_views, view
FAR=100
def opts(v): return ['S','M'] if v[1]==v[2] else ['S','A','B']
def patterns():
    R=range(-3,4); P=[]
    for a in R:
        for b in R: P.append((0,a,b))
    for k1 in R:
        for k3 in R:
            if abs(k1+k3)>=4: P.append((0,k1,k1+k3))
    for k2 in R:
        for k3 in R:
            if abs(k2-k3)>=4: P.append((0,k2-k3,k2))
    for k in R: P += [(0,k,FAR),(0,FAR,k),(0,FAR,FAR+k)]
    P.append((0,FAR,2*FAR))
    assert len(P)==len(set(P)); return P
def build(p, pi):
    L=find_lasso(pi,p)
    if L is not None: return ('leaf',L)
    best=None
    for v in VIEWS:
        if v in pi: continue
        kids={d: build_greedy(p,{**pi,v:d}) for d in opts(v)}
        sz=sum(leaves(k) for k in kids.values())
        if best is None or sz<best[0]: best=(sz,('node',v,kids))
    return best[1]
def build_greedy(p,pi):
    # one-level greedy: choose a view used by some full-table lasso? simpler: recursive with memo
    key=(p,tuple(sorted(pi.items())))
    if key in MEMO: return MEMO[key]
    r=build(p,pi); MEMO[key]=r; return r
MEMO={}
def leaves(t): return 1 if t[0]=='leaf' else sum(leaves(c) for c in t[2].values())
if __name__=='__main__':
    P=patterns(); print(len(P))
    trees={}; tot=0
    for p in P:
        t=build_greedy(p,{}); trees[p]=t; tot+=leaves(t)
    print('leaves',tot)
    pickle.dump(trees,open('trees2.pkl','wb'))
