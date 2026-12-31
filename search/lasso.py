import itertools, collections
from ring3 import ALGOS
from confine import view_moves
def steps(alg, s, init, C=1):
    opts=[view_moves(alg,s,r) for r in range(3)]
    en=[r for r in range(3) if opts[r]!=[s[r]]]
    for m in range(1,len(en)+1):
        for S in itertools.combinations(en,m):
            for ds in itertools.product(*[opts[r] for r in S]):
                t=list(s)
                for r,d in zip(S,ds): t[r]=d
                t=tuple(t)
                if all(abs(t[i]-init[i])<=C for i in range(3)): yield frozenset(S),t
def disabled(alg,s): return {r for r in range(3) if view_moves(alg,s,r)==[s[r]]}
def short_cycle(alg, init):
    # BFS over (state, satisfied-set) from (init, disabled(init)) looking to return to init with all satisfied
    start=(init, frozenset(disabled(alg,init)))
    q=collections.deque([(start,[])]); seen={start}
    while q:
        (s,sat),path=q.popleft()
        for S,t in steps(alg,s,init):
            ns=frozenset(sat|S|disabled(alg,t))
            if t==init and ns=={0,1,2}: return path+[(S,t)]
            if (t,ns) not in seen and len(path)<12: seen.add((t,ns)); q.append(((t,ns),path+[(S,t)]))
    return None
G=4
cnt=collections.Counter(); nocyc=0
for i,alg in enumerate(ALGOS):
    for g1 in range(G+1):
        for g2 in range(G+1):
            init=(0,g1,g1+g2)
            if disabled(alg,init)=={0,1,2}: cnt['frozen']+=1; continue
            c=short_cycle(alg,init)
            if c is None: nocyc+=1
            else: cnt[len(c)]+=1
print(cnt, 'no cycle through init:', nocyc)
