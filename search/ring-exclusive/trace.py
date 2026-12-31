import sys, itertools
from algo5 import rule
def trace(n):
    configs=[frozenset(c) for c in itertools.combinations(range(n),5)]
    rules={S:rule(S,n) for S in configs}
    from collections import deque
    start=[(S,frozenset()) for S in configs]; par={s:None for s in start}; dq=deque(start)
    while dq:
        st=dq.popleft(); S,P=st
        for (x,t) in P:
            if t in S:
                path=[]; 
                while st: path.append(st); st=par[st]
                for s in reversed(path): print(sorted(s[0]), sorted(s[1]), rules[s[0]])
                return
        nxt=[]
        for (x,t) in P: nxt.append(((S-{x})|{t}, frozenset(p for p in P if p[0]!=x)))
        pr={x for x,t in P}
        for x,ts in rules[S].items():
            if x in pr: continue
            for t in ts: nxt.append((S,P|{(x,t)}))
        for s2 in nxt:
            if s2 not in par: par[s2]=st; dq.append(s2)
trace(int(sys.argv[1]))
