"""Extract an explicit fair non-gathering lasso run of Algorithm 5 from alg5_replay's state graph,
and replay it step by step (exact Fractions).  Usage: alg5_lasso.py d0 [PROG]"""
import sys
from fractions import Fraction as Fr
from collections import deque
import alg5_replay as A

def bfs_path(adj, src, ok_node, ok_edge=lambda v, e, w: True):
    prev = {src: None}; dq = deque([src])
    while dq:
        v = dq.popleft()
        if ok_node(v) and v != src or (ok_node(v) and src == v and False): return v, prev
        for e, w in adj[v]:
            if w not in prev and ok_edge(v, e, w):
                prev[w] = (v, e); dq.append(w)
    return None, prev

def path_to(prev, t):
    out = []
    while prev[t] is not None:
        v, e = prev[t]; out.append((e, t)); t = v
    return out[::-1]

def main():
    d0 = Fr(sys.argv[1]); A.PROG = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    n, bad, states, adj, comp = A.check(d0)
    if bad is None: print('no bad cycle'); return
    v0, c = bad
    inC = lambda v, e, w: comp[w] == c
    # prefix
    _, prev = bfs_path(adj, 0, lambda v: v == v0)
    prefix = path_to(prev, v0)
    # cycle: v0 -> (arrive 0) -> (arrive 1) -> v0 inside the SCC
    cyc = []; cur = v0
    for want in (0, 1):
        # find an arrive-want edge inside C reachable from cur
        tgt = None
        prev = {cur: None}; dq = deque([cur]); found = None
        while dq and found is None:
            v = dq.popleft()
            for e, w in adj[v]:
                if comp[w] != c: continue
                if e[0] == 'arrive' and e[1] == want:
                    found = (v, e, w); break
                if w not in prev: prev[w] = (v, e); dq.append(w)
        v, e, w = found
        cyc += path_to(prev, v) + [(e, w)]; cur = w
    _, prev = bfs_path(adj, cur, lambda v: v == v0, inC)
    if cur != v0: cyc += path_to(prev, v0)
    def show(e, t):
        s = states[t]
        print(f'  {str(e):28s} pos=({s[0][0]}, {s[0][1]}) col={s[1]} phase={s[2]}')
    print(f'start d0={d0}: pos=(0,{d0}) both Start, idle')
    print('prefix:'); [show(e, t) for e, t in prefix]
    print('cycle (returns to the same state; contains an arrive of each robot):'); [show(e, t) for e, t in cyc]
    print('non-gathered state on the cycle:', states[v0][0])

main()
