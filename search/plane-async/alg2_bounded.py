"""Exhaustive check of Algorithm 2 (alg2_replay, our FCOM model: no termination) against a
K-bounded adversary: a robot may complete at most K cycles while the other completes none (this
makes the state graph finite; every fair run of a K-bounded adversary is a fair run of ours).
Usage: alg2_bounded.py K PROG"""
import sys
from fractions import Fraction as Fr
import alg2_replay as B, alg5_replay as A

def check(d0, sc, K):
    s0 = (((Fr(0), d0), ('Test', 'Test'), (('idle',), ('idle',)), (False, False)), (0, 0))
    idx = {s0: 0}; states = [s0]; adj = []; i = 0
    while i < len(states):
        st, cnt = states[i]; es = []
        for e, t in B.succ(st, sc):
            c2 = cnt
            if e[0] == 'arrive':
                k = e[1]; c2 = tuple((cnt[k] + 1 if m == k else 0) for m in (0, 1))
                if c2[k] > K: continue
            u = (t, c2)
            if u not in idx: idx[u] = len(states); states.append(u)
            es.append((e, idx[u]))
        adj.append(es); i += 1
        if len(states) > B.CAP: return 'CAP'
    comp = A.tarjan(len(states), adj)
    arr = {}
    for v, es in enumerate(adj):
        for e, w in es:
            if comp[w] == comp[v] and e[0] == 'arrive': arr.setdefault(comp[v], set()).add(e[1])
    for v, (s, _) in enumerate(states):
        if arr.get(comp[v]) == {0, 1} and s[0][0] != s[0][1]:
            return f'FAIR NON-GATHERING CYCLE through {s}'
    return f'{len(states)} states, OK'

if __name__ == '__main__':
    K = int(sys.argv[1]); B.PROG = int(sys.argv[2]); B.TERM = False; B.CAP = 300000
    ds = [Fr(1, 2), Fr(1), Fr(3), Fr(5, 7), Fr(5, 2), Fr(2)]
    scs = [Fr(1), Fr(3, 2), Fr(2), Fr(1, 3), Fr(3, 4)]
    bad = 0; n = 0; cap = 0
    for d in ds:
        for a in scs:
            for b in scs:
                r = check(d, (a, b), K); n += 1
                if r == 'CAP': cap += 1
                elif 'OK' not in r:
                    bad += 1
                    if bad <= 3: print(d, a, b, r[:240])
    print(f'K={K} PROG={B.PROG}: {n} instances, {bad} failures, {cap} capped')
