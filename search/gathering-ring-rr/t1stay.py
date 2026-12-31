# Longest stay of GATHERRING (gring.py's reading) in task T1, over every start of the class,
# every round-robin order and every adversary choice: rounds from a T1 configuration until the
# first configuration outside T1 (Lemma V.1 says fewer than n epochs).
import itertools, sys
from gring import moves, unsolvable, task
def scan(n, k):
    best = (0, None); seen = set()
    for pos in itertools.combinations_with_replacement(range(n), k):
        cnt = [pos.count(x) for x in range(n)]
        key = min(tuple(cnt[(r + s * i) % n] for i in range(n)) for r in range(n) for s in (1, -1))
        if key in seen or unsolvable(cnt, n, k): continue
        seen.add(key)
        for perm in itertools.permutations(range(k)):
            memo = {}
            def f(state):  # longest number of rounds until leaving T1 (state in T1)
                if state in memo: return memo[state]
                conf, ph = state; j = perm[ph]; b = 0
                for y in moves(frozenset(conf), n, conf[j]):
                    c2 = list(conf); c2[j] = y; s2 = (tuple(c2), (ph + 1) % k)
                    b = max(b, 1 + (f(s2) if task(frozenset(c2), n)[0] == 1 else 0))
                memo[state] = b; return b
            # every reachable state
            st = [(tuple(pos), 0)]; vis = set(st)
            while st:
                s = st.pop(); conf, ph = s
                if len(set(conf)) == 1: continue
                if task(frozenset(conf), n)[0] == 1:
                    r = f(s)
                    if r > best[0]: best = (r, (pos, perm, s))
                j = perm[ph]
                for y in moves(frozenset(conf), n, conf[j]):
                    c2 = list(conf); c2[j] = y; s2 = (tuple(c2), (ph + 1) % k)
                    if s2 not in vis: vis.add(s2); st.append(s2)
    return best
n, k = int(sys.argv[1]), int(sys.argv[2])
r, w = scan(n, k)
print(f"n={n} k={k}: longest stay in T1 {r} rounds = {r / k:.2f} epochs (n = {n})", w[2] if w else "")
