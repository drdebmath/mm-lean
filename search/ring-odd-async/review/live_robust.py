"""Referee: does an ASYNC fair livelock exist using only configurations the
paper specifies (at most one tower, of exactly two robots)?  n from argv."""
import sys, itertools
import async_live as A
from check import terminal
n = int(sys.argv[1]); v = 'fixed'
weird = lambda s: len(set(s[0])) < 3
starts = [(p, (0,0,0,0)) for p in itertools.permutations(range(n), 4)]
reach = set(starts); st = list(starts)
while st:
    s = st.pop()
    for t, m in A.succ(n, s, v):
        if t not in reach and not weird(t): reach.add(t); st.append(t)
adj = {s: A.succ(n, s, v) for s in reach}
adj = {s: [(t, m) for t, m in l if t in reach] for s, l in adj.items()}
index, low, onst, stk, comp = {}, {}, set(), [], {}; cnt = 0; nc = 0
for r in reach:
    if r in index: continue
    work = [(r, 0)]; index[r] = low[r] = cnt; cnt += 1; stk.append(r); onst.add(r)
    while work:
        x, k = work[-1]
        if k < len(adj[x]):
            work[-1] = (x, k+1); w = adj[x][k][0]
            if w not in index:
                index[w] = low[w] = cnt; cnt += 1; stk.append(w); onst.add(w); work.append((w, 0))
            elif w in onst: low[x] = min(low[x], index[w])
        else:
            work.pop()
            if work: u = work[-1][0]; low[u] = min(low[u], low[x])
            if low[x] == index[x]:
                while True:
                    y = stk.pop(); onst.discard(y); comp[y] = nc
                    if y == x: break
                nc += 1
labs = {}
for s in reach:
    if not any(s[1]) and terminal(n, s[0], v): continue
    for t, m in adj[s]:
        if comp[t] == comp[s]: labs[comp[s]] = labs.get(comp[s], 0) | m
print(f"n={n}: states={len(reach)} fair SCCs avoiding unspecified configurations:",
      sum(1 for l in labs.values() if l == 15))
