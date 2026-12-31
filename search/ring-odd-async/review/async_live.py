"""Referee: ASYNC fair-livelock search (labelled robots, pending moves),
independent of mc.c.  Prints the number of reachable states and one fair
non-terminating SCC (if any), with a short cycle through it."""
import sys, itertools
from check import dec, terminal

def succ(n, s, v):
    p, pe = s
    out = []
    for i in range(4):
        if pe[i]:
            q = list(p); q[i] = (p[i] + pe[i]) % n
            pe2 = list(pe); pe2[i] = 0
            out.append(((tuple(q), tuple(pe2)), 1 << i))
        else:
            d = dec(n, p, i, v)
            if d == 0:
                out.append((s, 1 << i))
            else:
                pe2 = list(pe); pe2[i] = d
                out.append(((p, tuple(pe2)), 0))
    return out

def run(n, v="fixed"):
    starts = [(p, (0,0,0,0)) for p in itertools.permutations(range(n), 4)]
    reach = set(starts); st = list(starts)
    while st:
        s = st.pop()
        for t, m in succ(n, s, v):
            if t not in reach:
                reach.add(t); st.append(t)
    adj = {s: succ(n, s, v) for s in reach}
    index, low, onst, stk, comp = {}, {}, set(), [], {}
    cnt = 0; nc = 0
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
    labs = {}; members = {}
    for s in reach:
        p, pe = s
        if not any(pe) and terminal(n, p, v): continue
        members.setdefault(comp[s], []).append(s)
        for t, m in adj[s]:
            if comp[t] == comp[s]: labs[comp[s]] = labs.get(comp[s], 0) | m
    bad = [c for c, l in labs.items() if l == 15]
    print(f"n={n} {v}: ASYNC reachable={len(reach)} fair-livelock SCCs={len(bad)}")
    if bad:
        c = min(bad, key=lambda c: len(members[c]))
        ms = members[c]
        print("  smallest fair SCC size", len(ms), "positions:", sorted(set(tuple(sorted(s[0])) for s in ms))[:12])

for n in map(int, sys.argv[1:]):
    run(n)
