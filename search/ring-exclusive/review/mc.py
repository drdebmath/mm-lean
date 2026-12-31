"""Referee's explicit ASYNC model check (CORDA, instantaneous moves) of Crawl-5 on a ring of n nodes.
State = (occupied nodes, pending moves {(u,v)}).  Look: a robot without a pending move snapshots the
current configuration and, if prescribed, records a pending move (one branch per allowed target).
Move: any pending move executes.  Checks: collision (target occupied at move time), deadlock,
no cycle among non-L states, L closed with only the crawl move, crawl explores.
Usage: python mc.py n [n ...]"""
import sys, itertools
from rule import classify, in_L, Flag

def check(n):
    cache = {}
    def presc(pos):
        if pos not in cache:
            cache[pos] = classify(pos, n)
        return cache[pos]
    starts = [frozenset(c) for c in itertools.combinations(range(n), 5)]
    seen = {}
    order = []
    stack = [(s, frozenset()) for s in starts]
    succ = {}
    problems = []
    stale = 0
    while stack:
        st = stack.pop()
        if st in succ: continue
        pos, pend = st
        try:
            name, pr = presc(pos)
        except Flag as e:
            problems.append(("flag", sorted(pos), str(e))); succ[st] = []; continue
        out = []
        if not pr and not pend:
            problems.append(("deadlock", sorted(pos)))
        pending_from = {u for u, v in pend}
        for u, v in pend:
            if v not in pr.get(u, ()): stale += 1
        for u, ts in pr.items():
            if u in pending_from: continue
            for t in ts:
                out.append((pos, pend | {(u, t)}))
        for (u, v) in pend:
            if v in pos:
                problems.append(("collision", sorted(pos), (u, v))); continue
            out.append(((pos - {u}) | {v}, pend - {(u, v)}))
        if in_L(pos, n):
            if name != "L": problems.append(("L-not-crawl", sorted(pos), name))
            for np_, _ in out:
                if not in_L(np_, n): problems.append(("L-not-closed", sorted(pos)))
        succ[st] = out
        for s2 in out:
            if s2 not in succ: stack.append(s2)
        if len(problems) > 20: break
    # cycle detection among non-L states (iterative colouring DFS)
    nonL = [s for s in succ if not in_L(s[0], n)]
    color = {}
    cyc = False
    for s0 in nonL:
        if s0 in color: continue
        color[s0] = 1; it = [(s0, iter(succ[s0]))]
        while it and not cyc:
            s, i = it[-1]
            for t in i:
                if in_L(t[0], n): continue
                c = color.get(t, 0)
                if c == 1: cyc = True; problems.append(("cycle-outside-L", sorted(t[0]))); break
                if c == 0:
                    color[t] = 1; it.append((t, iter(succ.get(t, [])))); break
            else:
                color[s] = 2; it.pop()
        if cyc: break
    # crawl exploration: follow from one L config per shape, track identities
    explore_ok = True
    Lpos = [s[0] for s in succ if in_L(s[0], n)]
    for pos in Lpos[:5]:
        robots = sorted(pos); visited = [{r} for r in robots]
        cur = list(robots)
        for _ in range(5 * n + 5):
            name, pr = presc(frozenset(cur))
            if name != "L" or len(pr) != 1: explore_ok = False; break
            (u, ts), = pr.items(); (v,) = ts
            k = cur.index(u); cur[k] = v; visited[k].add(v)
        if any(len(vs) != n for vs in visited): explore_ok = False
    return len(succ), stale, problems, explore_ok, len(Lpos) > 0

if __name__ == "__main__":
    for a in sys.argv[1:]:
        n = int(a)
        ns, stale, probs, ex, hasL = check(n)
        print(f"n={n}: states={ns} stale-pending={stale} problems={len(probs)} crawl-explores={ex} L-reached={hasL}")
        for p in probs[:5]: print("   ", p)
        sys.stdout.flush()
