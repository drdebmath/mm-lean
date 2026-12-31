"""Referee checks for proof/ring-odd-four-async.md.

1. Equivariance of the referee's decision function (rotation + reflection).
2. Agreement with the report's tables (search/ring-odd-async/tables/*) on
   every multiset of 4 positions.
3. SSYNC exhaustive check (labelled robots, no reduction): exploration via a
   (positions, visited-set) search, and fair-livelock via SCCs.
4. ASYNC: replay of the Theorem 1 execution for n = 13, 15 (and 17..25),
   asserting every Look and the final state; and an exhaustive ASYNC
   exploration search for n = 9, 11.

Usage: python3 check.py [ssync|replay|tables|async|equi] ...
"""
import sys
import itertools
from collections import deque
sys.setrecursionlimit(10000)
import indep
from indep import decide, occ_of

H = {}


def dec(n, pos, i, variant):
    key = (n, tuple(sorted(pos)), pos[i], variant)
    if key not in H:
        H[key] = decide(occ_of(n, pos), pos[i], variant)
    return H[key]


def equi(n, variant):
    bad = 0
    for c in itertools.combinations_with_replacement(range(n), 4):
        o = occ_of(n, c)
        for p in set(c):
            d = decide(o, p, variant)
            for r in range(n):
                for refl in (1, -1):
                    f = lambda x: (refl * x + r) % n
                    o2 = [0] * n
                    for x in c:
                        o2[f(x)] += 1
                    d2 = decide(o2, f(p), variant)
                    if d2 != refl * d:
                        bad += 1
    return bad


def tables(n, variant):
    path = f"../tables/paper-{variant}-{n}.txt"
    diff = []
    with open(path) as fh:
        assert int(fh.readline()) == n
        for line in fh:
            v = list(map(int, line.split()))
            ps, ds = v[:4], v[4:]
            o = occ_of(n, ps)
            for p, d in zip(ps, ds):
                mine = decide(o, p, variant)
                theirs = {0: 0, 1: 1, 2: -1}[d]
                if mine != theirs:
                    diff.append((tuple(ps), p, mine, theirs))
    return diff


def terminal(n, pos, variant):
    return all(dec(n, pos, i, variant) == 0 for i in range(4))


def ssync_succ(n, pos, variant):
    ds = [dec(n, pos, i, variant) for i in range(4)]
    for m in range(1, 16):
        new = list(pos)
        for i in range(4):
            if m >> i & 1:
                new[i] = (pos[i] + ds[i]) % n
        yield tuple(new), m


def ssync(n, variant):
    starts = [p for p in itertools.permutations(range(n), 4)]
    # exploration: BFS on (pos, visited mask)
    full = (1 << n) - 1
    seen = set()
    dq = deque()
    for p in starts:
        mk = 0
        for x in p:
            mk |= 1 << x
        st = (p, mk)
        seen.add(st)
        dq.append(st)
    expl_bad = None
    while dq:
        p, mk = dq.popleft()
        if terminal(n, p, variant):
            if mk != full and expl_bad is None:
                expl_bad = (p, bin(mk))
            continue
        for q, m in ssync_succ(n, p, variant):
            mk2 = mk
            for x in q:
                mk2 |= 1 << x
            st = (q, mk2)
            if st not in seen:
                seen.add(st)
                dq.append(st)
    # liveness: SCCs of reachable position graph (iterative Tarjan)
    reach = set(starts)
    stack = list(starts)
    while stack:
        p = stack.pop()
        for q, m in ssync_succ(n, p, variant):
            if q not in reach:
                reach.add(q)
                stack.append(q)
    adj = {p: list(ssync_succ(n, p, variant)) for p in reach}
    index, low, onst, st, comp = {}, {}, set(), [], {}
    cnt = [0]
    ncomp = [0]
    for root in reach:
        if root in index:
            continue
        work = [(root, 0)]
        index[root] = low[root] = cnt[0]; cnt[0] += 1; st.append(root); onst.add(root)
        while work:
            v, k = work[-1]
            if k < len(adj[v]):
                work[-1] = (v, k + 1)
                w = adj[v][k][0]
                if w not in index:
                    index[w] = low[w] = cnt[0]; cnt[0] += 1; st.append(w); onst.add(w)
                    work.append((w, 0))
                elif w in onst:
                    low[v] = min(low[v], index[w])
            else:
                work.pop()
                if work:
                    u = work[-1][0]
                    low[u] = min(low[u], low[v])
                if low[v] == index[v]:
                    while True:
                        y = st.pop(); onst.discard(y); comp[y] = ncomp[0]
                        if y == v:
                            break
                    ncomp[0] += 1
    labs = {}
    for p in reach:
        if terminal(n, p, variant):
            continue
        for q, m in adj[p]:
            if comp[q] == comp[p]:
                labs[comp[p]] = labs.get(comp[p], 0) | m
    livelock = [c for c, l in labs.items() if l == 15]
    return len(reach), expl_bad, len(livelock)


# ---------------- ASYNC ----------------
def async_replay(n, variant="fixed"):
    """Theorem 1 execution. Robots labelled by initial node 1,4,5,8."""
    pos = {"r1": 1, "r4": 4, "r5": 5, "r8": 8}
    pend = {}
    visited = set(pos.values())
    log = []

    def cur():
        return [pos[k] for k in sorted(pos)]

    def look(r, expect):
        ps = cur()
        d = decide(occ_of(n, ps), pos[r], variant)
        assert d == expect, (n, r, ps, d, expect)
        if d:
            pend[r] = d
        log.append(f"Look {r}@{pos[r]} in {sorted(ps)} -> {d:+d}")

    def move(r):
        d = pend.pop(r)
        ps = cur()
        nowd = decide(occ_of(n, ps), pos[r], variant)
        pos[r] = (pos[r] + d) % n
        visited.add(pos[r])
        log.append(f"Move {r} -> {pos[r]} (now prescribed {nowd:+d}{', STALE' if nowd != d else ''})")

    look("r4", -1); look("r5", +1)          # C0
    move("r4")                              # C1 = {1,3,5,8}
    look("r1", +1)
    move("r5")                              # C2 = {1,3,6,8}
    look("r4", -1)                          # robot now on 3
    move("r1")                              # C3 = {2,3,6,8}
    move("r4")                              # C4 = tower 2, singles 6, 8
    look("r5", +1)                          # robot on 6
    move("r5")                              # C5 = tower 2, singles 7, 8
    ps = cur()
    # final: no pending and every robot stays
    assert not pend
    assert all(decide(occ_of(n, ps), x, variant) == 0 for x in ps), ps
    # also check that in C4 the robot on 8 could act after (it stays in C5)
    return sorted(ps), sorted(visited), log


def async_explore(n, variant="fixed", avoid=0):
    """ASYNC: is a terminal state (no pending, all stay) reachable while node
    `avoid` is never occupied?  Returns a witness or None."""
    starts = [p for p in itertools.permutations([x for x in range(n) if x != avoid], 4)]
    seen = {}
    dq = deque()
    for p in starts:
        st = (p, (0, 0, 0, 0))
        seen[st] = None
        dq.append(st)
    while dq:
        s = dq.popleft()
        p, pe = s
        if not any(pe) and terminal(n, p, variant):
            tr = []
            while s is not None:
                tr.append(s)
                s = seen[s]
            return tr[::-1], len(seen)
        for i in range(4):
            if pe[i]:
                q = list(p); q[i] = (p[i] + pe[i]) % n
                if q[i] == avoid:
                    continue
                pe2 = list(pe); pe2[i] = 0
                t = (tuple(q), tuple(pe2))
            else:
                d = dec(n, p, i, variant)
                if d == 0:
                    continue
                pe2 = list(pe); pe2[i] = d
                t = (p, tuple(pe2))
            if t not in seen:
                seen[t] = s
                dq.append(t)
    return None, len(seen)


if __name__ == "__main__":
    what = sys.argv[1]
    if what == "equi":
        for n in map(int, sys.argv[2:]):
            for v in ("fixed", "literal"):
                print("equivariance", n, v, "violations:", equi(n, v))
    if what == "tables":
        for n in map(int, sys.argv[2:]):
            for v in ("fixed", "literal"):
                d = tables(n, v)
                print("tables", n, v, "disagreements:", len(d), d[:5])
    if what == "ssync":
        for n in map(int, sys.argv[2:]):
            for v in ("fixed", "literal"):
                r, e, l = ssync(n, v)
                print(f"SSYNC n={n} {v}: reachable={r} exploration_fail={e} fair_livelock_SCCs={l}")
    if what == "replay":
        for n in map(int, sys.argv[2:]):
            for v in ("fixed", "literal"):
                f, vis, log = async_replay(n, v)
                print(f"ASYNC replay n={n} {v}: final={f} visited={vis} unvisited={sorted(set(range(n)) - set(vis))}")
                if v == "fixed" and n in (13, 15):
                    print("   " + "\n   ".join(log))
    if what == "async":
        for n in map(int, sys.argv[2:]):
            tr, sz = async_explore(n, "fixed")
            print(f"ASYNC explore n={n} fixed: states={sz} witness_len={len(tr) if tr else None}")
            if tr:
                for p, pe in tr:
                    print("   ", p, pe)
