"""Simulation of the hybrid algorithm LevelThenTour for rooted dispersion of k <= n agents
on an anonymous port-labelled tree (local communication, synchronous rounds).

Every agent decides from its own state, the global round counter t (which every agent keeps,
since all start at round 0) and the states of the agents at its node. Agents read the *live*
states of co-located agents (intra-round communication): within a round, explorers at the
root set their done flag before the depth-1 agents read it; every other value read (F, back,
up, done of a parent) was written in an earlier round. Role changes to 'term' are applied
after the round's communication, and moves are applied simultaneously.

Corrected version after the referee report (proof/tree-dispersion-k-less-n-review.md):
the root agent and all settled agents stay settled and visible until the done wave (phase 1)
or until the end of round P + 2k - 3 (phase 2), so no terminated agent is ever needed as a
landmark; the phase-2 group starts its tour in round P.

Phase 1 (stages i = 1..S, S = ceil(sqrt(k))): level-by-level settling; stage i occupies
rounds i(i-1) .. i(i+1)-1. Phase 2 (from round S(S+1)): the remaining group walks the Euler
tour (leave by port (p+1) mod deg after entering by port p) and settles on empty nodes.
See proof/tree-dispersion-k-less-n.md, Section 4.2.
"""
import math
import random
import sys


def random_tree(n, kind, rng):
    par = [None] * n
    if kind == "path":
        for v in range(1, n):
            par[v] = v - 1
    elif kind == "star":
        for v in range(1, n):
            par[v] = 0
    elif kind == "broom":
        h = rng.randint(1, n - 1)
        for v in range(1, h + 1):
            par[v] = v - 1
        for v in range(h + 1, n):
            par[v] = h
    elif kind == "caterpillar":
        h = rng.randint(1, n - 1)
        for v in range(1, h + 1):
            par[v] = v - 1
        for v in range(h + 1, n):
            par[v] = rng.randint(0, h)
    elif kind == "deep":  # random recursive tree biased to recent nodes (deep)
        for v in range(1, n):
            par[v] = rng.randint(max(0, v - 3), v - 1)
    else:  # uniform random recursive tree
        for v in range(1, n):
            par[v] = rng.randint(0, v - 1)
    adj = [[] for _ in range(n)]
    for v in range(1, n):
        adj[v].append(par[v])
        adj[par[v]].append(v)
    for v in range(n):
        rng.shuffle(adj[v])  # arbitrary port numbering
    return adj


def depths(adj, root):
    d = {root: 0}
    st = [root]
    while st:
        v = st.pop()
        for w in adj[v]:
            if w not in d:
                d[w] = d[v] + 1
                st.append(w)
    return d


def h_k(adj, root, k):
    d = depths(adj, root)
    ds = sorted(d.values())
    return ds[k - 1]


class Agent:
    def __init__(self, aid):
        self.id = aid
        self.role = "exp"  # exp, set, term
        self.depth = 0
        self.pport = None  # settled: port at home towards parent
        self.back = None  # settled: port at parent towards home (learned when moving up)
        self.F = 0
        self.Fnew = 0
        self.done = False
        self.arr = None  # port by which it entered its current node
        self.pos = None
        self.home = None


def run(adj, root, k, rng, maxrounds=10 ** 7):
    S = math.isqrt(k)
    if S * S < k:
        S += 1
    P = S * (S + 1)
    ids = rng.sample(range(1, 10 * k + 10), k)
    ag = [Agent(a) for a in ids]
    for a in ag:
        a.pos = root
    t = 0
    tour_started = False
    while True:
        # termination check
        if all(a.role == "term" for a in ag):
            return t, ag
        if t > maxrounds:
            raise RuntimeError("no termination")
        at = {}
        for a in ag:
            at.setdefault(a.pos, []).append(a)
        moves = {}  # agent -> port
        newrole = {}
        if t < P:
            i = 1
            while not (i * (i - 1) <= t < i * (i + 1)):
                i += 1
            rho = t - i * (i - 1)
        else:
            i = None
            rho = None
        for v, L in at.items():
            # ---- round 0: root robot
            if t == 0:
                m = min(L, key=lambda b: b.id)
                m.role = "set" if len(L) > 1 else "term"
                m.home = root
                m.depth = 0
                m.pport = None
                if len(L) == 1:
                    continue
            if i is not None:
                # ---------------- phase 1 ----------------
                exps = sorted([b for b in L if b.role == "exp"], key=lambda b: b.id)
                if exps and rho <= i - 1 and exps[0].depth == rho:
                    r = rho
                    homebot = [b for b in L if b.role in ("set", "term") and b.pos == b.home]
                    kids = [b for b in L if b.role == "set" and b.pos != b.home and b.depth == r + 1]
                    if r == i - 1:
                        pp = homebot[0].pport if homebot else None
                        need = [(p, 1) for p in range(len(adj[v])) if p != pp]
                    else:
                        need = sorted((b.back, b.F) for b in kids)
                    if r == 0:
                        Froot = sum(c for _, c in need)
                        done = len(exps) <= Froot
                        for b in exps:
                            b.done = done
                    j = 0
                    for p, c in need:
                        for _ in range(c):
                            if j < len(exps):
                                moves[exps[j]] = p
                                j += 1
                    if r > 0:
                        assert j == len(exps), "explorer left over away from the root"
                # settled robots
                for b in L:
                    if b.role != "set":
                        continue
                    d = b.depth
                    if d == 0:  # the root agent: idle until the done wave reaches the root
                        if rho == 0 and any(x.role == "exp" and x.done for x in L):
                            newrole[b] = "term"
                        continue
                    athome = b.pos == b.home
                    # learn 'done' from the agents present (parent robot or explorers)
                    if not athome and not b.done:
                        if d == 1 and rho == 0:
                            if any(x.role == "exp" and x.done for x in L):
                                b.done = True
                        elif rho == d - 1:
                            par = [x for x in L if x.role == "set" and x.pos == x.home and x.depth == d - 1]
                            if par and par[0].done:
                                b.done = True
                    if b.done:
                        if not athome:
                            moves[b] = b.back
                        else:
                            newrole[b] = "term"  # informs its children this round, then stops
                        continue
                    # down-sweep
                    if d == 1 and rho == 0:
                        assert not athome
                        moves[b] = b.back
                    elif d >= 2 and rho == d - 2:
                        assert athome
                        moves[b] = b.pport
                    elif d >= 2 and rho == d - 1:
                        assert not athome
                        moves[b] = b.back
                    # convergecast
                    elif rho == 2 * i - d and d <= i:
                        assert athome, (t, i, rho, d)
                        if d == i:
                            b.Fnew = len(adj[v]) - 1
                        else:
                            b.Fnew = sum(x.Fnew for x in L if x.role == "set" and x.depth == d + 1
                                         and x.pos != x.home)
                        b.F = b.Fnew
                        moves[b] = b.pport
                    elif rho == 2 * i + 1 - d and d <= i and d >= 2:
                        assert not athome
                        moves[b] = b.back
            else:
                # ---------------- phase 2 ----------------
                for b in L:
                    if b.role == "set":
                        if t == P and b.pos != b.home:
                            moves[b] = b.back  # depth-1 agents return from the root
                        if t == P + 2 * k - 3:
                            newrole[b] = "term"  # after this round's communication
                if True:
                    grp = sorted([b for b in L if b.role == "exp"], key=lambda b: b.id)
                    if grp:
                        occupied = any(b.role in ("set", "term") for b in L)
                        if not occupied:
                            assert t <= P + 2 * k - 3, "group not empty in time"
                            grp[0].role = "set"
                            grp[0].home = v
                            grp[0].depth = -1  # phase-2 settler: no phase-1 schedule
                            if t == P + 2 * k - 3:
                                newrole[grp[0]] = "term"
                            grp = grp[1:]
                        if grp:
                            p = 0 if not tour_started else (grp[0].arr + 1) % len(adj[v])
                            for b in grp:
                                moves[b] = p
                            tour_started = True
        # apply
        for b, r_ in newrole.items():
            b.role = r_
        for b, p in moves.items():
            u = b.pos
            w = adj[u][p]
            b.pos = w
            b.arr = adj[w].index(u)
            if b.role == "set" and u == b.home:
                b.back = b.arr  # port at parent leading home
            if b.role == "exp":
                b.depth += 1 if t < P else 0
        # explorers that reached the frontier settle (start of round i of stage i)
        tn = t + 1
        if tn < P:
            i2 = 1
            while not (i2 * (i2 - 1) <= tn < i2 * (i2 + 1)):
                i2 += 1
            rho2 = tn - i2 * (i2 - 1)
            for b in ag:
                if b.role == "exp" and rho2 == i2 and b.depth == i2:
                    b.role = "term" if b.done else "set"
                    b.home = b.pos
                    b.pport = b.arr
        if t + 1 == P:
            pass
        # in phase 1, an explorer not moved at the root has depth 0; explorers moved down track depth
        t += 1


def check(adj, root, k, rng):
    T, ag = run(adj, root, k, rng)
    pos = [a.pos for a in ag]
    assert len(set(pos)) == k, "not dispersed"
    hk = h_k(adj, root, k)
    S = math.isqrt(k)
    if S * S < k:
        S += 1
    if k >= 2 and hk <= S:
        assert T == hk * hk, (T, hk)
    elif k >= 2:
        assert T == S * (S + 1) + 2 * k - 2, (T, k)
    assert k == 1 or T <= 4 * min(hk * hk, k), (T, hk, k)
    return T, hk


if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    cnt = 0
    worst = 0.0
    for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 3000):
        n = rng.randint(1, 60)
        kind = rng.choice(["path", "star", "broom", "caterpillar", "deep", "rand"])
        adj = random_tree(n, kind, rng) if n > 1 else [[]]
        root = rng.randrange(n)
        k = rng.randint(1, n)
        T, hk = check(adj, root, k, rng)
        cnt += 1
        worst = max(worst, T / max(1, min(hk * hk, k)))
    print("ok", cnt, "trials; max T/min(h_k^2,k) =", round(worst, 3))
