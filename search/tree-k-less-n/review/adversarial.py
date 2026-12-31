"""Referee checks for proof/tree-dispersion-k-less-n.md (Theorem 1), using the author's sim.run.

1. A counterexample to the literal bound T <= min(h_k^2, S(S+1)+2k) of Theorem 1.
2. Adversarial trees (deep path plus wide stars, spiders, caterpillars, complete trees), with k
   chosen around the switch point h_k ~ S = ceil(sqrt k); checks dispersion, termination, the
   exact phase-1 time h_k^2, the phase-2 time <= S(S+1)+2k-2, and the ratio T/min(h_k^2,k).
"""
import math, random, sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from sim import run, h_k


def from_parents(par, rng):
    n = len(par)
    adj = [[] for _ in range(n)]
    for v in range(1, n):
        adj[v].append(par[v]); adj[par[v]].append(v)
    for v in range(n):
        rng.shuffle(adj[v])
    return adj


def ceil_sqrt(k):
    s = math.isqrt(k); return s + (s * s < k)


def path_plus_star(depth_star, leaves, tail, rng):
    """path v0..v_depth_star, `leaves` leaves at v_depth_star, and a path of `tail` more nodes
    hanging from v_depth_star (so the tree is deep)."""
    par = [None]
    for v in range(1, depth_star + 1):
        par.append(v - 1)
    hub = depth_star
    for _ in range(leaves):
        par.append(hub)
    last = hub
    for _ in range(tail):
        par.append(last); last = len(par) - 1
    return from_parents(par, rng)


def spider(legs, leglen, rng):
    par = [None]
    for _ in range(legs):
        last = 0
        for _ in range(leglen):
            par.append(last); last = len(par) - 1
    return from_parents(par, rng)


def multi_star_path(D, stars, rng):
    """path of length D; at each depth in `stars` (dict depth -> #leaves) attach leaves."""
    par = [None]
    for v in range(1, D + 1):
        par.append(v - 1)
    for d, c in stars.items():
        for _ in range(c):
            par.append(d)
    return from_parents(par, rng)


def caterpillar(D, legs_per_node, rng):
    par = [None]
    for v in range(1, D + 1):
        par.append(v - 1)
    for v in range(D + 1):
        for _ in range(legs_per_node):
            par.append(v)
    return from_parents(par, rng)


def complete(b, h, rng):
    par = [None]; frontier = [0]
    for _ in range(h):
        nf = []
        for u in frontier:
            for _ in range(b):
                par.append(u); nf.append(len(par) - 1)
        frontier = nf
    return from_parents(par, rng)


def check(adj, k, rng, tag, stats):
    T, ag = run(adj, 0, k, rng)
    assert len({a.pos for a in ag}) == k, (tag, "not dispersed")
    assert all(a.role == "term" for a in ag)
    hk = h_k(adj, 0, k); S = ceil_sqrt(k); P = S * (S + 1)
    if k == 1:
        assert T == 0
    elif hk <= S:
        assert T == hk * hk, (tag, T, hk)
        stats["ph1"] += 1
    else:
        assert T <= P + 2 * k - 2, (tag, T, P + 2 * k - 2)
        stats["ph2"] += 1
        if T > hk * hk:
            stats["min_violations"] += 1
            if stats["first"] is None:
                stats["first"] = (tag, k, hk, T, hk * hk)
    r = T / max(1, min(hk * hk, k))
    if r > stats["ratio"][0]:
        stats["ratio"] = (r, tag, k, hk, T)
    stats["n"] += 1


def main():
    rng = random.Random(7)
    stats = {"n": 0, "ph1": 0, "ph2": 0, "min_violations": 0, "first": None, "ratio": (0,)}
    # 1. explicit counterexample: k = 16, S = 4, h_k = 5
    adj = path_plus_star(4, 11, 0, rng)  # path v0..v4 with 11 leaves at v4: B(4)=5, B(5)=16
    T, ag = run(adj, 0, 16, rng)
    print("counterexample: n=%d k=16 S=4 h_k=%d T=%d h_k^2=%d" % (len(adj), h_k(adj, 0, 16), T, h_k(adj, 0, 16) ** 2))
    # 2. adversarial families
    for k in list(range(2, 40)) + [50, 64, 65, 81, 82, 100, 101, 144, 145, 200, 256, 257, 400]:
        S = ceil_sqrt(k)
        for ds in {max(1, S - 1), S, S + 1, S + 2, 2 * S, k - 1}:
            if ds < 1:
                continue
            for tail in (0, ds, 3 * k):
                adj = path_plus_star(ds, max(0, k - ds), tail, rng)
                check(adj, k, rng, ("pathstar", ds, tail), stats)
        for legs in (2, 3, max(2, S - 1), S, S + 1, k):
            leglen = max(1, (k + legs - 1) // legs + 2)
            adj = spider(legs, leglen, rng)
            if len(adj) >= k:
                check(adj, k, rng, ("spider", legs, leglen), stats)
        for D in (S, S + 1, 2 * S, k):
            for lp in (0, 1, 2, max(1, S // 2)):
                adj = caterpillar(D, lp, rng)
                if len(adj) >= k:
                    check(adj, k, rng, ("cat", D, lp), stats)
            # stars at several depths, one wide star just below the switch depth
            adj = multi_star_path(D + k, {min(D, S + 1): k // 2, 1: 1, max(1, S - 1): 2}, rng)
            if len(adj) >= k:
                check(adj, k, rng, ("multistar", D), stats)
        for b, h in ((2, 8), (3, 5)):
            adj = complete(b, h, rng)
            if len(adj) >= k:
                check(adj, k, rng, ("complete", b, h), stats)
    print("runs", stats["n"], "phase-1 runs (T == h_k^2 exactly)", stats["ph1"],
          "phase-2 runs", stats["ph2"])
    print("phase-2 runs with T > h_k^2 (violating the literal min bound):", stats["min_violations"],
          "first:", stats["first"])
    print("max T/min(h_k^2,k):", stats["ratio"])


if __name__ == "__main__":
    main()
