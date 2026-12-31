"""Random strongly connected digraphs: rooted starts (Lemma 11) and arbitrary starts (Lemma 16)."""
import random, sys, time
from sim import Sim, check_dispersed


def rand_digraph(n, D, rng):
    perm = list(range(n)); rng.shuffle(perm)
    out = [[] for _ in range(n)]
    for i in range(n):
        out[perm[i]].append(perm[(i + 1) % n])
    for v in range(n):
        d = min(rng.randint(1, D), n - 1)
        while len(out[v]) < d:
            w = rng.randrange(n)
            if w != v and w not in out[v]:
                out[v].append(w)
        rng.shuffle(out[v])
    return out


def rand_start(n, k, rooted, rng):
    ids = rng.sample(range(1, 10 * k + 1), k)
    if rooted:
        return {rng.randrange(n): ids}
    nodes = rng.sample(range(n), rng.randint(1, max(1, k // 2)))
    start = {v: [] for v in nodes}
    for i in ids:
        start[rng.choice(nodes)].append(i)
    return {v: r for v, r in start.items() if r}


if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    budget = float(sys.argv[2]) if len(sys.argv) > 2 else 120
    t0 = time.time()
    stats = {}
    fails = {}
    while time.time() - t0 < budget:
        n = rng.randint(4, 40); D = rng.randint(1, 4); k = rng.randint(2, n)
        rooted = rng.random() < 0.4
        for merge in ("erase", "adopt"):
            if rooted and merge == "adopt":
                continue
            out = rand_digraph(n, D, rng)
            Dout = max(len(o) for o in out)
            st = rand_start(n, k, rooted, rng)
            sim = Sim(out, st, merge=merge, max_rounds=60 * k * k * Dout + 200)
            key = ("rooted" if rooted else "general", merge)
            try:
                T = sim.run()
                assert check_dispersed(sim)
                r = T / (k * k * Dout)
                s = stats.setdefault(key, [0, 0.0, None, 0, 0])
                s[0] += 1
                if r > s[1]:
                    s[1] = r; s[2] = (n, k, Dout, T)
                s[3] += sim.approx_walks; s[4] += sim.odd_events
            except (RuntimeError, AssertionError) as ex:
                fails.setdefault(key, []).append(str(ex)[:60])
    for key, s in stats.items():
        print(key, "runs", s[0], "max rounds/(k^2 Dout) = %.3f" % s[1], "at (n,k,Dout,rounds)", s[2],
              "approx walks", s[3], "odd events", s[4])
    for key, f in fails.items():
        print(key, "failures", len(f), sorted(set(f))[:5])
