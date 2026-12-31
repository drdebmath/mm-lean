"""Simulate Straight-Settle on rings (model: terminated agents are DETECTABLE by presence).
Each agent: status (active/terminated), entry port e (None at start). Per round, at each node:
if a terminated agent is present, active agents pass straight; otherwise active agents run a
randomized local leader election (coin flipping, O(1) bits), the leader terminates, others pass.
Random port labels per node (port 0 -> cw or ccw). Checks: dispersion, every agent terminates
within k rounds."""
import random, sys

def lle(m, rng):
    # Local-Leader-Election of Molla-Moses: returns index of leader among m agents, and subrounds
    cand = list(range(m)); sub = 0
    if m == 1: return 0, 0
    while True:
        sub += 1
        heads = [c for c in cand if rng.random() < 0.5]
        if len(heads) == 1: return heads[0], sub
        if len(heads) >= 1: cand = heads

def run(n, k, rng):
    lab = [rng.randint(0, 1) for _ in range(n)]  # lab[v]=1 means port 0 goes cw (+1)
    def nbr(v, p):
        d = 1 if (p == 0) == (lab[v] == 1) else -1
        return (v + d) % n
    def port_to(v, w):  # port at v leading to w
        return 0 if nbr(v, 0) == w else 1
    pos = [rng.randrange(n) for _ in range(k)]
    if rng.random() < 0.3:  # sometimes clustered configurations
        c = rng.randrange(n); pos = [(c + rng.randrange(3)) % n for _ in range(k)]
    entry = [None] * k; term = [False] * k; tterm = [None] * k
    occupied = [False] * n
    r = 0
    while not all(term):
        assert r <= k, "agent exceeded k rounds"
        at = {}
        for a in range(k):
            if not term[a]: at.setdefault(pos[a], []).append(a)
        moves = []
        for v, ag in at.items():
            if not occupied[v]:
                i, _ = lle(len(ag), rng); L = ag[i]
                term[L] = True; tterm[L] = r; occupied[v] = True
                ag = [a for a in ag if a != L]
            for a in ag:
                p = 0 if entry[a] is None else 1 - entry[a]
                moves.append((a, v, nbr(v, p)))
        for a, v, w in moves:
            pos[a] = w; entry[a] = port_to(w, v)
        r += 1
    final = [pos[a] for a in range(k)]
    assert len(set(final)) == k, "not dispersed"
    return max(tterm)

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
worst = 0; trials = 0
for n in list(range(1, 40)) + [100, 257]:
    for _ in range(200 if n < 40 else 20):
        k = rng.randint(1, n)
        t = run(n, k, rng); trials += 1
        worst = max(worst, t / k)
print("trials", trials, "all dispersed; max (last termination round)/k =", worst)
