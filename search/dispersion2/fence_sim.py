"""Simulation of Fenced-Settle (promise k = n, invisible terminated agents).

Model: synchronous ring C_n (n >= 3), adversarial port labels (each node's port 0
leads to a random side), agents know their entry port, no orientation.
Terminated agents never move, never communicate and are invisible: the
per-node interaction below only ever looks at ACTIVE agents.  The simulator
keeps global bookkeeping (who is terminated where) ONLY for assertions.

Phase j = rounds 3j, 3j+1, 3j+2 (agents keep round mod 3, O(1) bits).
  3j   : communicate; extras read the owner's flag for their exit port, or
         (ownerless node, region-state extras) elect one who settles with
         flags (0,0); settled agents draw a role; extras move straight.
  3j+1 : helpers move to the neighbour behind their chosen port.
  3j+2 : communicate at hosts; a candidate host commits iff every port is
         flagged or brought a helper; host terminates, tells co-located
         extras "arc", committed helpers will set flag[port] := 1;
         helpers move back.

Run: python fence_sim.py [num_instances] [seed]
"""
import random
import sys


class Agent:
    __slots__ = ("st", "arc", "entry", "flags", "role", "tport", "commit", "pos", "home")

    def __init__(self, pos):
        self.st = "X"          # X extra, S settled, T terminated
        self.arc = False       # extra's belief: current node is in a terminated arc
        self.entry = None      # port through which the agent entered its node
        self.flags = [0, 0]    # settled: flags[p] = 1 iff neighbour via p terminated
        self.role = None
        self.tport = None
        self.commit = False
        self.pos = pos         # simulator bookkeeping (actual node)
        self.home = None       # simulator bookkeeping for assertions only


def run(n, starts, rng, max_phases=None, check=True):
    # port labelling: nbr[v][p]
    nbr = []
    for v in range(n):
        if rng.random() < 0.5:
            nbr.append(((v + 1) % n, (v - 1) % n))
        else:
            nbr.append(((v - 1) % n, (v + 1) % n))

    def port_to(v, w):
        return 0 if nbr[v][0] == w else 1

    agents = [Agent(p) for p in starts]
    k = len(agents)
    term_at = [None] * n          # bookkeeping: terminated agent at node
    if max_phases is None:
        max_phases = 3 * n + 200
    settle_phase = None
    for j in range(max_phases):
        # ---------------- round 3j ----------------
        bynode = {}
        for a in agents:
            if a.st != "T":
                bynode.setdefault(a.pos, []).append(a)
        for v, here in bynode.items():
            owners = [a for a in here if a.st == "S"]
            extras = [a for a in here if a.st == "X"]
            assert len(owners) <= 1, "two active owners at a node"
            if check and owners:
                assert term_at[v] is None, "active owner on terminated node"
                o = owners[0]
                for p in (0, 1):  # (I2) flags exact
                    assert o.flags[p] == (1 if term_at[nbr[v][p]] is not None else 0), "flag wrong"
            if owners:
                o = owners[0]
                for e in extras:
                    ex = 0 if e.entry is None else 1 - e.entry
                    e.arc = bool(o.flags[ex])
            else:
                region = [e for e in extras if not e.arc]
                arcx = [e for e in extras if e.arc]
                if check:
                    if region:
                        assert term_at[v] is None, "region-state extra on terminated node (I3)"
                    if arcx:
                        assert term_at[v] is not None, "arc-state extra at a hole (I3)"
                if region:
                    leader = rng.choice(region)  # Local Leader Election (abstracted)
                    leader.st = "S"
                    leader.flags = [0, 0]
                    leader.home = v
                    if check:  # (I4): hole's neighbours are not terminated
                        assert term_at[nbr[v][0]] is None and term_at[nbr[v][1]] is None
        # roles and extra moves
        for a in agents:
            if a.st == "S":
                a.commit = False
                free = [p for p in (0, 1) if a.flags[p] == 0]
                if not free or rng.random() < 0.5:
                    a.role, a.tport = "C", None
                else:
                    a.role, a.tport = "H", rng.choice(free)
            elif a.st == "X":
                ex = 0 if a.entry is None else 1 - a.entry
                w = nbr[a.pos][ex]
                a.entry = port_to(w, a.pos)
                a.pos = w
        if settle_phase is None and all(a.st != "X" for a in agents):
            settle_phase = j
        # ---------------- round 3j+1: helpers go ----------------
        for a in agents:
            if a.st == "S" and a.role == "H":
                w = nbr[a.pos][a.tport]
                a.entry = port_to(w, a.pos)   # entry port at the host node
                a.pos = w
        # ---------------- round 3j+2: hosts decide ----------------
        bynode = {}
        for a in agents:
            if a.st != "T":
                bynode.setdefault(a.pos, []).append(a)
        newly = []
        for v, here in bynode.items():
            hosts = [a for a in here if a.st == "S" and a.role == "C"]
            assert len(hosts) <= 1
            if not hosts:
                continue
            h = hosts[0]
            helpers = [a for a in here if a.st == "S" and a.role == "H"]
            came = {a.entry for a in helpers}
            if all(h.flags[p] == 1 or p in came for p in (0, 1)):
                for a in helpers:
                    a.commit = True
                for a in here:
                    if a.st == "X":
                        a.arc = True
                newly.append(h)
        for h in newly:
            h.st = "T"
            assert term_at[h.pos] is None, "SAFETY VIOLATION: second agent terminates on a node"
            term_at[h.pos] = h
        for a in agents:
            if a.st == "S" and a.role == "H":
                w = nbr[a.pos][a.entry]
                a.pos = w
                if a.commit:
                    a.flags[a.tport] = 1
                a.entry = None  # settled agents do not need it
        if all(a.st == "T" for a in agents):
            # final check: dispersed
            occ = [0] * n
            for a in agents:
                occ[a.pos] += 1
            assert max(occ) <= 1
            return dict(ok=True, rounds=3 * (j + 1), settle=settle_phase, k=k, n=n)
    occ = [0] * n
    for a in agents:
        if a.st != "X":
            occ[a.pos] += 1
    assert max(occ) <= 1
    return dict(ok=False, rounds=None, settle=settle_phase, k=k, n=n,
                active=sum(a.st != "T" for a in agents))


def gen(n, k, kind, rng):
    if kind == "random":
        return [rng.randrange(n) for _ in range(k)]
    if kind == "rooted":
        return [0] * k
    if kind == "lone+group":
        return [0] * (k - 1) + [rng.randrange(1, n)]
    if kind == "dispersed":
        return rng.sample(range(n), k)
    if kind == "one-defect":
        s = rng.sample(range(n), k)
        if k >= 2:
            s[0] = s[1]
        return s
    if kind == "clusters":
        c = rng.randint(1, min(4, n))
        centres = rng.sample(range(n), c)
        return [rng.choice(centres) for _ in range(k)]
    raise ValueError(kind)


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    rng = random.Random(seed)
    kinds = ["random", "rooted", "lone+group", "dispersed", "one-defect", "clusters"]
    worst_ratio = 0.0
    worst_settle = 0.0
    cnt = 0
    for i in range(N):
        n = rng.choice(list(range(3, 40)) + [64, 100, 200])
        kind = kinds[i % len(kinds)]
        r = run(n, gen(n, n, kind, rng), rng)
        assert r["ok"], (n, kind, r)
        assert r["settle"] <= n - 1
        worst_settle = max(worst_settle, (r["settle"] + 1) / n)
        worst_ratio = max(worst_ratio, r["rounds"] / n)
        cnt += 1
    print(f"k = n: {cnt} instances, all terminated dispersed;"
          f" max (settle phase+1)/n = {worst_settle:.3f}; max rounds/n = {worst_ratio:.2f}")
    # time scaling
    for n in (100, 400, 1600):
        rs = [run(n, gen(n, n, "random", rng), rng)["rounds"] for _ in range(20)]
        rr = [run(n, gen(n, n, "rooted", rng), rng)["rounds"] for _ in range(5)]
        print(f"n={n}: random start max rounds {max(rs)} ({max(rs)/n:.2f} n); rooted max {max(rr)} ({max(rr)/n:.2f} n)")
    # k < n: safety must hold, termination must not
    viol = 0
    for i in range(N // 2):
        n = rng.choice(list(range(4, 40)) + [100])
        k = rng.randint(1, n - 1)
        kind = kinds[i % len(kinds)]
        r = run(n, gen(n, k, kind, rng), rng, max_phases=3 * n + 100)
        assert not r["ok"]
        assert r["settle"] is not None and r["settle"] <= k - 1, r
    print(f"k < n: {N//2} instances, safety held, all extras settled by phase k-1, none terminated (as predicted)")


if __name__ == "__main__":
    main()
