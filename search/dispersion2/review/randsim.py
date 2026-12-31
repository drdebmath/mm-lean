"""Referee's randomized runs of Fenced-Settle on larger rings, adversarial instances.

Same phase semantics as modelcheck.py (independent of fence_sim.py), but with random
choices with the algorithm's probabilities: LLE = uniform leader among participants
(per agent), role C w.p. 1/2 (1 if flags (1,1)), else helper with uniform free port.
Invariants (I1)-(I4) asserted at every phase start (global info used only there).
"""
import math
import random
import sys


def make_ring(n, kind, rng):
    nbr = []
    for v in range(n):
        cw, ccw = (v + 1) % n, (v - 1) % n
        if kind == "oriented":
            flip = 0
        elif kind == "alternate":
            flip = v % 2
        elif kind == "random":
            flip = rng.randrange(2)
        elif kind == "split":          # half clockwise, half counter-clockwise
            flip = 0 if v < n // 2 else 1
        nbr.append((cw, ccw) if flip == 0 else (ccw, cw))
    return nbr


def run(n, nbr, starts, rng, max_phases=None, check=True):
    port_to = lambda v, w: 0 if nbr[v][0] == w else 1
    extras = [[p, -1, 0] for p in starts]       # pos, entry, arc
    own = [None] * n                             # flags list of active owner
    term = [0] * n
    k = len(starts)
    max_phases = max_phases or (3 * n + 2000)
    settle_phase = None
    term_phase = [None] * n
    crossings = 0
    for j in range(max_phases):
        if check:
            for v in range(n):
                assert not (own[v] is not None and term[v])
                if own[v] is not None:
                    assert own[v] == [term[nbr[v][0]], term[nbr[v][1]]], "I2"
                if term[v]:
                    assert all(term[w] or own[w] is not None for w in nbr[v]), "I4"
            for (pos, e, a) in extras:
                assert (not term[pos]) if a == 0 else (term[pos] or own[pos] is not None), "I3"
                if a == 1 and term[pos]:
                    crossings += 1
        # round 3j
        bynode = {}
        for x in extras:
            bynode.setdefault(x[0], []).append(x)
        for v, here in bynode.items():
            if own[v] is not None:
                for x in here:
                    ex = 0 if x[1] == -1 else 1 - x[1]
                    x[2] = own[v][ex]
            else:
                part = [x for x in here if x[2] == 0]
                if part:
                    ldr = rng.choice(part)
                    extras.remove(ldr)
                    assert not term[v]
                    own[v] = [0, 0]
        if settle_phase is None and not extras:
            settle_phase = j
        role = {}
        for v in range(n):
            if own[v] is not None:
                free = [p for p in (0, 1) if own[v][p] == 0]
                role[v] = 'C' if (not free or rng.random() < 0.5) else rng.choice(free)
        for x in extras:
            ex = 0 if x[1] == -1 else 1 - x[1]
            w = nbr[x[0]][ex]
            x[0], x[1] = w, port_to(w, x[0])
        # round 3j+1, 3j+2
        visits = {}
        for v, r in role.items():
            if r != 'C':
                h = nbr[v][r]
                visits.setdefault(h, []).append((port_to(h, v), v, r))
        commit_nodes, commits = set(), []
        for h, r in role.items():
            if r == 'C':
                came = {e for (e, _, _) in visits.get(h, [])}
                if all(own[h][p] == 1 or p in came for p in (0, 1)):
                    commit_nodes.add(h)
                    commits += [(home, tp) for (_, home, tp) in visits.get(h, [])]
        for h in commit_nodes:
            assert not term[h], "SAFETY"
            term[h] = 1
            own[h] = None
            term_phase[h] = j
        for home, tp in commits:
            own[home][tp] = 1
        for x in extras:
            if x[0] in commit_nodes:
                x[2] = 1
        if not extras and all(o is None for o in own):
            assert sum(term) == k
            return dict(ok=True, phases=j + 1, settle=settle_phase, crossings=crossings,
                        tail=j + 1 - settle_phase)
    return dict(ok=False, settle=settle_phase, crossings=crossings,
                active=sum(o is not None for o in own))


def instances(n, rng):
    yield "rooted", [0] * n
    g = 1 + n // 4                      # group at 0, singles on 1..n-g, holes behind
    yield "group+line", [0] * g + list(range(1, n - g + 1))
    yield "double+hole-behind", [0, 0] + list(range(1, n - 1))   # hole at n-1
    L = max(1, int(math.sqrt(n)) // 2)  # Theorem-B-like: L lone agents + group
    lone = [((i + 1) * n) // (L + 1) for i in range(L)]
    yield "lone+group", [0] * (n - L) + lone
    yield "two-antipodal", [0] * (n // 2) + [n // 2] * (n - n // 2)
    yield "random", [rng.randrange(n) for _ in range(n)]


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    rng = random.Random(seed)
    worst = {}
    for n in (3, 4, 5, 7, 10, 16, 31, 64, 128, 256):
        reps = 40 if n <= 64 else 6
        for lab in ("oriented", "alternate", "split", "random"):
            for _ in range(reps):
                nbr = make_ring(n, lab, rng)
                for name, st in instances(n, rng):
                    r = run(n, nbr, st, rng)
                    assert r["ok"], (n, lab, name, r)
                    assert r["settle"] <= n - 1, (n, lab, name, r)
                    rounds = 3 * r["phases"]
                    bound = 3 * (n - 1) + 3 + 96 * 2 * math.log(n)   # c = 1
                    key = (n, name)
                    w = worst.setdefault(key, [0, 0, 0, 0])
                    w[0] = max(w[0], rounds); w[1] = max(w[1], r["tail"])
                    w[2] = max(w[2], r["crossings"]); w[3] = max(w[3], r["settle"])
                    assert rounds <= bound + 1e-9 or n < 8, (n, name, rounds, bound)
    for (n, name), (rd, tail, cr, se) in sorted(worst.items()):
        print(f"n={n:4d} {name:20s} max rounds {rd:6d} ({rd/n:5.2f} n)  max settle phase {se:4d}"
              f"  max tail phases {tail:4d} (32 ln n = {32*math.log(n):6.1f})  max arc-crossing extra-phases {cr}")


if __name__ == "__main__":
    main()
