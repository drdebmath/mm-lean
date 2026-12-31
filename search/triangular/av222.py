"""Two robots, two colours (L, F), light only (no other memory), chirality, phi = 2, FSYNC:
a reconstruction of algorithm AV222RL of [Das2025Triangular] §5 (which gives the idea only: the
leader has colour L, the follower F, and the distance between them -- two hops or one -- stands for
the leader's colour L or R of AV123RL).  Engine model: `sweep.py` (exact model of `triModel`).

Configurations (v: the direction of travel along the column, F -> L):
* LF at distance d (d = 1: the next column is on the right of v; d = 2: on the left): travel; the
  follower at distance 2 moves blindly.
* L at the end, d = 2: L turns F and waits; the follower catches up: FF at the end (the signal).
* L at the end, d = 1 / FF at the end: if the next column exists, the pair steps into it in one
  round (the front robot to the end node of the new column, the back robot next to it); from
  d = 1 the pair arrives as LL, from FF as F (end) + L (travel back, d = 1).  Otherwise it turns
  in place (d = 1: the colours swap; FF: the back robot steps back and turns L, d = 2).
* LL adjacent, one robot at the end of the column (also the start): the end robot turns F, the
  other steps away: d = 2.
"""
import random, sys
from sweep import Grid, view, fwd, hexnorm, move, rot

L, F = 0, 1

def rotinv(v):
    x, y = v
    return (x + y, -x)

def neg(v): return (-v[0], -v[1])
def add(u, v): return (u[0] + v[0], u[1] + v[1])

def rule(c, vis, col):
    """own colour, visible local vectors, colours (local vector -> multiset dict) -> (colour, move)"""
    E = lambda z: z in vis
    others = [(u, cl) for u, cl in col.items() if u != (0, 0) for _ in range(cl)] if False else None
    # partner: the robot not at the origin (no towers in this algorithm)
    part = [u for u in col if u != (0, 0)]
    if len(part) != 1 or sum(col.values()) != 2:
        return c, None, "lost"
    w = part[0]
    k = hexnorm(w)
    cp = PCOL[w]
    u = (w[0] // k, w[1] // k) if k in (1, 2) else None
    if u is None or hexnorm(u) != 1 or (u[0] * k, u[1] * k) != w:
        return c, None, "offaxis"
    if c == L and cp == F:
        v, d = neg(u), k
        if E(v): return L, v, "travel-L"
        if d == 2: return F, None, "signal"
        S1, S2 = rotinv(v), rotinv(rotinv(v))
        if E(S1) or E(S2): return L, (S1 if E(S1) else S2), "turn-L"
        return F, None, "swap-L"
    if c == F and cp == L:
        v, d = u, k
        if d == 2: return F, v, "travel-F2"
        if E(add(w, v)): return F, v, "travel-F1"
        S1, S2 = rotinv(v), rotinv(rotinv(v))
        if E(add(w, S1)) or E(add(w, S2)): return L, (S1 if E(add(w, S1)) else S2), "turn-F"
        return L, None, "swap-F"
    if k != 1: return c, None, "far-same"
    front = not E(neg(u))           # my outward neighbour is missing: I am at the end
    v = neg(u) if front else u      # towards the end
    if c == F and cp == F:
        S1, S2 = rot(v), rot(rot(v))
        q = (0, 0) if front else w
        ex1, ex2 = E(add(q, S1)), E(add(q, S2))
        if front:
            if ex1 or ex2: return F, (S1 if ex1 else S2), "FF-front-turn"
            return F, None, "FF-front-rev"
        if ex1 or ex2: return L, (S1 if ex1 else S2), "FF-back-turn"
        return L, neg(v), "FF-back-rev"
    # LL
    if front: return F, None, "LL-end"
    return L, neg(v), "LL-stretch"

PCOL = {}

def run(a, b, rng, rounds):
    g = Grid(a, b)
    pos = [(0, 0), (0, 1)]
    cols = [L, L]
    hist = [(tuple(pos), tuple(cols))]
    for t in range(rounds):
        frames = [rng.randrange(6) for _ in pos]
        outs = []
        for i in range(2):
            vis, colm = view(g, pos, frames, i)
            # colours by local vector
            global PCOL
            PCOL = {}
            p = pos[i]
            j = 1 - i
            dv = (g.ax[pos[j]][0] - g.ax[p][0], g.ax[pos[j]][1] - g.ax[p][1])
            PCOL = {fwd(frames[i], dv): cols[j]}
            outs.append(rule(cols[i], vis, colm))
        if any(o[2] in ("lost", "offaxis", "far-same") for o in outs):
            return g, hist, ("BAD", t, outs, pos, cols)
        pos = [move(g, pos[i], frames[i], outs[i][1]) for i in range(2)]
        cols = [outs[i][0] for i in range(2)]
        hist.append((tuple(pos), tuple(cols)))
    return g, hist, None

def check(a, b, seeds=3):
    bad = []
    for seed in range(seeds):
        rng = random.Random(7919 * a + 104729 * b + seed)
        R = 8 * a * b + 40
        g, hist, err = run(a, b, rng, R)
        if err: return ("error", seed, err)
        # find the period from the second half: the configuration sequence is deterministic
        states = hist
        first = {}
        per = None
        for t, s in enumerate(states):
            if s in first:
                per = (first[s], t); break
            first[s] = t
        if per is None: return ("no period", seed)
        t0, t1 = per
        seen = {p for (ps, _) in states[t0:t1] for p in ps}
        if len(seen) != a * b: return ("not covered", seed, sorted(set(g.nodes) - seen))
        if any(ps[0] == ps[1] for (ps, _) in states): return ("tower", seed)
    return ("ok", t1 - t0, t0)

if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    nbad = 0; out = {}
    for a in range(lo, hi + 1):
        for b in range(lo, hi + 1):
            r = check(a, b)
            if r[0] != "ok":
                nbad += 1
                if nbad <= 6: print(a, b, r)
            else: out[(a, b)] = r[1:]
    print("grids", (hi - lo + 1) ** 2, "bad", nbad)
    if out: print("sample periods", [(k, out[k]) for k in list(out)[:6]])
