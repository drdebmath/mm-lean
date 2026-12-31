"""Round-by-round simulation of Measure-and-Assign (MA), rooted dispersion on an
oriented W x H grid (report: proof/dispersion-rectangular-grid.md).

The simulation runs MA per team (all agents of a team move together), not as k
separate CCM state machines: walks consult only the existence of ports, the
decision uses only the capped wall distances, and each agent's final walk is
checked to stay in the grid.  An independent agent-level CCM simulation is the
referee's search/grid-dispersion/review/ma_ccm.py.

Checks, for every X x Y grid with X, Y <= MAXS (both orientations: the short axis
on x and on y), every root v and every 1 <= k <= X*Y:
  * the final configuration is dispersed and inside the grid;
  * every agent has stopped (explicit termination) at round T;
  * r*(v,k) <= T <= 9 * r*(v,k), where r*(v,k) is the smallest t with
    |B(v,t) & G| >= k  (a lower bound for every algorithm).
Then the same on thin grids W in {1,2,3,5}, H = 30 (function thin).
"""
import sys

DIRS = {'E': (1, 0), 'W': (-1, 0), 'N': (0, 1), 'S': (0, -1)}


def ball_nodes(dist, t):
    """Offsets (dx,dy), |dx|+|dy|<=t, inside the box given by wall distances
    dist[D] (exact or a cap >= t): the agents' local computation."""
    out = []
    for d in range(t + 1):
        for dx in range(-d, d + 1):
            for dy in sorted({d - abs(dx), -(d - abs(dx))}):
                if -dist['W'] <= dx <= dist['E'] and -dist['S'] <= dy <= dist['N']:
                    out.append((dx, dy))
    return out  # canonical order: by distance, then dx, then dy


def r_star(W, H, v, k):
    t = 0
    while True:
        n = sum(1 for x in range(W) for y in range(H)
                if abs(x - v[0]) + abs(y - v[1]) <= t)
        if n >= k:
            return t
        t += 1


def run(W, H, v, k):
    inside = lambda p: 0 <= p[0] < W and 0 <= p[1] < H
    has_port = lambda p, D: inside((p[0] + DIRS[D][0], p[1] + DIRS[D][1]))
    pos = [v] * k
    T = 0
    if k == 1:
        return pos, 0
    teams = ['E', 'W', 'N', 'S'] if k >= 4 else None
    dist = {D: None for D in DIRS}       # exact wall distance once known
    i = 0
    while True:
        r = 2 ** i
        cap = {}
        if teams:                          # four teams in parallel, 2r rounds
            for D in DIRS:
                steps = 0
                p = v
                while steps < r and has_port(p, D):   # local port test only
                    p = (p[0] + DIRS[D][0], p[1] + DIRS[D][1]); steps += 1
                cap[D] = steps if steps < r else None  # None: >= r
            T += 2 * r
        else:                              # whole group, sequentially, <= 8r rounds
            for D in DIRS:
                steps = 0
                p = v
                while steps < r and has_port(p, D):
                    p = (p[0] + DIRS[D][0], p[1] + DIRS[D][1]); steps += 1
                cap[D] = steps if steps < r else None
                T += 2 * steps
        d = {D: (cap[D] if cap[D] is not None else r) for D in DIRS}
        nodes = ball_nodes(d, r)
        if len(nodes) >= k:
            t = min(t for t in range(r + 1) if len(ball_nodes(d, t)) >= k)
            targets = ball_nodes(d, t)[:k]
            # agent of rank j walks x first then y; a monotone path stays in the rectangle
            for j, (dx, dy) in enumerate(targets):
                p = v
                for _ in range(abs(dx)):
                    q = (p[0] + (1 if dx > 0 else -1), p[1]); assert inside(q); p = q
                for _ in range(abs(dy)):
                    q = (p[0], p[1] + (1 if dy > 0 else -1)); assert inside(q); p = q
                pos[j] = p
            T += t                          # all walks run in parallel, longest = t
            return pos, T
        i += 1


def main(MAXS):
    worst4 = worst = 0.0
    cases = 0
    for W in range(1, MAXS + 1):
        for H in range(1, MAXS + 1):      # both orientations
            for x in range(W):
                for y in range(H):
                    for k in range(1, W * H + 1):
                        pos, T = run(W, H, (x, y), k)
                        assert len(set(pos)) == k and all(0 <= a < W and 0 <= b < H for a, b in pos)
                        rs = r_star(W, H, (x, y), k)
                        assert T >= rs
                        if rs:
                            worst = max(worst, T / rs)
                            if k >= 4:
                                worst4 = max(worst4, T / rs)
                        assert T <= 9 * rs
                        cases += 1
    print(f"grids up to {MAXS}x{MAXS}: {cases} instances OK; "
          f"max T/r* = {worst:.3f} (all k), {worst4:.3f} (k>=4)")


def thin(H=30):
    """Thin grids W in {1,2,3,5}, H = 30, both orientations, three roots, all k."""
    worst = 0.0
    cases = 0
    for W in (1, 2, 3, 5):
        for (X, Y, roots) in ((W, H, [(0, 0), (W // 2, H // 2), (W - 1, 7)]),
                              (H, W, [(0, 0), (H // 2, W // 2), (7, W - 1)])):
            for v in roots:
                for k in range(1, X * Y + 1):
                    pos, T = run(X, Y, v, k)
                    assert len(set(pos)) == k and all(0 <= a < X and 0 <= b < Y for a, b in pos)
                    rs = r_star(X, Y, v, k)
                    assert rs <= T <= 9 * rs
                    if rs:
                        worst = max(worst, T / rs)
                    cases += 1
    print(f"thin grids W in {{1,2,3,5}}, H = {H}, both orientations: {cases} instances OK; "
          f"max T/r* = {worst:.3f}")


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
    thin()
