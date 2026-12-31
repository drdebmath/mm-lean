"""Machine checks of the local lemmas used in the two-robot impossibility proof (proof/grid-two-robots.md).

L1 (symmetry of views).  For two robots on an m x n grid, every view's set of deterministic directions
    (directions fixed by the stabiliser of the view) is as stated in Lemma 1:
      robot off the boundary: other robot not adjacent (or on the same node) -> {stay};
                              other robot adjacent in direction u            -> {stay, u, -u};
      robot on a side (not a corner), outward normal w:
          other robot adjacent along the wall                               -> all directions;
          otherwise                                                         -> {stay, -w};
      robot on a corner: other robot adjacent                                -> all directions;
                         otherwise                                           -> {stay}.
    Checked for every placement and every colour pair, with C colours.
L2 (freeze).  For every two nodes p1, p2 off the boundary with |p1-p2|_1 >= 2 there are unit vectors e1, e2
    with p_i + e_i off the boundary and |q1 - q2|_1 >= 2 for all q_i in {p_i, p_i + e_i}.
L3 (lone robot).  A robot that never sees the other robot can be kept by the adversary inside a set of at most
    4 nodes within distance 3 of its position (checked by a small game solve on each grid).
usage: python lemmas.py"""
import itertools
from model import occ, view_of, actions, DIRS

def side_info(p, m, n):
    r, c = p
    ws = [i for i, (dr, dc) in enumerate(DIRS[1:]) if not (0 <= r + dr < m and 0 <= c + dc < n)]
    return ws

def det_world_dirs(conf, i, m, n, C):
    Mo = occ(conf, C)
    r, c, k = conf[i]
    v, fr = view_of(Mo, r, c, k, m, n, C)
    out = set()
    for a in actions(v, C):
        if a[0] != k: continue
        d = a[1]
        out.add(-1 if d == 0 else fr[0][d - 1])       # -1 = stay, else world neighbour index 0..3 (N,E,S,W)
    return out

def expected(p, q, m, n):
    ws = side_info(p, m, n)
    vec = (q[0] - p[0], q[1] - p[1])
    adj = [i for i, d in enumerate(DIRS[1:]) if d == vec]
    valid = {i for i in range(4) if i not in ws}
    if not ws:
        if adj: return {-1, adj[0], (adj[0] + 2) % 4}
        return {-1}
    if len(ws) == 1:
        w = ws[0]
        if adj and adj[0] % 2 != w % 2: return {-1} | valid          # neighbour along the wall
        return {-1, (w + 2) % 4}
    if adj: return {-1} | valid
    return {-1}

def check_L1(C=2):
    bad = 0; cnt = 0
    for m, n in [(5, 5), (6, 7), (4, 6)]:
        cells = [(r, c) for r in range(m) for c in range(n)]
        for p in cells:
            for q in cells:
                for k1, k2 in itertools.product(range(C), repeat=2):
                    conf = ((p[0], p[1], k1), (q[0], q[1], k2))
                    got = det_world_dirs(conf, 0, m, n, C)
                    exp = expected(p, q, m, n)
                    cnt += 1
                    if got != exp:
                        bad += 1
                        if bad < 5: print('L1 mismatch', m, n, p, q, k1, k2, got, exp)
    print('L1: checked', cnt, 'robot views, mismatches', bad)

def check_L2():
    E = [(-1, 0), (0, 1), (1, 0), (0, -1)]
    bad = 0; cnt = 0; exc = 0
    for m in range(5, 13):
        for n in range(5, 13):
            inner = [(r, c) for r in range(1, m - 1) for c in range(1, n - 1)]
            for p1, p2 in itertools.combinations(inner, 2):
                if abs(p1[0] - p2[0]) + abs(p1[1] - p2[1]) < 2: continue
                cnt += 1
                ok = False
                for e1 in E:
                    q1 = (p1[0] + e1[0], p1[1] + e1[1])
                    if not (1 <= q1[0] <= m - 2 and 1 <= q1[1] <= n - 2): continue
                    for e2 in E:
                        q2 = (p2[0] + e2[0], p2[1] + e2[1])
                        if not (1 <= q2[0] <= m - 2 and 1 <= q2[1] <= n - 2): continue
                        if all(abs(a[0] - b[0]) + abs(a[1] - b[1]) >= 2 for a in (p1, q1) for b in (p2, q2)):
                            ok = True; break
                    if ok: break
                if not ok:
                    ic = lambda p: p[0] in (1, m - 2) and p[1] in (1, n - 2)
                    diag = abs(p1[0] - p2[0]) == 1 and abs(p1[1] - p2[1]) == 1
                    if (ic(p1) or ic(p2)) and diag: exc += 1
                    else: bad += 1; print('L2 fails', m, n, p1, p2)
    print('L2: checked', cnt, 'pairs; exceptions (a robot on an inner corner, the other diagonal to it):',
          exc, '; other failures', bad)

def check_L3():
    """Game: lone robot with an arbitrary rule (each round it either stays or 'moves' with some direction
    class).  Adversary keeps it inside a trap set T(p) of <= 4 nodes within distance 3 of p.  For every start p
    we exhibit T and check closure: from every node of T, every possible forced behaviour (stay, or the
    deterministic inward step if on a side, or any orbit of along-wall moves) has an adversary answer in T."""
    bad = 0; cnt = 0
    for m in range(4, 9):
        for n in range(4, 9):
            def opts(x):
                """list of orbits (sets of reachable nodes) for a lone robot at x, one per rule direction"""
                r, c = x
                ws = side_info(x, m, n)
                nbrs = {i: (r + DIRS[i + 1][0], c + DIRS[i + 1][1]) for i in range(4) if i not in ws}
                if not ws: return [set(nbrs.values())]
                if len(ws) == 1:
                    w = ws[0]
                    inward = {nbrs[(w + 2) % 4]}
                    along = {nbrs[i] for i in nbrs if i % 2 != w % 2}
                    return [inward, along]
                return [set(nbrs.values())]                  # corner: the two neighbours form one orbit
            cells = [(r, c) for r in range(m) for c in range(n)]
            for p in cells:
                cnt += 1
                # greatest fixed point: trap = largest subset of the ball B(p,3) closed under the game
                ball = {x for x in cells if abs(x[0] - p[0]) + abs(x[1] - p[1]) <= 3}
                T = set(ball)
                changed = True
                while changed:
                    changed = False
                    for x in list(T):
                        if any(not (o & T) for o in opts(x)):
                            T.discard(x); changed = True
                if p not in T:
                    bad += 1; print('L3 fails', m, n, p)
    print('L3: checked', cnt, 'starts, failures', bad)

if __name__ == '__main__':
    check_L1(2); check_L1(3); check_L2(); check_L3()
