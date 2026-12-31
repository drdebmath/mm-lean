"""Small checks for proof/k-async-ssync-separation.md.

Three parts, all small (well under a CPU-minute in total):

  ec   -- Exclusive Centring (EC), three collinear oblivious robots.
          (a) random SSYNC executions with non-rigid (delta) moves: the SSYNC rule never moves two
              robots in one round, respects the first-mover rule, and centres the middle robot;
          (b) the explicit 1-NestA execution of Theorem 2: the far end g is activated once while
              the middle robot m is moving, and both robots move at the same time.
              NOTE (after refereeing): this exercises only the report's own algorithm, so it is
              not evidence for Theorem 2 against all algorithms; see p4_reading.py for the
              referee's threshold algorithm B and the two readings of (P4).
  mlcv -- Monotone Line Convergence (MLCv), two robots on a line, rule "move d/c towards the
          other robot".  Random k-ASYNC schedules (event-based, non-rigid moves, looks during
          moves) with c = 2(k+2): no crossing, distance never increases, distance tends to 0.
          With c = 2 a 1-ASYNC schedule crosses (sanity check that the bound on c matters).
  tf   -- the coordinates used in the corrected proof of TF (Trapezoid Formation) not in 1-NestA.

Run:  .venv/bin/python sim.py
"""
from fractions import Fraction as Fr
import math
import random

# ----------------------------------------------------------------------------------------------
# EC: three robots on a line, positions as numbers (the line is the x-axis).
# ----------------------------------------------------------------------------------------------


def ec_roles(pos):
    """pos: dict name->x. Returns (middle, near_end, far_end, s, L, rho)."""
    order = sorted(pos, key=lambda n: pos[n])
    lo, mid, hi = order
    g1 = pos[mid] - pos[lo]
    g2 = pos[hi] - pos[mid]
    s, L = min(g1, g2), max(g1, g2)
    near, far = (lo, hi) if g1 <= g2 else (hi, lo)
    return mid, near, far, s, L, Fr(s) / Fr(L) if L else Fr(1)


def ec_rule(pos, me):
    """SSYNC algorithm of Theorem 1: destination of robot `me` (None = nil)."""
    mid, near, far, s, L, rho = ec_roles(pos)
    if rho == 1:
        return None
    if rho <= Fr(1, 2):
        if me == mid:
            return (pos[near] + pos[far]) / 2
        return None
    if me == far:  # move towards the middle robot by L - s
        direction = 1 if pos[mid] > pos[far] else -1
        return pos[far] + direction * (L - s)
    return None


def ec_ssync_random(trials=2000, seed=1):
    rnd = random.Random(seed)
    for _ in range(trials):
        xs = sorted(rnd.sample(range(0, 60), 3))
        pos = dict(zip("abc", map(Fr, xs)))
        if ec_roles(pos)[5] == 1:
            continue
        delta = Fr(rnd.randint(1, 8), 4)
        designated = None
        mid, near, far, s, L, rho = ec_roles(pos)
        designated = mid if rho <= Fr(1, 2) else far
        first_mover = None
        order0 = sorted(pos, key=lambda n: pos[n])
        for rnd_no in range(10000):
            active = [n for n in pos if rnd.random() < 0.6] or [rnd.choice(list(pos))]
            dests = {n: ec_rule(pos, n) for n in active}
            movers = [n for n in active if dests[n] is not None and dests[n] != pos[n]]
            assert len(movers) <= 1, "two robots move in one round"
            for n in movers:
                if first_mover is None:
                    first_mover = n
                    assert n == designated, "first-mover rule violated"
                d = dests[n] - pos[n]
                dist = abs(d)
                # non-rigid: the scheduler may stop the robot after delta, at a random point
                if dist > delta and rnd.random() < 0.7:
                    stop = delta + (dist - delta) * Fr(rnd.randint(0, 9), 10)
                    pos[n] = pos[n] + (stop if d > 0 else -stop)
                else:
                    pos[n] = dests[n]
            assert sorted(pos, key=lambda n: pos[n]) == order0, "order changed"
            if ec_roles(pos)[5] == 1:
                break
        else:
            raise AssertionError("did not centre")
    return True


def ec_nesta_counterexample():
    """Theorem 2 with I = (e, m, f) = (0, 1, 4).  Returns a log of the timed execution."""
    pos = {"e": Fr(0), "m": Fr(1), "f": Fr(4)}
    log = []
    # Lemma 3: in I only m has a non-nil move (checked on the concrete rule; the proof is for
    # every algorithm).
    dest_m = ec_rule(pos, "m")
    assert ec_rule(pos, "e") is None and ec_rule(pos, "f") is None and dest_m == 2
    # round 0 of the timed execution: m looks at time 0 and moves at unit speed from 1 to 2
    # during [0, 1].  (For a general algorithm, m moves along some segment that leaves the region
    # rho <= 1/2; here the segment is [1, 2].)
    def m_at(t):
        return Fr(1) + t
    # pick p on the segment with 1/2 < rho < 1: rho(p) = (p-0)/(4-p) for p <= 2
    t_p = Fr(9, 10)  # m at 1.9: s = 1.9, L = 2.1, rho = 19/21
    snap = {"e": Fr(0), "m": m_at(t_p), "f": Fr(4)}
    mid, near, far, s, L, rho = ec_roles(snap)
    assert Fr(1, 2) < rho < 1 and far == "f"
    dest_f = ec_rule(snap, "f")
    assert dest_f is not None and dest_f != snap["f"]
    log.append(f"m: interval [0,1], moves 1 -> 2 at unit speed")
    log.append(f"f: interval [{t_p}, {t_p + Fr(1,20)}], looks at t={t_p}, sees rho={rho},"
               f" destination {dest_f}; moves during ({t_p + Fr(1,40)}, {t_p + Fr(1,20)})")
    # both move on the open interval (t_p + 1/40, t_p + 1/20): exclusion violated.
    log.append("1-NestA: f's interval nested in m's, one activation of f inside m's interval;"
               " e not activated.  m and f move simultaneously -> (P2) violated.")
    return log


# ----------------------------------------------------------------------------------------------
# MLCv under k-ASYNC: event-based simulation on a line.
# ----------------------------------------------------------------------------------------------


def mlcv_kasync(k, c, steps=4000, seed=0, xi=0.3):
    """Random k-ASYNC execution of the rule 'move d/c towards the other robot'.

    Robots 0 (left, moves right) and 1 (right, moves left).  Each cycle: Look (start of the
    activity interval), then a Move phase executed in random pieces, ended by the scheduler at
    any point after a fraction xi of the planned move.  A new Look of robot y is allowed only if,
    for the other robot x currently in a cycle, fewer than k starts of y have occurred in x's
    current interval (and symmetrically the bound is enforced when x starts).
    Returns (crossed, min_distance_ratio, final_distance).
    """
    rnd = random.Random(seed)
    x = [0.0, 1.0]
    d0 = 1.0
    active = [False, False]
    plan = [0.0, 0.0]      # planned displacement (signed)
    done = [0.0, 0.0]      # displacement done in the current cycle
    starts_inside = [0, 0]  # starts_inside[x] = number of starts of the other robot in x's interval
    last_d = d0
    for _ in range(steps):
        choices = []
        for r in (0, 1):
            o = 1 - r
            if not active[r]:
                if not active[o] or starts_inside[o] < k:
                    choices.append(("look", r))
            else:
                choices.append(("move", r))
                if abs(done[r]) >= xi * abs(plan[r]) - 1e-15:
                    choices.append(("end", r))
        ev, r = rnd.choice(choices)
        o = 1 - r
        if ev == "look":
            d = x[1] - x[0]
            plan[r] = (d / c) * (1 if r == 0 else -1)
            done[r] = 0.0
            active[r] = True
            starts_inside[r] = 0
            if active[o]:
                starts_inside[o] += 1
        elif ev == "move":
            rem = plan[r] - done[r]
            step = rem * rnd.choice([0.25, 0.5, 1.0])
            x[r] += step
            done[r] += step
        else:
            active[r] = False
        d = x[1] - x[0]
        if d < 0:
            return True, d, d
        assert d <= last_d + 1e-12, "distance increased"
        last_d = d
    return False, None, x[1] - x[0]


def mlcv_crossing_c2():
    """1-ASYNC schedule with c = 2: both look at d = 1; r moves 1/2; r starts again (the one
    start allowed inside q's interval), sees 1/2 and moves 1/4; q moves 1/2 -> crossing."""
    xr, xq = 0.0, 1.0
    plan_q = (xq - xr) / 2
    xr += (xq - xr) / 2      # r's first move
    xr += (xq - xr) / 2      # r's second cycle (one start inside q's interval)
    xq -= plan_q
    return xq - xr


# ----------------------------------------------------------------------------------------------
# TF coordinates
# ----------------------------------------------------------------------------------------------


def tf_check():
    D, C, A = (0.0, 0.0), (10.0, 0.0), (9.0, 4.0)

    def alpha(B):
        # angle at A between AB and the perpendicular A->A' (downwards), and at B
        def ang(u, v):
            return math.acos((u[0]*v[0] + u[1]*v[1]) / math.hypot(*u) / math.hypot(*v))
        aA = ang((B[0]-A[0], B[1]-A[1]), (0, -1))
        aB = ang((A[0]-B[0], A[1]-B[1]), (0, -1))
        return min(aA, aB)

    def convex(P):
        n = len(P)
        sg = []
        for i in range(n):
            a, b, c = P[i], P[(i+1) % n], P[(i+2) % n]
            sg.append((b[0]-a[0])*(c[1]-b[1]) - (b[1]-a[1])*(c[0]-b[0]))
        return all(s > 0 for s in sg) or all(s < 0 for s in sg)

    rows = []
    for i in range(0, 31):
        h = 1.0 + 3.0 * i / 30
        B = (11.0, h)
        quad = [A, B, C, D]
        sides = [math.dist(quad[j], quad[(j+1) % 4]) for j in range(4)]
        rows.append((h, math.degrees(alpha(B)), convex(quad), max(sides[:2] + sides[3:]) < sides[2]))
    return rows


if __name__ == "__main__":
    print("EC, random SSYNC with delta-moves:", ec_ssync_random())
    for line in ec_nesta_counterexample():
        print("EC 1-NestA:", line)
    for k in (1, 2, 3, 5):
        c = 2 * (k + 2)
        worst = None
        for seed in range(150):
            crossed, _, fin = mlcv_kasync(k, c, seed=seed)
            assert not crossed, (k, seed)
            worst = fin if worst is None else max(worst, fin)
        print(f"MLCv k={k} c={c}: 150 random k-ASYNC runs, no crossing; largest final distance {worst:.2e}")
    print("MLCv c=2, 1-ASYNC schedule: final signed distance", mlcv_crossing_c2(), "(< 0: crossed)")
    rows = tf_check()
    for h, a, cv, cd in rows[::5] + [rows[-1]]:
        print(f"TF: B=(11,{h:.2f}) alpha={a:6.2f} deg convex={cv} CD-longest={cd}")
    assert all(cv and cd for _, _, cv, cd in rows)
