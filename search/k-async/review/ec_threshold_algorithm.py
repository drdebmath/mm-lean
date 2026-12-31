"""Referee counterexample to Theorem 2 of proof/k-async-ssync-separation.md as stated
("EC not in 1-NestA, even with rigid moves").

Algorithm B ("stop on the threshold"), three collinear robots, only ratios used:
  rho < 1/2      : the middle robot m moves to the point X where rho = 1/2 (towards the far end);
                   everybody else stays;
  1/2 <= rho < 1 : the far end moves towards m by L - s (to the centred position);
                   everybody else stays;   (note: at rho = 1/2 exactly, D(C) = m, yet the FAR END
                   moves -- allowed by (P4), because D changes as soon as the far end leaves)
  rho = 1        : stay.
Invariant: at every time at most one robot holds a pending non-nil move, and the configuration
changes only through that robot.  m's whole path lies in {rho < 1/2} up to its endpoint X;
the far end's path lies in {rho > 1/2} after its starting point.  So nobody ever sees a
configuration that hands the role to another robot while someone is moving.

This file runs random event-level ASYNC executions (fully asynchronous: looks during moves,
arbitrary interleaving, unbounded activations), with rigid moves and with delta-non-rigid
moves, in exact arithmetic, and checks (P1)-(P4) of EC literally:
  P1 order and line; P2 via the stronger invariant "at most one robot with remaining motion";
  P3 centred in finitely many events; P4: whenever D(current) == D(C_0) (that is, before tau),
  every robot other than D(C_0) is at its initial position.
It also shows that with xi-rigid moves (xi < 1) Algorithm B fails (P3): m approaches X forever.
"""
from fractions import Fraction as Fr
import random


def roles(p):
    o = sorted(range(3), key=lambda i: p[i])
    lo, mid, hi = o
    g1, g2 = p[mid] - p[lo], p[hi] - p[mid]
    s, L = min(g1, g2), max(g1, g2)
    near, far = (lo, hi) if g1 <= g2 else (hi, lo)
    return mid, near, far, s, L, s / L


def D(p):
    mid, near, far, s, L, rho = roles(p)
    if rho == 1:
        return None
    return mid if rho <= Fr(1, 2) else far


def alg_B(snap, me):
    mid, near, far, s, L, rho = roles(snap)
    if rho == 1:
        return snap[me]
    if rho < Fr(1, 2):
        if me != mid:
            return snap[me]
        # X: gaps s' and L' = 2 s' with s' + L' = s + L  ->  s' = (s+L)/3 from the near end
        sgn = 1 if snap[far] > snap[near] else -1
        return snap[near] + sgn * (s + L) / 3
    if me != far:
        return snap[me]
    sgn = 1 if snap[mid] > snap[far] else -1
    return snap[far] + sgn * (L - s)


def run(seed, mode, max_events=20000):
    rnd = random.Random(seed)
    while True:
        xs = sorted(rnd.sample(range(0, 40), 3))
        p = [Fr(x) for x in xs]
        if roles(p)[5] != 1:
            break
    if rnd.random() < 0.2:          # sometimes start exactly on the threshold rho = 1/2
        p = [Fr(0), Fr(1), Fr(3)]
    p0 = list(p)
    order0 = sorted(range(3), key=lambda i: p[i])
    D0 = D(p)
    delta = Fr(1, 7)
    active = [False] * 3
    dest = [None] * 3
    start = [None] * 3
    for ev in range(max_events):
        # invariant behind P2: at most one robot with remaining motion
        pending = [i for i in range(3) if active[i] and dest[i] != p[i]]
        assert len(pending) <= 1, ("two pending movers", seed, ev)
        # P4
        if D0 is not None and D(p) == D0:
            for i in range(3):
                if i != D0:
                    assert p[i] == p0[i], ("P4 violated", seed, ev)
        # P1
        assert sorted(range(3), key=lambda i: p[i]) == order0, ("order", seed)
        if roles(p)[5] == 1 and not any(active):
            return ev
        i = rnd.randrange(3)
        if not active[i]:
            dest[i] = alg_B(list(p), i)
            start[i] = p[i]
            active[i] = True
        else:
            rem = dest[i] - p[i]
            if rem == 0:
                active[i] = False
                continue
            r = rnd.random()
            if mode == "rigid":
                frac = rnd.choice([Fr(1), Fr(1, 2), Fr(1, 3)])      # move in pieces, seen mid-move
                p[i] += frac * rem
            elif mode == "delta":
                frac = rnd.choice([Fr(1), Fr(1, 2), Fr(1, 3)])
                p[i] += frac * rem
                # delta-non-rigid: the scheduler may end the move once the robot has covered delta
                if r < 0.3 and abs(p[i] - start[i]) >= delta:
                    active[i] = False
            elif mode == "xi":
                # xi-rigid with xi = 1/2: the scheduler always stops at 3/4 of the remaining way
                p[i] += Fr(3, 4) * rem
                active[i] = False
    if mode == "xi":
        return ("rho", roles(p0)[5], roles(p)[5])
    return None


if __name__ == "__main__":
    for mode in ("rigid", "delta"):
        evs = [run(s, mode) for s in range(400)]
        assert all(e is not None for e in evs), mode
        print(f"Algorithm B, ASYNC, {mode} moves: 400 random executions, (P1)-(P4) hold, all centred "
              f"(max events {max(evs)})")
    res = [run(s, "xi", 3000) for s in range(50)]
    stuck = [r for r in res if isinstance(r, tuple) and r[1] < Fr(1, 2)]
    assert all(r[2] < Fr(1, 2) for r in stuck)
    print(f"Algorithm B, xi-rigid (scheduler stops every move at 3/4 of the way): in all {len(stuck)} "
          f"runs from rho < 1/2, rho is still < 1/2 after 3000 events (max "
          f"{max(float(r[2]) for r in stuck):.12f}); rho -> 1/2, so (P3) fails, as expected")
