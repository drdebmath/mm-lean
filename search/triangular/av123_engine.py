"""Independent check of the AV123RL table in the engine's terms (no reduction): every robot
reads its view in its own frame (a rotation chosen at random in every round, and a mirror bit
fixed per robot: frameConsistency = perRobot), computes its move in that frame, and the move is
mapped back.  The follower (colour F) moves to its partner; the leader (L or R) applies the
table of `av123.py` in its frame (L names the counter-clockwise side of its own frame).

Checks on every grid A x B, 3 <= A, B <= HI, all four mirror pairs, several random rotation
sequences: the partner is always adjacent, no tower, every node is visited by the leader in
every window of P rounds (P the period of av123.py's reduced run), for 4 windows.

Usage: av123_engine.py TABLE.json HI SEEDS
"""
import json, random, sys
from av123 import Grid, rot, run as reduced_run, START

def mirror(v):
    return (v[1], v[0])

def to_local(f, v):
    t, m = f
    return rot(mirror(v) if m else v, t)

def to_global(f, v):
    t, m = f
    w = rot(v, -t)
    return mirror(w) if m else w

UNITS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

def main():
    table = {frozenset(k): tuple(v) for k, v in json.load(open(sys.argv[1]))}
    hi, seeds = int(sys.argv[2]), int(sys.argv[3])
    bad = 0
    runs = 0
    for A in range(3, hi + 1):
        for B in range(3, hi + 1):
            g = Grid(A, B)
            for mL in (False, True):
                for mF in (False, True):
                    # the reduced run's side: L = ccw in the leader's frame
                    s0 = -1 if mL else 1
                    res = reduced_run(g, table, s0)
                    assert res[0] == 'ok', (A, B, s0, res)
                    P = res[1]
                    for seed in range(seeds):
                        rng = random.Random(seed * 7919 + A * 31 + B)
                        lead, foll, colL = START[0], (START[0][0], START[0][1] - 1), 'L'
                        visited_windows = []
                        cur = set()
                        T = 4 * P + 2 * A * B + 10
                        ok = True
                        for t in range(T):
                            fL = (rng.randrange(6), mL)
                            fF = (rng.randrange(6), mF)
                            # adjacency and no tower
                            dgl = (g.ax[foll][0] - g.ax[lead][0], g.ax[foll][1] - g.ax[lead][1])
                            if dgl not in UNITS:
                                ok = False; print('NOT ADJ', A, B, mL, mF, seed, t); break
                            # leader's view in its frame
                            u = to_local(fL, dgl)
                            a = (-u[0], -u[1])
                            sigma = 1 if colL == 'L' else -1
                            E = frozenset(k for k in range(6)
                                          if g.step(lead, to_global(fL, rot(a, sigma * k))) is not None)
                            flip, k = table[E]
                            dL = to_global(fL, rot(a, sigma * k))
                            # follower: move to the partner, in its frame
                            uf = to_local(fF, (-dgl[0], -dgl[1]))
                            dF = to_global(fF, uf)
                            nl, nf = g.step(lead, dL), g.step(foll, dF)
                            if nl is None or nf is None or nl == nf:
                                ok = False; print('BAD MOVE', A, B, mL, mF, seed, t); break
                            lead, foll = nl, nf
                            if flip:
                                colL = 'R' if colL == 'L' else 'L'
                            cur.add(lead)
                            if (t + 1) % P == 0:
                                visited_windows.append(len(cur)); cur = set()
                        runs += 1
                        if not ok or any(w < A * B for w in visited_windows[1:]):
                            bad += 1
                            print('FAIL', A, B, mL, mF, seed, visited_windows)
    print('runs %d, failures %d' % (runs, bad))

main()
