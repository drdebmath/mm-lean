"""AV123RL of [Das2025Triangular] (two robots, colours L, R, F, phi = 1, consistent chirality):
a search for a rule table, and its check on every grid.

Model of `Assemble/GraphRobots.lean` (triModel), as `sweep.py`: nodes (c, r), c < A, r < B,
axial coordinates (c, r - c // 2), unit vectors (+-(1,0), +-(0,1), +-(1,-1)); FSYNC; every robot
gets a frame per round: any rotation, and a mirror bit fixed per robot (frameConsistency =
perRobot).

The algorithm (as the source describes it: "the robot r2 with color F never changes color and
always follows r1"): the follower F moves onto the leader's node every round; the leader (colour
L or R) decides from its view: the direction u of its partner (so its last move a = -u), its
colour, and which of its six neighbours exist.  Written in the leader's frame relative to a and
to the side its colour names (L = counter-clockwise in its own frame), the rule is the same in
every rotated frame, and a mirrored leader with colour L behaves as an unmirrored one with R.
So a run is determined by the grid, the start and the global side s = +-1 that the start
colour names; the table must work for both.

The table maps the pattern E (the set of k in 0..5 such that the neighbour rot^(s k)(a) exists)
to (flip, k): move to rot^(s k)(a) and flip the colour if `flip`.

Usage: av123.py search  |  av123.py check LO HI
"""
import sys

def rot(v, k=1):
    x, y = v
    for _ in range(k % 6):
        x, y = -y, x + y
    return (x, y)

class Grid:
    def __init__(self, A, B):
        self.A, self.B = A, B
        self.ax = {(c, r): (c, r - c // 2) for c in range(A) for r in range(B)}
        self.of_ax = {v: n for n, v in self.ax.items()}

    def step(self, p, d):
        x, y = self.ax[p]
        return self.of_ax.get((x + d[0], y + d[1]))

def pattern(g, p, a, s):
    return frozenset(k for k in range(6) if g.step(p, rot(a, s * k)) is not None)

import os
# the leader walk after round 0 of the Lean program (both robots start L on (1,0), (1,1); the
# one on (1,0) turns F): leader on (1,1), last move (0,1); `AV123_START=paper` for (0,1)
START = ((0, 1), (0, 1)) if os.environ.get("AV123_START") == "paper" else ((1, 1), (0, 1))
SWEEP = True     # the leader on (0, 1), the follower on (0, 0): a = (0, 1)

def run(g, table, s0, limit=None):
    """Simulate; return ('need', key) | ('fail', why) | ('ok', period)."""
    p, a = START
    s = s0
    seen = {}
    visits = []
    t = 0
    limit = limit or 50 * g.A * g.B + 100
    while t <= limit:
        st = (p, a, s)
        if st in seen:
            t0 = seen[st]
            cover = set(visits[t0:])
            if len(cover) < g.A * g.B:
                return ('fail', 'cycle misses %d nodes' % (g.A * g.B - len(cover)))
            return ('ok', t - t0)
        seen[st] = t
        visits.append(p)
        key = pattern(g, p, a, s)
        if key not in table:
            return ('need', key)
        flip, k = table[key]
        if k == 3 or k not in key:
            return ('fail', 'bad move')
        d = rot(a, s * k)
        q = g.step(p, d)
        if SWEEP and d not in ((0, 1), (0, -1)) and \
                not ({p[1], q[1]} & {0, g.B - 1}):
            return ('fail', 'not a column sweep')
        p = q
        a = d
        s = -s if flip else s
        t += 1
    return ('fail', 'no cycle')

GRIDS = [(A, B) for A in range(3, 9) for B in range(3, 9)]

def search():
    best = [None]
    order = [(False, 0), (False, 1), (False, 2), (True, 1), (True, 2), (True, 0),
             (False, 5), (False, 4), (True, 5), (True, 4)]
    nodes = [0]

    def solve(table):
        nodes[0] += 1
        for (A, B) in GRIDS:
            g = Grid(A, B)
            for s0 in (1, -1):
                res = run(g, table, s0)
                if res[0] == 'fail':
                    return None
                if res[0] == 'need':
                    key = res[1]
                    for flip, k in order:
                        if k in key and k != 3:
                            table[key] = (flip, k)
                            out = solve(table)
                            if out is not None:
                                return out
                            del table[key]
                    return None
        return dict(table)

    sys.setrecursionlimit(10000)
    t = solve({})
    print('search nodes', nodes[0])
    return t

def show(table):
    for key in sorted(table, key=lambda k: sorted(k)):
        print(sorted(key), '->', table[key])

if __name__ == '__main__':
    if sys.argv[1] == 'search':
        t = search()
        if t is None:
            print('NO TABLE')
        else:
            show(t)
            import json
            json.dump([[sorted(k), v] for k, v in t.items()], open(sys.argv[2], 'w'))
    else:
        import json
        t = {frozenset(k): tuple(v) for k, v in json.load(open(sys.argv[2]))}
        lo, hi = int(sys.argv[3]), int(sys.argv[4])
        bad = 0
        for A in range(lo, hi + 1):
            for B in range(lo, hi + 1):
                for s0 in (1, -1):
                    res = run(Grid(A, B), t, s0)
                    if res[0] != 'ok':
                        bad += 1
                        print('FAIL', A, B, s0, res)
        print('checked %d..%d, failures %d' % (lo, hi, bad))
