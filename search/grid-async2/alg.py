"""Two robots, three colours (F, L, R), visibility phi = 2, common chirality.
Sequential ("caterpillar") version of Bramas-Lafourcade-Devismes V^one_32, as sketched in
their Section 7.2: the leader moves only when the follower is adjacent, the follower moves only
when the leader is at distance two, onto the leader's previous node.

decide(view) is written with relative vectors and the rotations left/right only, so it is
rotation-equivariant by construction (checked again in check.py).
view = (own colour, {offset: colour} of robots within distance 2, frozenset of missing offsets
within distance 2).  Returns (move vector or None, new colour)."""

def left(v):  return (-v[1], v[0])      # counter-clockwise quarter turn
def right(v): return (v[1], -v[0])
def neg(v):   return (-v[0], -v[1])
def add(a, b): return (a[0] + b[0], a[1] + b[1])
UNITS = [(1, 0), (0, 1), (-1, 0), (0, -1)]

def side(c, g):  return left(g) if c == 'L' else right(g)
def flip(c):     return 'R' if c == 'L' else 'L'

def decide(view):
    me, robots, missing = view
    if len(robots) != 1:
        return (None, me)
    (d, other), = robots.items()
    dist = abs(d[0]) + abs(d[1])
    if me in 'LR':                       # leader
        if other != 'F' or dist != 1:
            return (None, me)
        g = neg(d)                       # heading: away from the follower
        s = side(me, g)
        if neg(s) in missing:            # P: just turned onto a new line: leave the wall
            return (s, flip(me))
        if g not in missing:             # S: straight
            return (g, me)
        if s not in missing:             # T: turn towards the turn side
            return (s, me)
        return (neg(s), flip(me))        # C: corner, switch phase
    # follower
    if other not in 'LR' or dist != 2:
        return (None, me)
    if d[0] == 0 or d[1] == 0:           # straight, distance 2
        return ((d[0] // 2, d[1] // 2), me)
    a, b = (d[0], 0), (0, d[1])
    cands = set()
    for g, o in ((a, b), (b, a)):
        if side(other, g) == o and add(g, g) in missing:        # after T or C
            cands.add(g)
        if side(flip(other), g) == o and neg(o) in missing:     # after P
            cands.add(g)
    if len(cands) == 1:
        return (cands.pop(), me)
    if len(cands) > 1:
        raise RuntimeError('ambiguous follower view %r' % (view,))
    return (None, me)
