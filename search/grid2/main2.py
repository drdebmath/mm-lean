"""Main phase of a 3-robot, 2-colour algorithm (colours W = 0, K = 1), for columns 1..n-1.

Roles: marker X on the north wall just west of the column being swept; follower F (W) and leader L (K)
shuttle down and up the column.  Marker colour timeline: K while the pair is away; when the tower {W,K}
forms next to it, the tower shifts east and the marker steps onto the tower's old node, turning W; the tower
then sees a W neighbour and splits (K goes south); at the descent start the marker sees the follower W next to
it and turns K again.

rule(view) is defined on canonical views of model.py; it returns None for views outside the main phase.
"""
from model import NONE_KEY
W, K = 0, 1
WC, KC, TWK = (1, 0), (0, 1), (1, 1)
def opp(i): return (i + 2) % 4

def rule(v):
    own, me = v[0], v[1]
    cells = list(v[2:])
    walls = [i for i in range(4) if cells[i] == NONE_KEY]
    occd = [i for i in range(4) if cells[i] != NONE_KEY and sum(cells[i]) > 0]
    def nb(ms): return [i for i in occd if cells[i] == ms]
    if me == TWK:                                   # tower {W,K}
        if len(occd) == 1 and nb(KC):               # arrival tower next to marker K: shift away from it
            d = opp(nb(KC)[0])
            if d in walls: return (own, 0)          # NE corner: done
            return (own, d + 1)
        if len(occd) == 1 and nb(WC):               # post-shift tower next to marker W: split
            if own == W: return (W, 0)
            ds = [opp(w) for w in walls if cells[opp(w)] != NONE_KEY and sum(cells[opp(w)]) == 0]
            if len(ds) == 1: return (K, ds[0] + 1)
            return None
        return None
    if sum(me) == 3:                                # final 3-tower
        return (own, 0)
    if sum(me) != 1: return None
    if own == W:
        if len(occd) == 1 and nb(KC):               # follow the leader
            return (W, nb(KC)[0] + 1)
        if len(occd) == 2 and len(nb(KC)) == 1 and len(nb(WC)) == 1 and walls:
            return (W, nb(KC)[0] + 1)               # descent start: follower beside the marker (W)
        if len(occd) == 1 and nb(TWK) and walls:    # marker W beside the post-shift tower
            return (W, 0)
        if len(occd) == 1 and nb(WC) and walls:
            return (K, 0)                           # marker beside follower at descent start: turn K
        if len(occd) == 0: return (W, 0)
        return None
    if own == K:
        if len(occd) == 1 and nb(WC):               # leader with follower behind
            a = nb(WC)[0]
            if opp(a) in walls: return (K, a + 1)   # far wall: swap
            return (K, opp(a) + 1)                  # travel
        if len(occd) == 2 and len(nb(WC)) == 1 and len(nb(KC)) == 1 and walls:
            a = nb(WC)[0]
            if opp(a) in walls: return (K, 0)       # arrival at the north wall beside the marker K
            return None
        if len(occd) == 1 and nb(TWK) and walls:    # marker K beside the arrival tower: step onto it, turn W
            return (W, nb(TWK)[0] + 1)
        if len(occd) == 1 and nb(KC) and walls:     # marker K beside the arriving leader
            return (K, 0)
        if len(occd) == 0: return (K, 0)
        return None
    return None

class Table(dict):
    def __init__(self, f, extra=None):
        super().__init__(); self.f = f; self.extra = extra or {}
    def get(self, v, default=None):
        if v in self.extra: return self.extra[v]
        return self.f(v)

if __name__ == '__main__':
    import sys
    from model import simulate, actions
    START = [(0, 0, W), (0, 1, W), (1, 1, K)]
    for m in range(3, 13):
        for n in range(2, 13):
            st, info, used, vis, conf = simulate(START, Table(rule), m, n, 2, full=True)
            miss = {(r, c) for r in range(m) for c in range(n)} - vis
            ok = st in ('OK', 'STOP') and miss == {(r, 0) for r in range(1, m)}
            for u in used:
                a = rule(u)
                assert a in actions(u, 2), (u, a)
            if not ok or (m, n) == (5, 5): print(m, n, st, info, len(used), sorted(miss)[:5], conf)
