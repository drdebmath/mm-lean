"""Exhaustive adversary check of the landmark window (LW) primitive.

Ring Z_n, landmark at node 0. Two agents, each with a global direction (+1/-1).
Window [0, 2W): an agent that is not at the landmark tries to move in its direction every round;
on reaching the landmark it stops there (stays in the node) until the end of the window.
At time W an agent that is not stopped and was blocked in round W-1 reverses.
Adversary: removes at most one edge per round (only the edges the agents try matter).
Co-location (both at the same node) is detected and counts as a loss for the adversary.
The adversary wins iff at time 2W neither agent is at the landmark and no co-location happened.
"""
import sys
from functools import lru_cache

def check(n, W):
    @lru_cache(maxsize=None)
    def adv_wins(t, pa, da, sa, pb, db, sb, bla, blb):
        if pa == pb:
            return False                      # co-location detected
        if t == W:
            if not sa and bla: da = -da
            if not sb and blb: db = -db
            bla = blb = False
        if t == 2 * W:
            return (not sa) and (not sb)
        ea = (pa if da == 1 else (pa - 1) % n) if not sa else None
        eb = (pb if db == 1 else (pb - 1) % n) if not sb else None
        choices = {None}
        if ea is not None: choices.add(ea)
        if eb is not None: choices.add(eb)
        for r in choices:
            ma = (not sa) and ea != r
            mb = (not sb) and eb != r
            npa = (pa + da) % n if ma else pa
            npb = (pb + db) % n if mb else pb
            nsa = sa or npa == 0
            nsb = sb or npb == 0
            nbla = (not sa) and not ma
            nblb = (not sb) and not mb
            if adv_wins(t + 1, npa, da, nsa, npb, db, nsb, nbla, nblb):
                return True
        return False

    bad = []
    for pa in range(n):
        for pb in range(n):
            if pa == pb: continue
            for da in (1, -1):
                for db in (1, -1):
                    if adv_wins(0, pa, da, pa == 0, pb, db, pb == 0, False, False):
                        bad.append((pa, da, pb, db))
    return bad

if __name__ == "__main__":
    for n in range(3, int(sys.argv[1]) + 1):
        # smallest W for which the adversary never wins
        Wmin = None
        for W in range(1, 3 * n + 2):
            if not check(n, W):
                Wmin = W
                break
        ok2n = not check(n, 2 * n)
        print(f"n={n}: smallest W with no adversary win = {Wmin}; W=2n safe: {ok2n}")
