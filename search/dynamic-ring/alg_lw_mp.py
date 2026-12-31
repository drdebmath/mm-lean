"""LW check with the meeting protocol: a non-landmark node meeting (both arrive in the same round from
opposite sides) costs one round in which both stay, then both continue; a catch configuration (one blocked
on a port, the other arriving) or any meeting at the landmark ends the game in the agents' favour.
Co-located starts with port contention are included. Adversary wins iff at 2W neither is at the landmark."""
import sys
from functools import lru_cache

def make(n, W):
    @lru_cache(maxsize=None)
    def adv(t, pa, da, sa, pb, db, sb, bla, blb, stay):
        if t == W:
            if not sa and bla: da = -da
            if not sb and blb: db = -db
        if t == 2 * W:
            return (not sa) and (not sb)
        if stay:                                   # meeting-protocol round: both stay
            return adv(t + 1, pa, da, sa, pb, db, sb, False, False, False)
        ea = None if sa else (pa if da == 1 else (pa - 1) % n)
        eb = None if sb else (pb if db == 1 else (pb - 1) % n)
        outs = []
        if pa == pb and ea is not None and ea == eb:   # contention (co-located start)
            outs = [(True, False), (False, True)]       # blocked winner would be a catch: excluded
        else:
            for r in {None, ea, eb}:
                outs.append(((ea is not None) and ea != r, (eb is not None) and eb != r))
        for ma, mb in outs:
            npa = (pa + da) % n if ma else pa
            npb = (pb + db) % n if mb else pb
            nstay = False
            if npa == npb and not (pa == pb and not ma and not mb):
                if npa == 0: continue                  # meeting at the landmark: agents' win
                if ma and mb: nstay = True             # node meeting: one stay round
                else: continue                         # catch configuration: agents' win
            if adv(t + 1, npa, da, sa or npa == 0, npb, db, sb or npb == 0,
                   (not sa) and not ma, (not sb) and not mb, nstay):
                return True
        return False
    return adv

def unsafe(n, W):
    adv = make(n, W)
    for pa in range(n):
        for pb in range(n):
            if pa == pb == 0: continue
            for da in (1, -1):
                for db in (1, -1):
                    if adv(0, pa, da, pa == 0, pb, db, pb == 0, False, False, False):
                        return (pa, da, pb, db)
    return None

for n in range(3, int(sys.argv[1]) + 1):
    bad = [W for W in range(1, 3 * n + 1) if unsafe(n, W)]
    print(f"n={n}: max unsafe W = {max(bad) if bad else 0}; W=2n ok: {unsafe(n, 2*n) is None}")
