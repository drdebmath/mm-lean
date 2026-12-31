"""LW check including co-located starts (both agents at the same non-landmark node at time 0).
At time 0 with a common node and the same physical direction there is port contention: the adversary
chooses the winner; the loser counts as blocked; a blocked winner means a catch (co-location: adversary loses).
Any later co-location is detected (adversary loses). Adversary wins iff at 2W neither is at the landmark."""
import sys
from functools import lru_cache

def make(n, W):
    @lru_cache(maxsize=None)
    def adv(t, pa, da, sa, pb, db, sb, bla, blb):
        if pa == pb and t > 0:
            return False
        if t == W:
            if not sa and bla: da = -da
            if not sb and blb: db = -db
        if t == 2 * W:
            return (not sa) and (not sb)
        ea = None if sa else (pa if da == 1 else (pa - 1) % n)
        eb = None if sb else (pb if db == 1 else (pb - 1) % n)
        outcomes = []
        if t == 0 and pa == pb and ea is not None and ea == eb:     # contention for the same port
            for winner in ('a', 'b'):
                for removed in (False, True):
                    if removed:
                        continue                                    # blocked winner = catch: detected
                    if winner == 'a':
                        outcomes.append((True, False))
                    else:
                        outcomes.append((False, True))
        else:
            for r in {None, ea, eb}:
                outcomes.append(((ea is not None) and ea != r, (eb is not None) and eb != r))
        for ma, mb in outcomes:
            npa = (pa + da) % n if ma else pa
            npb = (pb + db) % n if mb else pb
            if adv(t + 1, npa, da, sa or npa == 0, npb, db, sb or npb == 0,
                   (not sa) and not ma, (not sb) and not mb):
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
                    if adv(0, pa, da, pa == 0, pb, db, pb == 0, False, False):
                        return (pa, da, pb, db)
    return None

for n in range(3, int(sys.argv[1]) + 1):
    bad = [W for W in range(1, 3 * n + 1) if unsafe(n, W)]
    print(f"n={n}: unsafe W = {bad[-3:] if bad else []} (max {max(bad) if bad else 0}); W=2n ok: {unsafe(n, 2*n) is None}")
