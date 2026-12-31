"""Referee's independent solver for Lemma 3 (landmark window) and Lemma 4 (flag certificate).

Semantics are written from the paper's model (Sec. 2.1) and the report's rules 1-4 + protocols N/L/C,
independently of the author's code.  Ring Z_n, landmark at node 0.  Physical directions +1/-1.
State at a Look: positions, physical directions, port (None or the physical direction of the port held),
whether the attempt of the previous round failed, whether co-located at the previous Look, whether a
protocol-N stay round is pending.  The adversary removes at most one edge per round (any edge; only
edges that agents try to cross matter, so it picks one of those or none) and resolves port contention
(an agent already holding the port wins).  All initial configurations allowed: any positions (not at the
landmark), any directions, any held ports, co-located starts with any prior co-location flag and any
pending protocol-N round.

Lemma 3 game: the adversary wins iff no agent stands at the landmark at any Look 0..2W, no catch
configuration is ever seen (that would start PC), and both stay in BASE.
"""
import sys
from functools import lru_cache
sys.setrecursionlimit(100000)


def solve_lw(n, W):
    @lru_cache(maxsize=None)
    def adv(t, pa, da, qa, fa, pb, db, qb, fb, coprev, pendN):
        # Look at time t
        if pa == 0 or pb == 0:
            return False                      # someone at the landmark: parked (or a meeting)
        co = pa == pb
        if co and ((qa is None) != (qb is None)):
            return False                      # catch configuration -> PC
        if t == W:                            # rule 2
            if fa: da = -da
            if fb: db = -db
        if t == 2 * W:
            return True
        stay = pendN
        npend = False
        if co and qa is None and qb is None and not coprev and not pendN:
            stay = True                       # protocol N: this round both stay
        # actions
        if stay:
            return adv(t + 1, pa, da, None, False, pb, db, None, False, co, False)
        wa, wb = da, db                       # both attempt
        outs = []
        if co and wa == wb:
            if qa == wa:
                winners = ['a']
            elif qb == wb:
                winners = ['b']
            else:
                winners = ['a', 'b']
            for w in winners:
                e = (pa if wa == 1 else (pa - 1) % n)
                for blocked in (False, True):
                    if w == 'a':
                        outs.append((('blk' if blocked else 'mv'), 'lost'))
                    else:
                        outs.append((('lost'), ('blk' if blocked else 'mv')))
        else:
            ea = pa if wa == 1 else (pa - 1) % n
            eb = pb if wb == 1 else (pb - 1) % n
            for r in {None, ea, eb}:
                outs.append(('blk' if ea == r else 'mv', 'blk' if eb == r else 'mv'))
        for oa, ob in outs:
            npa = (pa + wa) % n if oa == 'mv' else pa
            npb = (pb + wb) % n if ob == 'mv' else pb
            nqa = wa if oa == 'blk' else None
            nqb = wb if ob == 'blk' else None
            if adv(t + 1, npa, da, nqa, oa != 'mv', npb, db, nqb, ob != 'mv', co, False):
                return True
        return False

    bad = None
    for pa in range(1, n):
        for pb in range(1, n):
            for da in (1, -1):
                for db in (1, -1):
                    for qa in (None, da):
                        for qb in (None, db):
                            if pa == pb and qa is not None and qb is not None:
                                continue
                            cos = (False, True) if pa == pb else (False,)
                            for coprev in cos:
                                for pend in ((False, True) if (pa == pb and qa is None and qb is None and coprev) else (False,)):
                                    if adv(0, pa, da, qa, False, pb, db, qb, False, coprev, pend):
                                        return (pa, da, qa, pb, db, qb, coprev, pend)
    return bad


def lemma4(n, W, cap=None):
    """Exhaustive search over all adversaries for the full window (parking, protocols N, L with flags,
    freezing).  Whenever a landmark meeting at a Look in [W, 2W] has flags (1,1), check that the nodes
    visited during [W, Look] by the two agents cover the ring.  Returns number of (1,1) meetings seen
    and violations."""
    seen = set()
    stats = {'cert': 0, 'viol': 0, 'flags10': 0, 'flags00': 0}
    stack = []
    full = (1 << n) - 1
    for pa in range(n):
        for pb in range(n):
            for da in (1, -1):
                for db in (1, -1):
                    stack.append((0, pa, da, None, False, False, 0, pb, db, None, False, False, 0, pa == pb, False, 0))
    while stack:
        st = stack.pop()
        if st in seen:
            continue
        seen.add(st)
        (t, pa, da, qa, fa, ka, phia, pb, db, qb, fb, kb, phib, coprev, pendN, vis) = st
        # Look
        if t >= W:
            vis |= (1 << pa) | (1 << pb)
        co = pa == pb
        if co and ((qa is None) != (qb is None)):
            continue                          # PC
        if t == W:
            if not ka and fa: da = -da; phia = 1
            if not kb and fb: db = -db; phib = 1
        if co and pa == 0 and qa is None and qb is None and (not coprev) and t >= 1:
            # landmark meeting (new co-location at the landmark) -> protocol L ; flag stage
            fla = phia if t >= W else 0
            flb = phib if t >= W else 0
            if fla == 1 and flb == 1:
                stats['cert'] += 1
                if vis != full:
                    stats['viol'] += 1
                    print('VIOLATION', n, W, st)
            elif fla + flb == 1:
                stats['flags10'] += 1
            else:
                stats['flags00'] += 1
            continue                          # roles fixed afterwards; Lemma 4 concerns only this
        if t == 2 * W:
            continue
        if pa == 0 and qa is None: ka = True
        if pb == 0 and qb is None: kb = True
        if pa == 0: ka = True
        if pb == 0: kb = True
        stay = pendN
        if co and qa is None and qb is None and not coprev and not pendN and pa != 0:
            stay = True
        acts = []
        if stay:
            stack.append((t + 1, pa, da, None, False, ka, phia, pb, db, None, False, kb, phib, co, False, vis))
            continue
        wa = None if ka else da
        wb = None if kb else db
        outs = []
        if co and wa is not None and wa == wb:
            winners = ['a'] if qa == wa else (['b'] if qb == wb else ['a', 'b'])
            for w in winners:
                for blk in (False, True):
                    outs.append(('blk' if blk else 'mv', 'lost') if w == 'a' else ('lost', 'blk' if blk else 'mv'))
        else:
            ea = None if wa is None else (pa if wa == 1 else (pa - 1) % n)
            eb = None if wb is None else (pb if wb == 1 else (pb - 1) % n)
            for r in {None, ea, eb}:
                outs.append(('stay' if wa is None else ('blk' if ea == r else 'mv'),
                             'stay' if wb is None else ('blk' if eb == r else 'mv')))
        for oa, ob in outs:
            npa = (pa + wa) % n if oa == 'mv' else pa
            npb = (pb + wb) % n if ob == 'mv' else pb
            stack.append((t + 1, npa, da, wa if oa == 'blk' else None, oa in ('blk', 'lost'), ka, phia,
                          npb, db, wb if ob == 'blk' else None, ob in ('blk', 'lost'), kb, phib, co, False, vis))
    return stats, len(seen)


if __name__ == '__main__':
    mode = sys.argv[1]
    N = int(sys.argv[2])
    if mode == 'lw':
        for n in range(3, N + 1):
            unsafe = [W for W in range(1, 2 * n + 3) if solve_lw(n, W) is not None]
            mx = max(unsafe) if unsafe else 0
            print(f"n={n}: largest W where the adversary keeps both off the landmark = {mx} (2n-{2*n-mx});"
                  f" W=2n safe: {solve_lw(n, 2*n) is None}; W=2n+1 safe: {solve_lw(n, 2*n+1) is None}", flush=True)
    else:
        for n in range(3, N + 1):
            for W in sorted({max(1, n - 2), n, 2 * n}):
                print(n, W, lemma4(n, W), flush=True)
