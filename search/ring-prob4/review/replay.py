"""Referee check 2: replay the trap with the independent model (node positions, labelled
robots, original algorithm).  Scheduler: sequential; activate one robot that neighbours the
short hole and tries through its (unique) lmax-hole; on a failed coin, activate it again.
Checks after every instant: Phase I, case 'every robot neighbours an lmax-hole', no tower,
hole multiset {L-1,L,L,L}; counts activations per robot (fairness)."""
import random
from indep import rules, runs

random.seed(12345)
for n in (11, 15, 19, 23):
    L = (n - 3) // 4
    # holes (L-1, L, L, L): r0 at 0, r1 at L, r2 at 2L+1, r3 at 3L+2
    pos = [0, L, 2 * L + 1, 3 * L + 2]
    act = [0] * 4
    moves = 0
    for t in range(40000):
        R = rules(tuple(pos), n, fix=False)
        assert R is not None and len(R) == 4 and all(k == 'try' for k, _ in R.values())
        occ = [0] * n
        for p in pos:
            occ[p] = 1
        hl = sorted(len(h) for h in runs(occ, n, 0))
        assert hl == [L - 1, L, L, L], hl
        # robots with exactly one target (they neighbour the short hole)
        cand = [i for i in range(4) if len(R[i][1]) == 1]
        assert len(cand) == 2
        # on a failed coin re-activate the same robot; after a move, the other candidate
        if t == 0:
            i = cand[0]
        elif not moved:
            i = last
        else:
            i = next(c for c in cand if c != last)
        assert i in cand
        last = i
        act[i] += 1
        moved = random.random() < 0.5
        if moved:
            pos[i] = next(iter(R[i][1]))
            moves += 1
            assert len(set(pos)) == 4
    print('n=%d L=%d activations per robot %s moves %d (no 4-segment, shape kept)'
          % (n, L, act, moves))
