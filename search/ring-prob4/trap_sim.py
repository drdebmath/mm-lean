"""Explicit fair sequential schedule that keeps the ORIGINAL Phase I (FIX=0) away from a
4-segment forever, from holes (L-1, L, L, L), n = 4L+3.  Labelled robots; the schedule
always activates the robot at the 'left' end of the short hole (it tries to move through
its other, longest, hole); on a failed coin it activates the same robot again."""
import random, os
os.environ['FIX'] = '0'
from phase1 import enabled, apply
random.seed(1)
for L in range(2, 11):
    n = 4 * L + 3
    g = (L - 1, L, L, L)          # robot r_i between gaps g_{i-1} and g_i
    act = [0] * 4; moves = 0
    for step in range(20000):
        en = {e[0]: e for e in enabled(g)}
        assert en is not None and len(en) == 4          # still Phase I, case 4(c)
        j = g.index(L - 1)                               # short hole between r_j and r_{j+1}
        i = j                                            # r_j: left end of the short hole
        _, kind, dirs = en[i]
        assert kind == 'try' and dirs == (-1,)           # it tries through its left (max) hole
        act[i] += 1
        if random.random() < 0.5:
            g = apply(g, [(i, -1)]); moves += 1
            assert sorted(g) == [L - 1, L, L, L]
    print('n =', n, 'activations per robot', act, 'moves', moves, 'final gaps', g)
