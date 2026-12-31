"""Referee checks of Lemmas B1, B2, B3 and of the 'one enabled robot' claim, using indep.py."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from indep import gaps, actions

def cyc_gaps(c, n):
    return gaps(c, 0, +1, n)

def classes(g, n):
    """membership of the cyclic gap triple g (up to rotation/reflection) in Berard's classes."""
    reps = set()
    for r in range(3):
        h = g[r:] + g[:r]
        reps.add(h); reps.add(tuple(reversed(h)))
    out = set()
    for (x, y, z) in reps:
        if (x, y, z) == (0, 2, n - 5): out.add('L1')
        if (x, y, z) == (1, n - 6, 2): out.add('L2')
        if (x, y, z) == (3, 0, n - 6): out.add('L3')
        if y == 0 and 4 <= x < z: out.add('A')
        if x == z and x > 0 and x != y: out.add('B')          # y = 0 allowed, as in Def. 9
        if 0 < x < z < y and (x, z) != (1, 2): out.add('C')
        if (x, y, z) == (0, 0, n - 3): out.add('D')
        if (x, y, z) == (0, 1, n - 4): out.add('E')
        if x == y == z: out.add('P')
    return out

def run(n):
    bad = []
    configs = list(itertools.permutations(range(n), 3))
    for c in configs:
        g = cyc_gaps(c, n); cl = classes(g, n)
        if len(cl) != 1: bad.append(('classification', c, cl))
        acts = [actions(c, i, n) for i in range(3)]
        en = [i for i in range(3) if acts[i] != [(0,)]]
        if cl == {'D'}:
            if len(en) != 2: bad.append(('D enabled', c, en))
        elif cl == {'P'}:
            if len(en) != 3: bad.append(('P enabled', c, en))
        elif len(en) != 1: bad.append(('enabled', c, cl, en))
        if cl != {'P'}:
            for A in [s for r in (1, 2, 3) for s in itertools.combinations(range(3), r)]:
                for ch in itertools.product(*[acts[i] for i in A]):
                    for disp in itertools.product(*ch):
                        new = list(c)
                        for i, d in zip(A, disp): new[i] = (c[i] + d) % n
                        if len(set(new)) == 3 and classes(cyc_gaps(tuple(new), n), n) == {'P'}:
                            bad.append(('returns to P', c, A, disp))
        else:
            # Lemma B3: single mover gives (x-1, x, x+1) up to symmetry
            x = n // 3 - 1
            for i in range(3):
                for d in (1, -1):
                    new = list(c); new[i] = (c[i] + d) % n
                    gg = sorted(cyc_gaps(tuple(new), n))
                    if gg != [x - 1, x, x + 1]: bad.append(('B3', c, i, d, gg))
    return bad

if __name__ == '__main__':
    for n in map(int, sys.argv[1:]):
        b = run(n)
        print(n, 'OK' if not b else b[:5], flush=True)
