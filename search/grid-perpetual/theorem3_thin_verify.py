"""Independent check of the completed table found by theorem3_thin.c (SLIDE=1 UNFIX=64, log
theorem3_thin_unfix6.log), with the simulator of marker_walker.py through the relational rule of
theorem3_verify.py (canonical-view model of Assemble/LuminousGridPerpetual.lean; scheduler choices
at symmetric views reported).

The table: the 13 views of the broad-run table, with ONE change, plus 18 new views.
Designated starts (m <= n rows x columns; for m > n the start is rotated by a quarter turn):
  min side 2: a tower of two colour-0 robots on the corner (0,0);
  min side 3: colour 0 on (0,0), colour 0 on (1,1);
  min side >= 4: colour 1 on (0,0), colour 0 on (0,3)  (the start of the broad-run table).
With -excl: the exclusive completion NEW_EXCL, same starts except min side 2: colour 0 on (0,0) and
colour 0 on (1,0) (on 2 x 2: on (0,0) and (0,1)); then a grid also fails if a tower or an edge swap occurs.
For every m x n with lo <= m, n <= hi: run from the designated start until a configuration repeats;
report the pre-period, period, coverage of the period, scheduler choices, towers and edge swaps,
and the views met that are outside the table (must be none)."""
import sys, time
import theorem3_verify as V
M = V.M

OLD = dict(V.TABLE)
NEW = {
    (0, 0, 0, 0): (1, 0),                      # free, colour 0: stay, become 1
    (0, 2, 0, 0): (1, 2), (0, 2, 0, 1): (0, 2), (0, 2, 1, 0): (1, 4), (0, 2, 1, 1): (1, 2),
    (1, 0, 0, 0): (0, 1), (1, 0, 1, 0): (1, 3),
    (1, 1, 0, 0): (0, 1), (1, 1, 0, 1): (0, 0), (1, 1, 1, 0): (0, 1),
    (1, 2, 0, 0): (0, 2), (1, 2, 0, 1): (0, 3), (1, 2, 1, 0): (0, 0), (1, 2, 1, 1): (1, 1),
    (1, 3, 0, 0): (0, 1), (1, 3, 0, 1): (0, 1), (1, 3, 1, 0): (0, 2), (1, 3, 1, 1): (1, 2),
    (1, 4, 0, 0): (0, 0), (1, 4, 0, 1): (0, 1), (1, 4, 1, 0): (1, 3),
    (2, 0, 0, 0): (1, 2), (2, 0, 1, 0): (0, 1),
    (2, 1, 0, 0): (0, 1), (2, 1, 0, 1): (0, 0), (2, 1, 1, 0): (1, 1),
    (2, 2, 0, 1): (0, 1), (2, 2, 1, 1): (1, 1),
    (2, 3, 0, 0): (1, 0), (2, 3, 0, 1): (0, 0), (2, 3, 1, 0): (1, 0),
}
# the EXCLUSIVE completion (theorem3_thin.c with EXCL=1 SLIDE=1 UNFIX=64, log theorem3_thin_excl_unfix6.log):
# no tower, no edge swap, from the designated starts below (option -excl)
NEW_EXCL = {
    (0, 0, 0, 0): (1, 0),
    (0, 2, 0, 0): (1, 2), (0, 2, 0, 1): (0, 2), (0, 2, 1, 0): (1, 4), (0, 2, 1, 1): (1, 2),
    (1, 0, 0, 0): (0, 1), (1, 0, 1, 0): (1, 3),
    (1, 2, 0, 0): (0, 2), (1, 2, 0, 1): (0, 3), (1, 2, 1, 0): (0, 0), (1, 2, 1, 1): (1, 1),
    (1, 3, 0, 0): (1, 0), (1, 3, 0, 1): (0, 1), (1, 3, 1, 0): (0, 2), (1, 3, 1, 1): (1, 2),
    (1, 4, 0, 1): (0, 1), (1, 4, 1, 0): (1, 3),
    (2, 0, 0, 0): (1, 2), (2, 0, 1, 0): (0, 1),
    (2, 2, 0, 0): (0, 0), (2, 2, 0, 1): (0, 1), (2, 2, 1, 1): (1, 1),
    (2, 3, 0, 0): (0, 1), (2, 3, 0, 1): (0, 1), (2, 3, 1, 0): (0, 1),
}
EXCL = '-excl' in sys.argv
if EXCL:
    NEW = NEW_EXCL
V.TABLE.clear(); V.TABLE.update(NEW)


def start(m, n):
    a, b = min(m, n), max(m, n)
    if EXCL and a == 2: s = [((0, 0), 0), ((0, 1), 0)] if b == 2 else [((0, 0), 0), ((1, 0), 0)]
    elif a == 2: s = [((0, 0), 0), ((0, 0), 0)]
    elif a == 3: s = [((0, 0), 0), ((1, 1), 0)]
    else: s = [((0, 0), 1), ((0, 3), 0)]
    if m > n:   # rows m, columns n: quarter turn of the a x b start, (r, c) -> (c, a - 1 - r)
        s = [((c, a - 1 - r), col) for ((r, c), col) in s]
    return s


if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    changed = {k: (OLD[k], NEW.get(k)) for k in OLD if NEW.get(k) != OLD[k]}
    print('used views changed:', changed)
    print('views added:', len([k for k in NEW if k not in OLD]), '; table size', len(NEW))
    t0 = time.time(); bad = []; stats = {}
    for m in range(lo, hi + 1):
        for n in range(lo, hi + 1):
            V.UNDEF.clear()
            pre, per, cov, ch, hist = M.run(m, n, start(m, n))
            tower = any(c[0][0] == c[1][0] for c in hist[pre:])
            tower_any = any(c[0][0] == c[1][0] for c in hist)
            swap = any(hist[i][0][0] == hist[i + 1][1][0] and hist[i][1][0] == hist[i + 1][0][0] and hist[i][0][0] != hist[i][1][0]
                       for i in range(len(hist) - 1))
            ok = len(cov) == m * n and not ch and not V.UNDEF and (not EXCL or (not tower_any and not swap))
            if not ok: bad.append((m, n))
            if min(m, n) <= 6 or m == n or not ok:
                print(m, n, 'start', start(m, n), 'pre-period', pre, 'period', per, 'covered', len(cov), '/', m * n,
                      'choices', len(ch), 'tower on cycle', tower, 'tower ever', tower_any, 'swap', swap,
                      'undefined views met', sorted(V.UNDEF))
            sys.stdout.flush()
    print('grids not explored from the designated start:', bad)
    print('time %.1fs' % (time.time() - t0))
