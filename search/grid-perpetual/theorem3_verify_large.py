"""The table of theorem3_verify.py from the one start robot colour 1 on the NW corner (0,0),
robot colour 0 on (0,3): on every m x n in the given range, the run is eventually periodic;
report period, coverage of the period, scheduler choices, towers, swaps."""
import sys, time
import theorem3_verify as V
M = V.M
lo, hi = int(sys.argv[1]), int(sys.argv[2])
t0 = time.time(); bad = []
for m in range(lo, hi + 1):
    for n in range(lo, hi + 1):
        if '-sq' in sys.argv and m != n: continue
        start = [((0, 0), 1), ((0, 3), 0)]
        pre, per, cov, ch, hist = M.run(m, n, start)
        cyc = hist[pre:]
        tower = any(c[0][0] == c[1][0] for c in hist)
        swap = any(hist[i][0][0] == hist[i + 1][1][0] and hist[i][1][0] == hist[i + 1][0][0] for i in range(len(hist) - 1))
        ok = len(cov) == m * n and not ch and not tower and not swap
        if not ok: bad.append((m, n))
        if m == n or not ok:
            print(m, n, 'pre-period', pre, 'period', per, 'covered', len(cov), '/', m * n, 'choices', len(ch), 'tower', tower, 'swap', swap)
print('grids not explored from this start:', bad)
print('time %.1fs' % (time.time() - t0))
