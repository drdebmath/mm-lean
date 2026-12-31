"""Check of marker_walker.py: on every odd x odd grid with sides 5..MAX, a start
(a run heading north) whose execution is eventually periodic and covers every node in
its period; no scheduler choice is ever used, no tower is ever formed, and no two
robots ever swap along an edge (so the execution is also one of the exclusive model
of [Bramas2023Chirality]).  Also reports the grids with an even side."""
import sys, time
import marker_walker as M
MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 21
t0 = time.time()
bad = []
for m in range(4, MAX + 1):
    for n in range(4, MAX + 1):
        found = None
        for y in range(n):
            r = M.run(m, n, [((m - 1, y), 0), ((m - 2, y), 1)])
            if not r: continue
            pre, per, cov, ch, hist = r
            if len(cov) != m * n or ch: continue
            tower = any(c[0][0] == c[1][0] for c in hist)
            swap = any(hist[i][0][0] == hist[i+1][1][0] and hist[i][1][0] == hist[i+1][0][0]
                       for i in range(len(hist) - 1)) or (
                hist[-1][0][0] == hist[pre][1][0] and hist[-1][1][0] == hist[pre][0][0])
            if tower or swap: continue
            found = (y, pre, per); break
        odd = m % 2 == 1 and n % 2 == 1
        if odd and found is None: bad.append((m, n))
        if not odd and found is not None: print('even side explored', m, n, found)
        if odd and m == n: print(m, n, 'start column', found[0], 'period', found[2])
print('odd x odd grids not explored:', bad)
print('time %.1fs' % (time.time() - t0))
