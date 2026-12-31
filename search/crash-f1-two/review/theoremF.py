"""The adversary of Theorem F (crash-terminating-colours-f1.md §4.5) applied to PAIRS.
Line execution: T = first time the diameter exceeds 33 (g = 12, k = 4); N0 = L + 2T + 2g + 2phi.
At time T crash the robot at p1 (outer robot of the left pair) and run to termination."""
import refsim
from refsim import make_rules
rules = make_rules(['0GW', '0WG', 'GWW'])
def line_positions(t):  # fault-free formula (F), valid on the line for all t
    return [-t, -t + 1, t + 2, t + 3]
T = next(t for t in range(100) if line_positions(t)[3] - line_positions(t)[0] > 33)
p = line_positions(T); gap = list(range(p[1] + 1, p[2]))
visited_before_T = set(range(-T, 2)) | set(range(2, T + 4))
print('T =', T, 'positions', p, 'gap arc', gap[0], '..', gap[-1], '(', len(gap), 'nodes); gap nodes visited before T:',
      sum(1 for x in gap if x in visited_before_T))
N0 = 4 + 2 * T + 24 + 2
bad = []
for n in range(N0, N0 + 140):
    pos = [0, 1, 2, 3]; col = ['G', 'W', 'W', 'G']; vis = set(pos); t = 0
    while True:
        crashed = {0} if t >= T else set()
        occ = refsim.occupancy(n, pos, col)
        opts = [refsim.options(rules, n, pos, col, j, occ) for j in range(4)]
        if t >= T and not any(opts[j] for j in range(4) if j not in crashed): break
        for j in range(4):
            if j not in crashed and opts[j]:
                pos[j] = (pos[j] + opts[j][0][2]) % n; vis.add(pos[j])
        t += 1
    if len(vis) != n: bad.append(n)
    if n in (N0, 100):
        print('n =', n, ': terminated at', t, 'visited', len(vis), 'of', n, 'final positions', pos)
print('rings N0..N0+139 with an unvisited node:', bad or 'none')
