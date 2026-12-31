import sys
from macro2 import summary
from validate_local import load
T = load(sys.argv[1])
worst = []
for m in range(4, 25):
    row = []
    for n in range(4, 25):
        x = (m // 2, n // 2 - 1, 0, m // 2, n // 2, 1)
        t0, P, segs = summary(T, m, n, x)
        # gaps between pair segments, cyclic over the period
        cyc = [s for s in segs if s[0] >= t0]
        g = max([cyc[i + 1][0] - (cyc[i][0] + cyc[i][1]) for i in range(len(cyc) - 1)] + [0])
        row.append(g - (m + n))
        worst.append((g - 2 * max(m, n), m, n, g, P))
    print(m, ' '.join('%3d' % v for v in row))
print('max gap - 2max(m,n):', max(worst))
