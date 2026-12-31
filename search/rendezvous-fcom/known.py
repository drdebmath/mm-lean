"""Sanity checks: Masuzawa-Sudo-Wada 6-colour (full ASYNC) and 4-colour (CM-atomic)."""
import sys, time
from sim import Model, explore, KEEP

def six():
    I, C, M, N = 0, (1, 2, 3), 4, 5
    alg = {}
    for k in range(3):
        alg[(I, k)] = (C[k], 'S')
        alg[(M, k)] = (KEEP, 'S')
        alg[(N, k)] = (M, 'O')
        for j in range(3):
            d = (k - j) % 3
            alg[(C[j], k)] = [(M, 'H'), (M, 'O'), (N, 'S')][d]
    return alg

def four():
    I, C = 0, (1, 2, 3)
    alg = {}
    for k in range(3):
        alg[(I, k)] = (C[k], 'O')
        for j in range(3):
            d = (k - j) % 3
            alg[(C[j], k)] = [(C[(j + 1) % 3], 'H'), (KEEP, 'O'), (KEEP, 'S')][d]
    return alg

if __name__ == '__main__':
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    for name, alg in (('six', six()), ('four', four())):
        md = Model(3, K=K)
        for units in md.unit_pairs:
            t = time.time()
            r = explore(md, alg, units, limit=50000)
            print(name, units, r[0], r[1] if r[0] != 'bad' else sorted(r[1]), round(time.time() - t, 2))
