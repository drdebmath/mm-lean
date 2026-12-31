"""Trace the 30-view perpetual table found_6_10 (search/grid-perpetual-local) to see its sweep.
Read-only use of ../grid-perpetual-local/sim.py."""
import sys
sys.path.insert(0, '../grid-perpetual-local')
import sim
def load(path):
    T = {}
    for e in open(path).read().strip().split(';'):
        a = [int(x) for x in e.split(',')]
        T[tuple(a[:4])] = (a[4], a[5])
    return T
if __name__ == '__main__':
    T = load('../grid-perpetual-local/found_6_10.txt')
    m, n, c = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    steps = int(sys.argv[4])
    x = (1, c, 0, 1, c + 1, 1)
    for t in range(steps):
        v0, _ = sim.view(m, n, x, 0); v1, _ = sim.view(m, n, x, 1)
        print(t, x[:3], x[3:], v0, T.get(v0), v1, T.get(v1))
        x = sim.step(m, n, x, T)
