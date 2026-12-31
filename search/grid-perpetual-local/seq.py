import sys
from sim import step, view
from validate_local import load
T = load('found_6_10.txt')
R, C = int(sys.argv[1]), int(sys.argv[2]); x = tuple(map(int, sys.argv[3].split(','))); N = int(sys.argv[4])
for t in range(N + 1):
    print(t, x, [view(R, C, x, i)[0] for i in range(2)], [T.get(view(R, C, x, i)[0]) for i in range(2)])
    x = step(R, C, x, T)
