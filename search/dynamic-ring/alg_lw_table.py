import sys
sys.path.insert(0, '.')
from alg_lw_check import check
for n in range(3, int(sys.argv[1]) + 1):
    unsafe = [W for W in range(1, 3 * n + 1) if check(n, W)]
    print(f"n={n}: unsafe W = {unsafe}")
