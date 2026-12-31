import random, math, sys
from sim import random_tree, run, h_k
rng = random.Random(int(sys.argv[1]))
ph2 = exact = viol = 0; N = int(sys.argv[2]); worst=0
for _ in range(N):
    n = rng.randint(2, int(sys.argv[3])); kind = rng.choice(["path","star","broom","caterpillar","deep","rand"])
    adj = random_tree(n, kind, rng); root = rng.randrange(n); k = rng.randint(1, n)
    T, ag = run(adj, root, k, rng)
    assert len({a.pos for a in ag}) == k
    hk = h_k(adj, root, k); S = math.isqrt(k); S += (S*S < k)
    if k >= 2 and hk <= S:
        exact += (T == hk*hk)
        assert T == hk*hk, (T, hk, k)
    elif k >= 2:
        ph2 += 1; assert T == S*(S+1) + 2*k - 2, (T, k)
        worst = max(worst, T/k)
    if k >= 2:
        assert T <= 4*min(hk*hk, k), (T, hk, k)
        if hk > S: viol += (T > hk*hk)
print("trials", N, "phase-2 runs", ph2, "exact h_k^2 runs", exact, "max T/k in phase 2", round(worst,3), "phase-2 runs with T > h_k^2 (old literal bound false)", viol)
