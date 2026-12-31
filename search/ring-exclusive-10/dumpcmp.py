"""Compare peel.c's rule (dump mode) with rules.rule_star on every word of sum N."""
import sys, subprocess, explore as X, rules
from math import gcd
K = int(sys.argv[1]); X.K = K
for N in map(int, sys.argv[2:]):
    if gcd(N + K, K) != 1: continue
    out = subprocess.run(['./peel', str(K), '1', 'dump', str(N)], capture_output=True, text=True).stdout
    bad = 0; cnt = 0
    for line in out.strip().split('\n'):
        w, mv = line.split(':')
        g = tuple(map(int, w.split()))
        c = sorted(tuple(map(int, t.split(','))) for t in mv.split())
        p = sorted(rules.rule_star(g)); cnt += 1
        if c != p: bad += 1
    print(K, N, cnt, 'disagreements', bad)
