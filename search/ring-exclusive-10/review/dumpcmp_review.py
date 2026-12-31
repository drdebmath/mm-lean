"""Compare peel.c's 'dump' rule with the referee's own gap-level rule (peel_review.rule),
for any odd K: python dumpcmp_review.py PEEL_BINARY K N"""
import sys, subprocess, peel_review as P
binary, K, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
out = subprocess.run([binary, str(K), '1', 'dump', str(N)], capture_output=True, text=True).stdout
bad = tot = 0
for line in out.splitlines():
    left, right = line.split(':')
    g = tuple(map(int, left.split()))
    cmoves = sorted(tuple(map(int, t.split(','))) for t in right.split())
    E = P.rule(g)
    if E is None: continue        # periodic word
    mine = sorted((r, d) for r, ds in E for d in ds)
    tot += 1
    if mine != cmoves:
        bad += 1
        if bad < 4: print('mismatch', g, cmoves, mine)
print('K', K, 'N', N, 'words', tot, 'mismatches', bad)
