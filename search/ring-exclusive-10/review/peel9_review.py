"""Referee: peel lemma for K = 9 (horizon T = 7) by direct enumeration of symmetric X-blocked
words of each sum N (independent Python rule).  python peel9_review.py N1 N2"""
import sys, peel_review as P
K, T = 9, 7
def words(N):
    H = (K - 1) // 2
    def rec(i, rem, acc):
        if i == H:                      # middle gap g[H] takes the rest
            yield acc + [rem]; return
        for x in range(rem // 2 + 1):
            yield from rec(i + 1, rem - 2 * x, acc + [x])
    for half in rec(1, N, [0]):
        g = half + half[-2::-1]
        yield tuple(g)
for N in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    if N % 3 == 0: continue            # 3 | n: periodic words possible, outside the claim
    fails = [g for g in words(N) if not P.is_block(g) and not P.tree_ok(g, T)]
    print('N', N, 'fails', fails, flush=True)
