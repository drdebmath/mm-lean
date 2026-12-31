# compare word5 with algo5 on every configuration of rings n in argv
import sys, itertools
import algo5, word5
for n in map(int, sys.argv[1:]):
    bad = 0
    for c in itertools.combinations(range(n), 5):
        S = frozenset(c); r = algo5.rule(S, n)
        a = sorted(c); g = tuple((a[(i+1) % 5] - a[i] - 1) % n for i in range(5))
        # robot i (word) = a[i]; gap g[i] follows a[i] in + direction
        exp = set()
        for x, ts in r.items():
            for t in ts:
                S2 = sorted((S - {x}) | {t}); exp.add(word5.canon(tuple((S2[(i+1)%5]-S2[i]-1) % n for i in range(5))))
        got = set(word5.canon(h) for h in word5.succ(g))
        # also compare robot/direction exactly
        m1 = set((a[i], (a[i] + d) % n) for i, d in word5.moves(g))
        m2 = set((x, t) for x, ts in r.items() for t in ts)
        if m1 != m2: bad += 1
    print(n, "mismatches", bad)
