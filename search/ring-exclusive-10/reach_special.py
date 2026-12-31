import sys, mc, explore as X, rules
X.K = 7
for n in map(int, sys.argv[1:]):
    N = n - 7
    states = set(X.canon(g) for g in mc.comps(N, 7))
    hits = []
    for g in states:
        if X.is_block(g) or rules.special(g): continue
        for mvs, h in mc.ssync_succ(X.lexmax_movers(g), g, 7):
            if h is None: hits.append(('tower', g)); continue
            if not X.is_block(h) and rules.special(X.canon(h)): hits.append((g, mvs, X.canon(h)))
    print(n, len(hits), hits[:8])
