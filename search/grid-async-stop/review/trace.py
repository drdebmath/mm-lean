"""Print the rule sequence and configurations of the referee's implementation (to compare with Section 4.1)."""
import sys, indep4 as I
m, n = int(sys.argv[1]), int(sys.argv[2])
conf = I.INIT; t = 0
while True:
    occ = I.occupancy(conf)
    en = [(i, o) for i in range(4) for o in [I.options(conf, i, m, n, occ)] if o]
    if not en: print(t, 'TERMINAL', sorted(occ.items())); break
    i, o = en[0]; name, nc, wm = next(iter(o))
    conf = I.step(conf, i, nc, wm); t += 1
    print(t, name, sorted(I.occupancy(conf).items()))
