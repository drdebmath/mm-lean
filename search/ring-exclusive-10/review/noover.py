"""Run mc_review with the overrides disabled (sanity: plain R* should fail at n = 10, 13)."""
import sys, mc_review as M
M.override = lambda cnt, k: None
k = int(sys.argv[1])
for n in map(int, sys.argv[2:]):
    ns, nr, probs, cyc, term, fin = M.check(k, n)
    print(f"k={k} n={n} NO OVERRIDES problems={len(probs)} {probs[:2]} cyclic_nodes={cyc} terminals={len(term)}", flush=True)
