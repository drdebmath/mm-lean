"""k = 5: phase C as written in the report needs t+1 occupied, which fails once the walker
leaves t+1 (m - 2 = 0 fixed singles on the + side).  Suggested fix: orient by 't-1 empty and
t-2..t-(m+1) occupied' only.  This script runs mc_review with that fix."""
import sys, mc_review as M
def phaseC_info(cnt, k):
    n = len(cnt); m = (k - 1) // 2
    towers = [v for v in range(n) if cnt[v] >= 2]
    if len(towers) != 1 or cnt[towers[0]] != 2: return None
    t = towers[0]; sols = []
    for s in (1, -1):
        if cnt[(t - s) % n] != 0: continue
        fixed = [(t - s * i) % n for i in range(2, m + 2)] + [(t + s * i) % n for i in range(1, m - 1)]
        if any(cnt[v] != 1 for v in fixed): continue
        others = [v for v in range(n) if cnt[v] == 1 and v not in fixed]
        if len(others) != 1: continue
        w = others[0]; sols.append((t, s, w, ((w - t) * s) % n))
    if len(sols) != 1: return ('ambiguous', sols)
    return sols[0]
M.phaseC_info = phaseC_info
k = int(sys.argv[1])
for n in map(int, sys.argv[2:]):
    ns, nr, probs, cyc, term, fin = M.check(k, n)
    print(f"k={k} n={n} (fixed C) problems={len(probs)} {probs[:2]} cyclic={cyc} all_final={all(t == fin for t in term)} BC={M.simulate_BC(k, n)}", flush=True)
