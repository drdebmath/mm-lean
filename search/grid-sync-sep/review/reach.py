"""Referee check 2: exhaustive reachability against EVERY algorithm at once (positions only).

Over-approximation of all algorithms and all frame choices: in a single-robot round the active
robot may stay or move to ANY empty neighbour, except that an isolated robot (4 empty
neighbours, no wall: the real grid is much larger than the window) may only stay or move to a
strictly L-inf-farther neighbour (the adversary of Theorem 1).  Colours are irrelevant because
the non-isolated choices are unrestricted.  Activation order is arbitrary (a superset of
round-robin).  Exclusivity: never move onto an occupied node.

Under-approximation: robots stay inside the window |x|,|y| <= W (no moves out of it).

For each R we start from ALL exclusive configurations with every robot at L-inf > R (inside the
window) and compute the reachable set; we report whether u = (0,0) is reachable and the largest
number of robots ever in Q_d, and check the invariant P(j) of the report (D = 2n).
Control run: if isolated robots may move inward, u becomes reachable.
"""
import sys, itertools, time

def run(n, R, W, constrained=True):
    side = 2 * W + 1
    cells = [(x, y) for x in range(-W, W + 1) for y in range(-W, W + 1)]
    idx = {c: i for i, c in enumerate(cells)}
    Linf = [max(abs(x), abs(y)) for x, y in cells]
    nbr = []
    for (x, y) in cells:
        nbr.append([idx.get((x + a, y + b)) for a, b in ((1, 0), (0, 1), (-1, 0), (0, -1))])
    outer = [i for i in range(len(cells)) if Linf[i] > R]
    seen = set()
    stack = []
    for comb in itertools.combinations(outer, n):
        s = comb
        seen.add(s); stack.append(s)
    maxin = [0] * (W + 1)
    while stack:
        s = stack.pop()
        occ = set(s)
        for d in range(W + 1):
            c = sum(1 for p in s if Linf[p] <= d)
            if c > maxin[d]: maxin[d] = c
        for k, p in enumerate(s):
            nb = nbr[p]
            # isolation is judged in the infinite grid: a missing window cell is empty, not a wall
            iso = all(q is None or q not in occ for q in nb)
            for q in nb:
                if q is None or q in occ: continue
                if constrained and iso and Linf[q] <= Linf[p]: continue
                t = tuple(sorted(s[:k] + (q,) + s[k + 1:]))
                if t not in seen:
                    seen.add(t); stack.append(t)
    return len(seen), maxin

if __name__ == "__main__":
    for (n, W, Rs) in [(1, 6, range(0, 4)), (2, 9, range(0, 7)), (3, 7, range(2, 7))]:
        for R in Rs:
            t0 = time.time()
            N, maxin = run(n, R, W)
            D = 2 * n
            reach_u = maxin[0] > 0
            Pj = all(maxin[D - 2 * j] <= n - j for j in range(n + 1)) if R >= D else None
            print(f"n={n} W={W} start outside Q_{R}: states={N} u reachable={reach_u} "
                  f"max robots in Q_d (d=0..{min(W,D+2)}) = {maxin[:D+3]} P(j) holds={Pj} "
                  f"[{time.time()-t0:.1f}s]", flush=True)
    for n in (1, 2):
        N, maxin = run(n, 2 * n, 2 * n + 3, constrained=False)
        print(f"control n={n}, isolated robots unconstrained: u reachable={maxin[0] > 0}")
