"""Referee's independent exhaustive check of randomized 2-robot algorithms (model M2).
View of a robot = short distance m. Supports: m < n/2: subset of {S, T(toward), W(away)};
m = n/2: subset of {S, M}. Scheduler SEQ or FSYNC. Correct iff safe and no fair end component
avoiding (robot 0 on node 0)."""
import sys, os, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from indep import fair_ec

def nonempty(xs): return [frozenset(s) for r in range(1, len(xs) + 1) for s in itertools.combinations(xs, r)]

def outcomes(c, i, n, R):
    p, q = c[i], c[1 - i]; d = (q - p) % n; m = min(d, n - d)
    res = []
    for a in R[m]:
        if a == 'S': res.append((0,))
        elif a == 'M': res.append((1, -1))
        else:
            tow = 1 if d < n - d else -1
            res.append((tow,) if a == 'T' else (-tow,))
    return res

def correct(n, R, sched):
    configs = [c for c in itertools.product(range(n), repeat=2) if c[0] != c[1]]
    G = {}
    subsets = [(0,), (1,)] if sched == 'seq' else [(0, 1)]
    for c in configs:
        al = []
        for A in subsets:
            succ = []
            for ch in itertools.product(*[outcomes(c, i, n, R) for i in A]):
                alts = set()
                for disp in itertools.product(*ch):
                    new = list(c)
                    for i, d in zip(A, disp): new[i] = (c[i] + d) % n
                    if new[0] == new[1]: return False
                    if len(A) == 2 and disp[0] and disp[1] and new[0] == c[1] and new[1] == c[0]: return False
                    alts.add(tuple(new))
                alts = sorted(alts)
                if len(alts) == 1: succ.append(alts[0])
                else:
                    node = ('s', c, A, ch); G[node] = [(frozenset(), [t]) for t in alts]; succ.append(node)
            al.append((frozenset(A), succ))
        G[c] = al
    # fair_ec expects labels covering {0,1,2}; relabel robot sets for k=2 by adding dummy 2
    G2 = {u: [(A | {2} if A else A, s) for A, s in al] for u, al in G.items()}
    return fair_ec(G2, lambda u: u[0] != 's' and u[0] == 0) is None

if __name__ == '__main__':
    sched = sys.argv[1]
    for n in map(int, sys.argv[2:]):
        t = time.time()
        ms = range(1, n // 2 + 1)
        choices = [nonempty(['S', 'M']) if 2 * m == n else nonempty(['S', 'T', 'W']) for m in ms]
        tot = 0; good = []
        for combo in itertools.product(*choices):
            R = dict(zip(ms, combo)); tot += 1
            if correct(n, R, sched): good.append({m: ''.join(sorted(s)) for m, s in R.items()})
        print('n=%d %s: %d algorithms, %d correct %s (%.1fs)' % (n, sched, tot, len(good), good[:3], time.time() - t), flush=True)
