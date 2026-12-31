"""Find Phase I configurations from which the adversary keeps the robots away from a
4-segment with positive probability (min reach probability < 1), for each n."""
import sys
from solve import build

def minreach(S, T, iters=20000):
    P = {g: (1.0 if T[g] is None else 0.0) for g in S}
    for _ in range(iters):
        ch = 0
        for g in S:
            if T[g] is None: continue
            v = min(sum(p * P[s] for p, c, s in a) for a in T[g])
            ch = max(ch, abs(v - P[g])); P[g] = v
        if ch < 1e-13: break
    return P

if __name__ == '__main__':
    for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        S, T = build(n)
        P = minreach(S, T)
        bad = [g for g in S if P[g] < 1 - 1e-9]
        print(n, len(S), 'bad:', len(bad), bad[:8], flush=True)
