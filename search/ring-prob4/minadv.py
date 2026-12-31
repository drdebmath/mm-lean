"""Most favourable scheduler: min over adversary choices of the expected Phase I moves,
then the worst start. Shows the ~2n total is not an artefact of a malicious scheduler."""
import sys
from solve import build
for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1, int(sys.argv[3]) if len(sys.argv) > 3 else 1):
    S, T = build(n)
    V = {g: 0.0 for g in S}
    for it in range(100000):
        d = 0
        for g in S:
            if T[g] is None: continue
            b = min(sum(p * (c + V[s]) for p, c, s in a) for a in T[g] if not all(s == g and c == 0 for p, c, s in a) or True)
            d = max(d, abs(b - V[g])); V[g] = b
        if d < 1e-11: break
    gm = max(S, key=lambda g: V[g])
    print(n, round(V[gm], 4), gm, 'total(min Phase II = 1)', round(V[gm] + 1 + n - 5, 4), round((V[gm] + n - 4) / n, 4))
