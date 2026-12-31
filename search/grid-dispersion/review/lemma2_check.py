"""Check Lemma 2 of proof/dispersion-rectangular-grid.md exhaustively for every
W x H grid with W <= 12, H <= 40 (both orientations), every root v, every k <= WH:
  max(sqrt(k/2)-1, (k/W-1)/2) <= r*(v,k) <= ceil(sqrt(2k)) + ceil(16k/W)
  at a corner: r*(c,k) >= max(sqrt(2k)-2, ceil(k/W)-1).
Also the column formula for |B(v,t) & G| from four capped wall distances (cap = any
power of two >= t) against brute force. r*(v,k) = k-th smallest distance from v."""
import math
bad = 0; n = 0; worst_up = 0
for W0 in range(1, 13):
    for H0 in range(W0, 41):
        for (X, Y) in {(W0, H0), (H0, W0)}:
            Wm = min(X, Y)
            for x in range(X):
                for y in range(Y):
                    ds = sorted(abs(x - a) + abs(y - b) for a in range(X) for b in range(Y))
                    corner = x in (0, X - 1) and y in (0, Y - 1)
                    for k in range(1, X * Y + 1):
                        r = ds[k - 1]; n += 1
                        lo = max(math.sqrt(k / 2) - 1, (k / Wm - 1) / 2)
                        up = math.ceil(math.sqrt(2 * k)) + math.ceil(16 * k / Wm)
                        worst_up = max(worst_up, r / up)
                        if not (lo <= r + 1e-12 and r <= up): bad += 1; print('L2', X, Y, x, y, k, r)
                        if corner and r < max(math.sqrt(2 * k) - 2, math.ceil(k / Wm) - 1) - 1e-12:
                            bad += 1; print('corner', X, Y, x, y, k, r)
                    if (x * 7 + y) % 5 == 0:   # formula check on a fifth of the roots
                        dE, dW, dN, dS = X - 1 - x, x, Y - 1 - y, y
                        for t in range(0, X + Y):
                            cap = 1 << max(0, (t - 1).bit_length()) if t else 1
                            c = [min(dE, cap), min(dW, cap), min(dN, cap), min(dS, cap)]
                            f = sum(min(c[2], t - abs(a)) + min(c[3], t - abs(a)) + 1
                                    for a in range(-min(c[1], t), min(c[0], t) + 1))
                            if f != sum(1 for d in ds if d <= t): bad += 1; print('F', X, Y, x, y, t)
print(f"{n} (grid, root, k) triples; violations: {bad}; max r*/upper = {worst_up:.3f}")
