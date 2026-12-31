from cover_claims import cv, psi, phase
bad = []
for n in range(5, 40):
    m = 3
    S3a = cv(3, n, n - 3) | {(i, j) for i in (0, 1) for j in (0, 1)}
    # S3b on n x 3: wall run cols 0,1 rows 0..n-2 and cells
    B = {(i, j) for i in range(0, n - 1) for j in (0, 1)} | {(0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (3, 2), (3, 1)}
    Bm = {(2 - c, r) for (r, c) in B}          # sigma n 3 to 3 x n
    Bm = psi(3, n, Bm)                          # then half turn
    P, e = phase(3, n)
    U = Bm | P | (psi(3, n, S3a) if e else S3a)
    if e: U |= psi(3, n, U)
    miss = [(x, y) for x in range(3) for y in range(n) if (x, y) not in U]
    if miss: bad.append((n, miss))
print(bad[:5])
