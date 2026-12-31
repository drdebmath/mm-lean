"""Do the coverage claims of the Lean macro lemmas cover every grid?  (Generic case m, n >= 4.)"""
def cv(A, B, c):   # V1 / run part of T: row A-1, columns c, c+1 rows 1..A-1
    S = {(A - 1, y) for y in range(B)}
    S |= {(i, c) for i in range(1, A)} | {(i, c + 1) for i in range(1, A)}
    return S
def psi(A, B, S): return {(A - 1 - x, B - 1 - y) for (x, y) in S}
def tcov(A, B):
    S = cv(A, B, B - 3)
    S |= {(i, j) for i in range(A - 4, A - 1) for j in (0, 1)}
    return S
def phase(A, B):
    S = set()
    if B == 4:
        S |= {(i, j) for i in range(0, A - 1) for j in (0, 1)} | {(0, 2), (1, 2)}
        return S, 0
    if B == 5: return S, 1
    # ψV1ψ at NR(c'), V1 at SR(c)
    c2 = B - 4; e = None
    while True:
        S |= psi(A, B, cv(A, B, B - 2 - c2))       # NR(c2) -> SR(B-1-c2)
        c = B - 1 - c2
        if c == B - 3: e = 0; break
        S |= cv(A, B, c)                            # SR(c) -> NR(B-3-c)
        c2 = B - 3 - c
        if c2 == 1: e = 1; break
    return S, e
def sweep(A, B):
    S, e = phase(A, B)
    T = tcov(A, B)
    S |= psi(A, B, T) if e else T
    return S, e
bad = []
for m in range(4, 31):
    for n in range(4, 31):
        Sh, em = sweep(n, m)        # on the n x m grid
        H = {(c, n - 1 - r) for (r, c) in Sh}   # psi . sigma
        Sv, en = sweep(m, n)
        V = psi(m, n, Sv) if (1 + em) % 2 else Sv
        U = H | V
        if (1 + em + en) % 2: U |= psi(m, n, U)
        miss = [(x, y) for x in range(m) for y in range(n) if (x, y) not in U]
        if miss: bad.append((m, n, miss[:6]))
print(len(bad), bad[:12])

# simplified bookkeeping: per sweep, the fully covered columns and the fully covered rows
def lines(A, B):
    S, e = sweep(A, B)
    cols = {y for y in range(B) if all((x, y) in S for x in range(A))}
    rows = {x for x in range(A) if all((x, y) in S for y in range(B))}
    return cols, rows, e
bad = []
for m in range(4, 31):
    for n in range(4, 31):
        ch, rh, em = lines(n, m)       # H sweep on n x m; (r,c) -> (c, n-1-r)
        cv_, rv, en = lines(m, n)
        Hrows = set(ch); Hcols = {n - 1 - r for r in rh}
        if (1 + em) % 2: Vcols = {n - 1 - y for y in cv_}; Vrows = {m - 1 - x for x in rv}
        else: Vcols = set(cv_); Vrows = set(rv)
        R = Hrows | Vrows; C = Hcols | Vcols
        if (1 + em + en) % 2:
            R |= {m - 1 - x for x in R}; C |= {n - 1 - y for y in C}
        miss = [(x, y) for x in range(m) for y in range(n) if x not in R and y not in C]
        if miss: bad.append((m, n, miss[:5]))
print('lines bookkeeping failures:', len(bad), bad[:10])
for A, B in ((8, 8), (8, 9), (9, 8), (9, 9), (7, 4), (7, 5), (8, 6), (8, 7), (5, 5), (4, 9)):
    c, r, e = lines(A, B); print(A, B, 'cols', sorted(c), 'rows', sorted(r), 'e', e)

# lines + the explicit cells of T (Ct) and of S4
def extras(A, B):
    S, e = phase(A, B)
    T = {(i, j) for i in range(A - 4, A - 1) for j in (0, 1)}
    E = psi(A, B, T) if e else set(T)
    if B == 4: E |= {(0, 2), (1, 2)} | {(i, j) for i in range(0, A - 1) for j in (0, 1)}
    return E, e
bad = []
for m in range(4, 31):
    for n in range(4, 31):
        ch, rh, em = lines(n, m); cv_, rv, en = lines(m, n)
        Eh, _ = extras(n, m); Ev, _ = extras(m, n)
        Hrows = set(ch); Hcols = {n - 1 - r for r in rh}; Hpts = {(c, n - 1 - r) for (r, c) in Eh}
        f = (lambda P: {(m - 1 - x, n - 1 - y) for (x, y) in P}) if (1 + em) % 2 else (lambda P: set(P))
        Vcols = {n - 1 - y for y in cv_} if (1 + em) % 2 else set(cv_)
        Vrows = {m - 1 - x for x in rv} if (1 + em) % 2 else set(rv)
        Vpts = f(Ev)
        R = Hrows | Vrows; C = Hcols | Vcols; P = Hpts | Vpts
        if (1 + em + en) % 2:
            R |= {m - 1 - x for x in R}; C |= {n - 1 - y for y in C}; P |= {(m-1-x, n-1-y) for (x, y) in P}
        miss = [(x, y) for x in range(m) for y in range(n) if x not in R and y not in C and (x, y) not in P]
        if miss: bad.append((m, n, miss[:5]))
print('lines+cells failures:', len(bad), bad[:10])

def closed(A, B):
    if B == 4: return set(range(0, 3)), {A - 1}
    if B == 5: return set(), {0}
    if B % 2 == 0: return set(range(2, B - 1)), {0, A - 1}
    return set(range(1, B - 2)), {0, A - 1}
bad = [(A, B) for A in range(4, 31) for B in range(4, 31) if (lines(A, B)[0], lines(A, B)[1]) != closed(A, B) and not (lines(A,B)[0] >= closed(A,B)[0] and lines(A,B)[1] >= closed(A,B)[1])]
print('closed-form lines not contained:', bad[:10])
