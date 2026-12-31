"""Five-robot exclusive perpetual exploration algorithm for rings with gcd(n,5)=1 (n>=12).
A configuration is a frozenset of occupied nodes of Z_n.  rule(S,n) returns a dict
robot -> set of possible targets (several targets only for a robot whose view is symmetric:
the scheduler chooses).  Robots not in the dict stay."""
K = 5
L = [(0,0,0,2),(0,0,1,1),(0,0,1,2),(0,1,0,2),(1,0,0,2)]   # crawl cycle (chain gaps)
L_MOVER = {(0,0,0,2):3,(0,0,1,1):4,(0,0,1,2):2,(0,1,0,2):1,(1,0,0,2):0}  # robot index moving forward (+)

def gaps_from(S, n, x, d):
    """gaps (number of empty nodes) read from robot x in direction d (+1/-1): list of K gaps."""
    out = []; cur = x; cnt = 0; y = x
    while len(out) < K:
        y = (y + d) % n
        if y in S:
            out.append(cnt); cnt = 0
        else:
            cnt += 1
    return tuple(out)

def symmetric_axis_robot(S, n):
    """Return the robot on the axis if S is symmetric (reflection), else None.  With K odd and
    gcd(n,K)=1 a symmetric configuration has exactly one robot on the axis."""
    for x in S:
        if gaps_from(S, n, x, 1) == gaps_from(S, n, x, -1):
            return x
    return None

def rule(S, n):
    a = symmetric_axis_robot(S, n)
    if a is not None:
        p = gaps_from(S, n, a, 1)[0]
        if p >= 1:
            return {a: {(a+1) % n, (a-1) % n}}
        # T-shape: twins adjacent to the axis robot
        y1, y2 = (a+1) % n, (a-1) % n
        q = gaps_from(S, n, y1, 1)[0]
        if q >= 1:
            return {y1: {(y1+1) % n}, y2: {(y2-1) % n}}
        # block of five: ends move outward
        z1, z2 = (a+2) % n, (a-2) % n
        return {z1: {(z1+1) % n}, z2: {(z2-1) % n}}
    # rigid configuration
    # completion configurations I(q,r): robot X with gaps 1 on one side, 0 on the other,
    # such that moving the robot at distance 2 (side with gap 1) back gives a T-shape.
    comp = completion_move(S, n)
    if comp is not None:
        return comp
    g = {x: gaps_from(S, n, x, 1) for x in S}   # g[x][0] = gap after x in + direction
    M = max(v[0] for v in g.values())
    maxs = [x for x in S if g[x][0] == M]
    if len(maxs) == 1:
        # chain: robots after the max gap; two readings
        x = maxs[0]                      # robot before the max gap (in + direction)
        y = (x + M + 1) % n              # robot after the max gap
        hf = gaps_from(S, n, y, 1)[:4]   # reading starting at y going +
        hb = gaps_from(S, n, x, -1)[:4]  # reading starting at x going -
        if hf <= hb:
            start, d, h = y, 1, hf
        else:
            start, d, h = x, -1, hb
        chain = [start]
        for i in range(4):
            chain.append((chain[-1] + d * (h[i] + 1)) % n)
        if h in L_MOVER:            # crawl forward (+d)
            r = chain[L_MOVER[h]]
            return {r: {(r + d) % n}}
        hr = h[::-1]
        if hr in L_MOVER:           # same shape read the other way: forward is -d
            chain_r = chain[::-1]
            r = chain_r[L_MOVER[hr]]
            return {r: {(r - d) % n}}
        if h == (0,0,0,1):         # completion of the block move: other end moves outward
            r = chain[0]; return {r: {(r - d) % n}}
        if h[0] >= 1:              # R1
            r = chain[0]; return {r: {(r + d) % n}}
        if h[3] >= 1:              # R2
            r = chain[4]; return {r: {(r - d) % n}}
        # R3: h = (0,h2,h3,0) with h2 < h3
        assert h[1] < h[2], (h, S)
        r = chain[3]; return {r: {(r - d) % n}}
    # tie for the max gap: candidates move away from a max gap into a nonempty other gap
    best = None
    for x in S:
        for d in (1, -1):
            gd = gaps_from(S, n, x, d)
            gb = gaps_from(S, n, x, -d)
            if gd[0] == M and gb[0] >= 1:     # max gap on side d; move to side -d
                key = gd
                if best is None or key < best[0]:
                    best = (key, x, -d)
    assert best is not None, ("no candidate", sorted(S))
    _, x, d = best
    return {x: {(x + d) % n}}

def completion_move(S, n):
    found = []
    for X in S:
        for d in (1, -1):
            gd = gaps_from(S, n, X, d); gb = gaps_from(S, n, X, -d)
            if gd[0] == 1 and gb[0] == 0:
                Y = (X + 2*d) % n            # moved twin
                T = (S - {Y}) | {(X + d) % n}
                a = symmetric_axis_robot(T, n)
                if a == X:
                    Yp = (X - d) % n         # lagging twin, moves away from X
                    found.append((Yp, (Yp - d) % n))
    if not found:
        return None
    assert len(set(found)) == 1, ("ambiguous completion", sorted(S), found)
    Yp, t = found[0]
    return {Yp: {t}}
