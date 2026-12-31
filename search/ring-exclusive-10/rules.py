import explore as X
from explore import reading, lam, lexmax_movers, apply

def axis_robot(g):
    K = X.K
    for r in range(K):
        # robot r between g[r-1] and g[r]; view +: g[r], g[r+1]..; view -: g[r-1], g[r-2]..
        if reading(g, r, 1) == reading(g, (r - 1) % K, -1): return r
    return None

def special(g):
    """symmetric and the lexmax pair move is a collision or lambda-decreasing."""
    E = lexmax_movers(g)
    robots = {r for r, d in E}
    if len(robots) < 2: return False
    h = apply(g, E)
    if h is None: return True
    return lam(h) <= lam(g)

def rule1(g):
    E = lexmax_movers(g)
    if special(g):
        a = axis_robot(g)
        K = X.K
        if g[a] >= 1: return [(a, 1), (a, -1)]
        return []
    return E

def rule_star(g):
    """R*: rigid -> lexmax mover; symmetric -> axis robot X if it has a free neighbour,
    else the two ends of X's block move outward (peel)."""
    K = X.K
    a = axis_robot(g)
    if a is None:
        E = lexmax_movers(g)
        assert len(E) == 1
        return E
    if g[a] >= 1:            # X's gaps g[a-1] == g[a]
        return [(a, 1), (a, -1)]
    # X blocked: walk to the ends of X's block
    j = a
    while g[j % K] == 0: j += 1        # robot j%K... robot r between g[r-1], g[r]
    right_end = j % K                    # robot right_end has g[right_end] >= 1 (outer gap on + side)
    j = a
    while g[(j - 1) % K] == 0: j -= 1
    left_end = j % K                     # g[left_end - 1] >= 1
    return [(right_end, 1), (left_end, -1)]
