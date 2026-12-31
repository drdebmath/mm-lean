def key(nodes, n):
    """canonical gap word (lexmax reading) of a tower-free configuration."""
    k = len(nodes); s = sorted(nodes)
    g = [(s[(i + 1) % k] - s[i] - 1) % n for i in range(k)]
    best = None
    for a in range(k):
        for d in (1, -1):
            r = tuple(g[(a + d * j) % k] for j in range(k))
            if best is None or r > best: best = r
    return best
