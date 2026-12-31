"""Referee: brute-force check of the 'shared X' partner map used in Lemma 3,
symstrat.py and minconf.py.  For every symmetric tower-less configuration
(a, c, b) of 4 robots on the n-ring and every twin move (one twin moved),
compute the configuration X, canonicalise it under the dihedral group, and
group the (config, move) pairs by X.  Compare with the code's partner map on
undirected edges."""
import sys
from collections import defaultdict

def canon(n, ps):
    best = None
    for r in range(n):
        for s in (1, -1):
            t = tuple(sorted((s * x + r) % n for x in ps))
            if best is None or t < best: best = t
    return best

def conf(h, a, c, b):
    n = 2*h+1
    # holes in + order: c, 2a, c, 2b+1 ; robots r1..r4
    r1 = 0; r2 = r1 + c; r3 = r2 + 2*a; r4 = r3 + c
    assert (r4 + 2*b + 1) % n == r1
    return n, [r1, r2, r3, r4]   # A twins r2,r3 ; B twins r4,r1

def run2(h):
    """converse: every edge key and its partner (when both exist) give the
    same X; no third key gives that X; self-paired keys give a symmetric X."""
    keyX = {}
    for a in range(1, h):
        for b in range(0, h):
            c = h - a - b
            if c < 1: continue
            n, (r1, r2, r3, r4) = conf(h, a, c, b)
            moves = {"Ain": (r3, -1), "Aout": (r3, +1), "Bin": (r4, +1), "Bout": (r4, -1)}
            tgt = {"Ain": (a-1, b), "Aout": (a+1, b), "Bin": (a, b-1), "Bout": (a, b+1)}
            K = {"Ain": ("A", (a, b)), "Aout": ("A", (a+1, b)), "Bin": ("B", (a, b)), "Bout": ("B", (a, b+1))}
            for nm, (rob, d) in moves.items():
                ta, tb = tgt[nm]
                if ta < 1 or tb < 0 or h - ta - tb < 1: continue
                ps = [r1, r2, r3, r4]; ps[ps.index(rob)] = (rob + d) % n
                keyX.setdefault(K[nm], set()).add(canon(n, ps))
    bad = 0
    n = 2*h + 1
    for k, Xs in keyX.items():
        if len(Xs) != 1: bad += 1
        kind, (a, b) = k
        pk = ("A", (b+1, a-1)) if kind == "A" else ("B", (b, a))
        if pk in keyX and keyX[pk] != Xs: bad += 1
        if [k2 for k2, X2 in keyX.items() if X2 == Xs and k2 not in (k, pk)]: bad += 1
        if pk == k:
            X = next(iter(Xs))
            if not any(all(((s - x) % n) in set(X) for x in X) for s in range(n)): bad += 1
    print(f"h={h}: converse check, {len(keyX)} edge keys, problems {bad}")

def run(h):
    groups = defaultdict(list)
    for a in range(1, h):
        for b in range(0, h):
            c = h - a - b
            if c < 1: continue
            n, (r1, r2, r3, r4) = conf(h, a, c, b)
            moves = {"Ain": (r3, -1), "Aout": (r3, +1), "Bin": (r4, +1), "Bout": (r4, -1)}
            tgt = {"Ain": (a-1, b), "Aout": (a+1, b), "Bin": (a, b-1), "Bout": (a, b+1)}
            for nm, (rob, d) in moves.items():
                ta, tb = tgt[nm]
                if ta < 1 or tb < 0 or h - ta - tb < 1: continue
                ps = [r1, r2, r3, r4]; ps[ps.index(rob)] = (rob + d) % n
                if len(set(ps)) < 4: continue
                groups[canon(n, ps)].append(((a, b), nm))
    # code's partner map on undirected edge keys
    def key(p, nm):
        a, b = p
        if nm == "Ain": return ("A", (a, b))
        if nm == "Aout": return ("A", (a+1, b))
        if nm == "Bin": return ("B", (a, b))
        return ("B", (a, b+1))
    def partner(k):
        kind, (a, b) = k
        return ("A", (b+1, a-1)) if kind == "A" else ("B", (b, a))
    bad = 0
    for X, lst in groups.items():
        keys = set(key(p, nm) for p, nm in lst)
        # expected: keys closed under partner, at most {k, partner(k)}
        k0 = next(iter(keys))
        exp = {k0, partner(k0)}
        # partner may not be a valid edge (endpoint outside the space)
        if not keys <= exp:
            bad += 1; print("mismatch", X, lst)
    print(f"h={h}: {len(groups)} distinct X, mismatches {bad}")

if __name__ == "__main__":
    for h in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        run(h)
        run2(h)
