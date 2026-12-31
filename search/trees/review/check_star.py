"""Stress test of the consistency claim (*) and invariants (I1)-(I4) of Lemma 3.

By (C2), the data of the k-th long trip that the block construction uses is only a
cyclically reduced word G_k (axis through v) of length l_k <= K, with
first letter j_k (target subtree) != last letter j_{k-1} (source subtree).
(*) is therefore a statement about ALL such sequences; we test it on random and
adversarial sequences (small word pools, inverses, rotations, proper powers),
with D = least multiple of lcm(1..K) that is >= c*K, for c = 16 (the proof) and
smaller c (to see the true margin)."""
import random, sys
from math import gcd
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from check_unfold import mul, inv, power, dist, lcm_upto

def words(K, first, last, rng):
    L = rng.randrange(2, K+1)
    while True:
        w = [first]
        for i in range(L-2):
            w.append(rng.choice([c for c in range(3) if c != w[-1]]))
        if L >= 2:
            if w[-1] == last and L > 1 and len(w) == L - 0: pass
            w.append(last)
            if w[-2] != w[-1]: return tuple(w)
        L = rng.randrange(2, K+1)

def test(K, D, Gs, j0):
    gam, js = [()], [j0]
    for G in Gs:
        l = len(G)
        assert G[0] != G[-1] and G[-1] == js[-1]
        gam.append(mul(gam[-1], power(G, D // l)))
        js.append(G[0])
    blocks = {}
    for g, j in zip(gam, js):
        if g in blocks and blocks[g] != j: return "same centre, different plug"
        blocks[g] = j
    B = list(blocks.items())
    cents = [g for g, j in B]
    for g1, j1 in B:
        for g2, j2 in B:
            if g1 != g2:
                rel = mul(inv(g1), g2)
                if rel and rel[0] == j1: return "centre in plug branch"
    errs = []
    for i in range(len(cents)):
        for j in range(i+1, len(cents)):
            if dist(cents[i], cents[j]) < D - 4*K: errs.append("I1")
    for k in range(len(Gs)):
        x, y = gam[k], gam[k+1]
        path = mul(inv(x), y)
        if len(path) != D: return "corridor length"
        # complement of a half-tree is convex: [x,y] meets the plug branch of (g,j)
        # iff an endpoint lies in it
        for g, j in B:
            for e in (x, y):
                rel = mul(inv(g), e)
                if rel and rel[0] == j: return "corridor meets plug branch"
        for c in cents:
            if c != x and c != y:
                if (dist(c, x) + dist(c, y) - D)//2 < D - 6*K: errs.append("I2")
    return errs[0] if errs else ("ok_blocks>=%d" % (5*(len(B)//5)) if len(B) > 1 else "ok_1block")

def main(trials, seed, cfac):
    rng = random.Random(seed)
    stats = {}
    for it in range(trials):
        K = rng.randrange(2, 8)
        L = lcm_upto(K)
        D = L * (-(-cfac*K // L))
        r = rng.randrange(1, 16)
        mode = rng.choice(['random', 'pool', 'inverse'])
        pool = {}
        j = rng.randrange(3)
        j0 = j
        Gs = []
        for k in range(r):
            if mode == 'inverse' and Gs and rng.random() < 0.5 and Gs[-1][0] == j:
                G = inv(Gs[-1])
            elif mode == 'pool' and rng.random() < 0.7:
                cand = [G for G in pool.values() if G[-1] == j]
                G = rng.choice(cand) if cand else None
                if G is None:
                    t = rng.choice([c for c in range(3) if c != j])
                    G = words(K, t, j, rng)
            else:
                t = rng.choice([c for c in range(3) if c != j])
                G = words(K, t, j, rng)
                # sometimes a proper power / rotation-like variant
                if rng.random() < 0.2 and 2*len(G) <= K and G[0] != G[-1]:
                    G = G + G
            pool[len(pool)] = G
            Gs.append(G)
            j = G[0]
        res = test(K, D, Gs, j0)
        key = res
        res = None if res.startswith('ok') else res
        stats[key] = stats.get(key, 0) + 1
        if res and cfac >= 16:
            print("COUNTEREXAMPLE", K, D, Gs, j0, res); return
    print("c=%d" % cfac, stats)

if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
