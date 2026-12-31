# Exhaustive check of GATHERRING ([Navarra2025Oblivious], Tables I-III) on small rings.
import itertools, sys
from functools import lru_cache
sys.setrecursionlimit(100000)

def holes_islands(occ, n):
    # occ: frozenset of occupied nodes. returns list of holes (start,size) and islands (start,size)
    if len(occ) == n: return [], [(0, n)]
    # start at an occupied node whose predecessor is empty
    start = next(x for x in range(n) if x in occ and (x - 1) % n not in occ)
    holes, isl = [], []
    i = 0
    while i < n:
        x = (start + i) % n
        run = 0
        typ = x in occ
        while i < n and (((start + i) % n) in occ) == typ:
            run += 1; i += 1
        (isl if typ else holes).append((x, run))
    return holes, isl

def task(occ, n):
    holes, isl = holes_islands(occ, n)
    hs = [s for _, s in holes]
    o1 = len(occ) == 1
    o2 = len(occ) == 2 and len(isl) == 1
    o3 = len(occ) == 3 and len(isl) == 1
    p = len(occ) == 2 and len(isl) == 2 and min(hs) == 1
    h = len(hs) == 2 and sorted(hs)[0] == 1 and sorted(hs)[1] > 1
    b5 = len(hs) == 1 and hs[0] >= 5
    b4f = (len(hs) == 1 and hs[0] <= 4) or len(hs) == 0
    for i, c in ((8, o1), (7, o2), (6, o3), (5, p), (4, h), (3, b5), (2, b4f)):
        if c: return i, holes, isl
    return 1, holes, isl

def hole_of(x, holes, n):
    for s, l in holes:
        if (x - s) % n < l: return (s, l)
    return None

def moves(occ, n, x):
    """set of possible targets for a robot at x (adversary picks)."""
    t, holes, isl = task(occ, n)
    L, R = (x - 1) % n, (x + 1) % n
    oL, oR = L in occ, R in occ
    def toward_occ():
        assert oL != oR
        return {L} if oL else {R}
    if t == 8: return {x}
    if t == 7: return toward_occ()
    if t == 6:
        if (not oL) or (not oR): return toward_occ()
        return {x}
    if t == 5:
        # toward the other occupied vertex through the 1-hole
        res = set()
        for d in (1, -1):
            if ((x + 2 * d) % n) in occ and ((x + d) % n) not in occ: res.add((x + d) % n)
        return res
    if t == 4:
        big = max(holes, key=lambda h: h[1])
        hb = [h for h in holes if h[1] == big[1]]
        for d, o in ((-1, oL), (1, oR)):
            nb = (x + d) % n
            if not o and hole_of(nb, holes, n) in hb and (oL or oR):
                return toward_occ() if oL != oR else {x}
        return {x}
    if t == 3:
        res = set()
        if not oL: res.add(L)
        if not oR: res.add(R)
        return res or {x}
    if t == 2:
        if oL and oR:
            if not holes:
                return {L, R}
            (s, l) = holes[0]
            hole_nodes = {(s + i) % n for i in range(l)}
            # distances to the hole on each side
            dR = next(i for i in range(1, n) if (x + i) % n in hole_nodes)
            dL = next(i for i in range(1, n) if (x - i) % n in hole_nodes)
            if n == 6 and l == 1:
                far = max(dR, dL)
                if dR == dL == 3: return {x}  # on the farthest vertex
                # move away from the hole
                return {L} if dR < dL else {R}
            if dR < dL: return {R}
            if dL < dR: return {L}
            return {L, R}
        return {x}
    # t == 1
    hs = [l for _, l in holes]
    mx = max(hs)
    big = [h for h in holes if h[1] == mx]
    nbig = [d for d, o in ((-1, oL), (1, oR)) if not o and hole_of((x + d) % n, holes, n) in big]
    if not nbig: return {x}
    if all(l == 2 for _, l in isl):
        if len(big) > 1:
            # toward its closest empty vertex (its empty neighbour)
            return {(x + d) % n for d, o in ((-1, oL), (1, oR)) if not o}
        return toward_occ() if oL != oR else {x}
    if len(occ) == n - 2 and len(isl) > 1:
        if (not oL) + (not oR) == 1: return toward_occ()
        return {x}
    # away from the biggest hole
    res = set()
    for d in nbig:
        res.add((x - d) % n)
    return res

def unsolvable(cnt, n, k):
    occ = [x for x in range(n) if cnt[x]]
    O = set(occ)
    if len(O) == 1: return True  # gathered: not an instance
    if k >= 3 and len(O) == 2 and any((x + 1) % n in O for x in O): return True
    if len(O) == 3 and any({(x - 1) % n, x, (x + 1) % n} == O for x in O): return True
    if len(O) == n: return True
    if n == 5:
        if len(O) == 4 and k >= 5: return True
        # Theorem III.3 says k >= 5; k = 4 is added (anyrule.py: (0,0,1,3) is gathered by no rule)
        if len(O) == 3 and k >= 4:
            for x in O:
                if cnt[x] >= 2 and ((x + 1) % n in O or (x - 1) % n in O): return True
    return False

def check(n, k, distinct=False):
    bad = []; worst = 0
    seen = set()
    for pos in itertools.combinations_with_replacement(range(n), k):
        if distinct and len(set(pos)) < k: continue
        cnt = [pos.count(x) for x in range(n)]
        key = min(tuple(cnt[(r + s * i) % n] for i in range(n)) for r in range(n) for s in (1, -1))
        if key in seen: continue
        seen.add(key)
        if distinct:
            O = set(pos)
            if len(O) == 3 and any({(x-1)%n, x, (x+1)%n} == O for x in O): continue
            if n in (4, 5) and len(O) == n: continue
        elif unsolvable(cnt, n, k): continue
        for perm in itertools.permutations(range(k)):
            r = game(n, k, pos, perm)
            if r is None: bad.append((pos, perm)); break
            worst = max(worst, r)
    return bad, worst

def game(n, k, start, perm):
    # longest number of rounds to gathering over adversary choices; None if a non-gathering cycle
    memo = {}; onstack = set()
    def f(state):
        conf, ph = state
        if len(set(conf)) == 1: return 0
        if state in memo: return memo[state]
        if state in onstack: raise ValueError
        onstack.add(state)
        j = perm[ph]
        occ = frozenset(conf)
        best = 0
        for y in moves(occ, n, conf[j]):
            c2 = list(conf); c2[j] = y
            best = max(best, 1 + f((tuple(c2), (ph + 1) % k)))
        onstack.discard(state)
        memo[state] = best
        return best
    try:
        return f((tuple(start), 0))
    except ValueError:
        return None

if __name__ == "__main__":
    distinct = len(sys.argv) > 3 and sys.argv[3] == "d"
    n, k = int(sys.argv[1]), int(sys.argv[2])
    bad, worst = check(n, k, distinct)
    print(n, k, "distinct" if distinct else "", "bad:", len(bad), bad[:3], "worst rounds:", worst,
          "epochs<=", -(-worst // k), "bound n-3 =", n - 3)
