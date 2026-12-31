"""Session 5 (13 Nov 2026).  (1) T7 is dead code: for every occupied set S of Q_d (d = 4, 5) with
b >= 4 (up to symmetry: S contains the origin; d = 5 sampled), L1 = {} and |S| < 2^b imply the T6
condition.  (2) Lemma 3, stated precisely, on every move made from a set with b >= 4 that keeps b
(exhaustive Q_4, k <= 5; random Q_4, Q_5 with up to 24 robots):
  (A) a T2 move across its cut c (L2 = {c}) gives L2' subset of {c} and c in L1';
  (B) a T3/T4 move gives |L2'| <= |L2|;  (B') and L2' subset of L2;
  (C) any move across a cut c in L1 from its S-side gives c in L1' (the crossed cut stays in L1)."""
import sys, itertools, random, collections
from sim import *

def lsets(c, occ):
    free, base = c.mbh(occ); b = len(free); size = 1 << b; half = size // 2
    occ = set(occ)
    pairs = [(i, s) for i in free for s in (0, 1)]
    side = lambda x, i: (x >> i) & 1
    cnt = {pr: (sum(1 for v in occ if side(v, pr[0]) == pr[1]), sum(1 for v in occ if side(v, pr[0]) != pr[1])) for pr in pairs}
    mx = max(cnt[pr][1] for pr in pairs)
    L0 = [pr for pr in pairs if cnt[pr][1] == mx]
    L1 = [pr for pr in L0 if cnt[pr][0] < cnt[pr][1]]
    qb = c.qb_nodes(free, base)
    def fail(i, s):
        oS, oD = cnt[(i, s)]; Sv = [v for v in occ if side(v, i) == s]
        De = [x for x in qb if side(x, i) != s and x not in occ]
        if oS == 1 and oD == half: return True
        if oS == 1 and len(De) == 1 and De[0] == Sv[0] ^ (1 << i): return True
        if oS == 2 and popcount(Sv[0] ^ Sv[1]) == 1 and len(De) == 1 and any(De[0] == v ^ (1 << i) for v in Sv): return True
        return False
    L2 = [pr for pr in L1 if not fail(*pr)]
    return b, L0, L1, L2

def t7_dead(d, sample=None, seed=0):
    c = Cube(d); n = 1 << d; tested = 0; bad = 0
    rng = random.Random(seed)
    subsets = (frozenset((0,) + r) for m in range(2, n + 1) for r in itertools.combinations(range(1, n), m - 1)) \
        if sample is None else (frozenset([0] + rng.sample(range(1, n), rng.randint(1, n - 1))) for _ in range(sample))
    for S in subsets:
        b, L0, L1, L2 = lsets(c, S)
        if b < 4 or L1 or len(S) == (1 << b): continue
        tested += 1
        if not any(((v >> i) & 1) == s and (v ^ (1 << i)) not in S for (i, s) in L0 for v in S): bad += 1
    print(f"T7 dead, d={d}: sets with b>=4, L1 empty, not full: {tested}; T7 applies to {bad}")

def check_move(c, occ, occ2, p, q, stats, ex):
    b, L0, L1, L2 = lsets(c, occ)
    if b < 4 or occ2 == occ: return
    b2, _, L1n, L2n = lsets(c, occ2)
    if b2 != b: return
    i = (p ^ q).bit_length() - 1
    cut = (i, (p >> i) & 1)
    task = c.moves(occ, p)[0]
    if task == "T2":
        stats["A"] += 1
        if not (set(L2n) <= {cut} and cut in L1n): ex.setdefault("A", (sorted(occ), p, q))
    if task in ("T3", "T4"):
        stats["B"] += 1
        if len(L2n) > len(L2): ex.setdefault("B", (sorted(occ), p, q, L2, L2n))
        if not set(L2n) <= set(L2): ex.setdefault("B'", (sorted(occ), p, q, L2, L2n))
    if cut in L1:
        stats["C"] += 1
        if cut not in L1n: ex.setdefault("C", (sorted(occ), p, q, task))

def exhaustive(k, d):
    c = Cube(d); n = 1 << d; stats = collections.Counter(); ex = {}
    seen = set(); stack = []
    for pos in itertools.product(range(n), repeat=k):
        if len(set(pos)) > 1 and not in_UH(c, pos):
            s = (pos, 0)
            if s not in seen: seen.add(s); stack.append(s)
    while stack:
        pos, i = stack.pop(); occ = frozenset(pos)
        if len(occ) == 1: continue
        _, dests = c.moves(set(occ), pos[i])
        for q in (sorted(dests) or [pos[i]]):
            np = pos[:i] + (q,) + pos[i+1:]; nx = (np, (i + 1) % k)
            if q != pos[i]: check_move(c, occ, frozenset(np), pos[i], q, stats, ex)
            if nx not in seen: seen.add(nx); stack.append(nx)
    print(f"Lemma 3, exhaustive d={d} k={k}: moves tested {dict(stats)}; failures {ex}")

def randomized(d, trials, kmax, seed):
    c = Cube(d); rng = random.Random(seed); stats = collections.Counter(); ex = {}
    for _ in range(trials):
        pos = random_start(c, rng, kmax); k = len(pos); order = list(range(k)); rng.shuffle(order)
        for ep in range(30):
            for j in order:
                occ = frozenset(pos)
                if len(occ) == 1: break
                _, dests = c.moves(set(occ), pos[j])
                if dests:
                    q = rng.choice(sorted(dests)); p = pos[j]; pos[j] = q
                    check_move(c, occ, frozenset(pos), p, q, stats, ex)
            if len(set(pos)) == 1: break
    print(f"Lemma 3, random d={d} trials={trials}: moves tested {dict(stats)}; failures {ex}")

if __name__ == "__main__":
    t7_dead(4); t7_dead(5, sample=20000)
    for k in (3, 4, 5): exhaustive(k, 4)
    randomized(4, 1500, 24, 1); randomized(5, 300, 24, 2)
