"""Simulation of algorithm A_H of [Cicerone2025Gathering] (gathering on hypercubes under the
round-robin scheduler, no multiplicity detection), in the semantics of the Lean engine
`Assemble/ObliviousHypercubeGathering.lean`: one robot active per round, the order fixed by the
adversary and repeated every epoch; a robot sees which nodes are occupied (not how many robots);
every choice the source leaves open ("any robot", "an arbitrary neighbour") is the adversary's.

Task T1 (b <= 3) is the table of Figure 6, read off the figure (12 Nov 2026): one representative
per class of occupied sets of Q_3 and the move of that class; a robot may make the move when some
automorphism of Q_d maps the configuration to the representative and its node to the move's source.
"""
import itertools, random, sys

def popcount(x): return bin(x).count("1")

def autos(d):
    out = []
    for perm in itertools.permutations(range(d)):
        for mask in range(1 << d):
            out.append((perm, mask))
    return out

def apply(g, x):
    perm, mask = g
    y = 0
    for i in range(len(perm)):
        if (x >> i) & 1: y |= 1 << perm[i]
    return y ^ mask

def inv(g):
    perm, mask = g
    d = len(perm)
    ip = [0] * d
    for i, p in enumerate(perm): ip[p] = i
    # g(x) = P(x) ^ mask ; g^-1(y) = P^-1(y ^ mask)
    def f(y):
        z = y ^ mask
        r = 0
        for i in range(d):
            if (z >> i) & 1: r |= 1 << ip[i]
        return r
    return f

def N(x, y, z): return x | (y << 1) | (z << 2)
# Figure 6: class -> (occupied set, move source, move target), coordinates (x right, y up, z back)
T1 = {
 "2.1": ({N(0,0,0), N(0,0,1)}, N(0,0,0), N(0,0,1)),
 "2.2": ({N(0,1,0), N(0,0,1)}, N(0,1,0), N(0,0,0)),
 "2.3": ({N(1,1,0), N(0,0,1)}, N(1,1,0), N(0,1,0)),
 "3.1": ({N(0,1,0), N(1,1,0), N(0,0,1)}, N(1,1,0), N(0,1,0)),
 "3.2": ({N(0,1,0), N(1,1,1), N(0,0,1)}, N(1,1,1), N(1,1,0)),
 "3.3": ({N(0,1,0), N(0,0,0), N(0,0,1)}, N(0,1,0), N(0,0,0)),
 "4.1": ({N(1,1,0), N(1,1,1), N(0,0,1), N(0,0,0)}, N(1,1,0), N(0,1,0)),
 "4.2": ({N(0,1,0), N(1,1,1), N(0,0,1), N(0,0,0)}, N(1,1,1), N(1,1,0)),
 "4.3": ({N(0,1,0), N(0,0,1), N(0,0,0), N(1,0,0)}, N(1,0,0), N(1,1,0)),
 # 4.4 as printed in Figure 6: the inner node N(0,0,0) moves to the other inner node N(0,1,0);
 # with robots on both inner nodes they swap for ever (see README.md).  Corrected (FIX_44):
 # the inner node moves to its end of the path, N(0,0,1).
 "4.4": ({N(0,1,0), N(1,1,0), N(0,0,1), N(0,0,0)}, N(0,0,0), N(0,1,0)),
 "4.5": ({N(0,1,1), N(0,1,0), N(0,0,1), N(0,0,0)}, N(0,1,1), N(1,1,1)),
 "4.6": ({N(0,1,1), N(1,1,0), N(1,0,1), N(0,0,0)}, N(1,1,0), N(0,1,0)),
 "5.1": ({N(0,1,0), N(1,1,0), N(1,1,1), N(0,0,1), N(0,0,0)}, N(1,1,1), N(1,1,0)),
 "5.2": ({N(0,1,1), N(0,1,0), N(1,1,0), N(0,0,1), N(0,0,0)}, N(0,1,1), N(0,1,0)),
 "5.3": ({N(0,1,1), N(0,1,0), N(1,1,0), N(1,0,1), N(0,0,0)}, N(1,0,1), N(0,0,1)),
 "6.1": (set(range(8)) - {N(1,1,1), N(1,0,0)}, N(1,0,1), N(0,0,1)),
 "6.2": (set(range(8)) - {N(1,0,1), N(1,0,0)}, N(1,1,1), N(0,1,1)),
 "6.3": (set(range(8)) - {N(0,1,1), N(1,0,0)}, N(1,1,1), N(0,1,1)),
 "7.1": (set(range(8)) - {N(1,0,0)}, N(1,0,1), N(1,1,1)),
}

SOURCE_44 = T1["4.4"]
FIX_44 = (T1["4.4"][0], N(0,0,0), N(0,0,1))
def use_fix(flag=True):
    T1["4.4"] = FIX_44 if flag else SOURCE_44
# The corrected move is the default, also when this file is run directly (13 Nov 2026: before,
# only exhaust.py and classify2.py switched it on); SOURCE=1 in the environment gives the printed move.
import os as _os
use_fix(_os.environ.get('SOURCE') != '1')

class Cube:
    def __init__(self, d):
        self.d = d
        self.G = autos(d)
        self.Ginv = [inv(g) for g in self.G]

    def invariant(self, occ):
        return tuple(sorted(sorted(popcount(x ^ y) for y in occ) for x in occ))

    def nbrs(self, x): return [x ^ (1 << i) for i in range(self.d)]

    def mbh(self, occ):
        occ = list(occ)
        free = [i for i in range(self.d) if len({(v >> i) & 1 for v in occ}) == 2]
        base = occ[0]
        return free, base

    def t1_moves(self, occ, p):
        """destinations of a robot at p under Task T1 (Figure 6); None if no class matches."""
        occf = frozenset(occ)
        if len(occf) == 1: return set(), "1.1"
        inv_occ = self.invariant(occf)
        for name, entry in T1.items():
            rep = entry[0]
            mvs = entry[1] if isinstance(entry[1], list) else [(entry[1], entry[2])]
            if len(rep) != len(occf): continue
            if self.invariant(frozenset(rep)) != inv_occ: continue
            dests = set(); matched = False
            for g, gi in zip(self.G, self.Ginv):
                if frozenset(apply(g, v) for v in occf) == frozenset(rep):
                    matched = True
                    for (src, dst) in mvs:
                        if apply(g, p) == src: dests.add(gi(dst))
            if matched: return dests, name
        return None, None

    def moves(self, occ, p):
        """(task, set of destinations) of the active robot at p (cached)."""
        if not hasattr(self, "_mc"): self._mc = {}
        key = (frozenset(occ), p)
        if key not in self._mc: self._mc[key] = self._moves(set(occ), p)
        return self._mc[key]

    def _moves(self, occ, p):
        free, base = self.mbh(occ)
        b = len(free)
        if b <= 3:
            dests, name = self.t1_moves(occ, p)
            if dests is not None: return "T1:" + name, dests
            # the full Q_3 inside Q_d, d >= 4: not in Figure 6; read as T8 (move out of Q_b)
            assert len(occ) == 8, (occ, b)
            return "T1:full-Q3-as-T8", {q for q in self.nbrs(p) if q not in occ}
        size = 1 << b
        fixedmask = 0
        for i in range(self.d):
            if i not in free: fixedmask |= 1 << i
        def inQb(x): return (x & fixedmask) == (base & fixedmask)
        pairs = []  # (i, sbit): S = {bit i == sbit}, D = {bit i != sbit}
        for i in free:
            for sbit in (0, 1):
                pairs.append((i, sbit))
        def side(x, i): return (x >> i) & 1
        occset = set(occ)
        def occS(i, s): return sum(1 for v in occset if side(v, i) == s)
        half = size // 2
        cnt = {(i, s): (occS(i, s), occS(i, 1 - s)) for (i, s) in pairs}  # (occ S, occ D)
        mx = max(c[1] for c in cnt.values())
        L0 = [pr for pr in pairs if cnt[pr][1] == mx]
        L1 = [pr for pr in L0 if cnt[pr][0] < cnt[pr][1]]
        def Dempty(i, s):
            return [x for x in self.qb_nodes(free, base) if side(x, i) != s and x not in occset]
        def dma_fail(i, s):
            oS, oD = cnt[(i, s)]
            Sv = [v for v in occset if side(v, i) == s]
            De = Dempty(i, s)
            if oS == 1 and oD == half: return "a"
            if oS == 1 and len(De) == 1 and De[0] == Sv[0] ^ (1 << i): return "b"
            if oS == 2 and popcount(Sv[0] ^ Sv[1]) == 1 and len(De) == 1:
                w = De[0]
                for v in Sv:
                    if w == v ^ (1 << i): return "c"
            return None
        L2 = [pr for pr in L1 if dma_fail(*pr) is None]
        L3 = [pr for pr in L2 if any(side(v, pr[0]) == pr[1] and (v ^ (1 << pr[0])) not in occset for v in occset)]
        sp = side(p, 0)  # placeholder
        if L1:
            if L2:
                if len(L2) == 1:
                    i, s = L2[0]
                    return "T2", ({p ^ (1 << i)} if side(p, i) == s else set())
                if L3:
                    return "T3", {p ^ (1 << i) for (i, s) in L3 if side(p, i) == s and (p ^ (1 << i)) not in occset}
                out = set()
                for (i, s) in L2:
                    if side(p, i) == s and any(inQb(q) and side(q, i) == s and q not in occset for q in self.nbrs(p)):
                        out.add(p ^ (1 << i))
                return "T4", out
            for cond in "abc":
                prs = [pr for pr in L1 if dma_fail(*pr) == cond]
                if not prs: continue
                out = set()
                for (i, s) in prs:
                    Sv = [v for v in occset if side(v, i) == s]
                    if cond == "a":
                        v = Sv[0]
                        if p == v ^ (1 << i): out.add(v)
                    elif cond == "b":
                        v = Sv[0]
                        if p == v: out |= {q for q in self.nbrs(p) if inQb(q) and side(q, i) == s}
                    else:
                        w = Dempty(i, s)[0]
                        v = w ^ (1 << i); v2 = [u for u in Sv if u != v][0]
                        if p == v: out.add(v2)
                return "T5." + cond, out
            raise AssertionError("L1 nonempty, L2 empty, no DMA failure")
        if len(occset) < size:
            out = set()
            for (i, s) in L0:
                if side(p, i) == s and (p ^ (1 << i)) not in occset:
                    out.add(p ^ (1 << i))
            t6 = any(side(v, i) == s and (v ^ (1 << i)) not in occset for (i, s) in L0 for v in occset)
            if t6: return "T6", out
            out = set()
            for (i, s) in L0:
                if side(p, i) == s:
                    out |= {q for q in self.nbrs(p) if inQb(q) and side(q, i) == s and q not in occset}
            return "T7", out
        return "T8", {q for q in self.nbrs(p) if q not in occset}

    def qb_nodes(self, free, base):
        key = (tuple(free), base)
        if not hasattr(self, "_qb"): self._qb = {}
        if key not in self._qb:
            fixed = base
            for i in free: fixed &= ~(1 << i)
            nodes = []
            for bits in range(1 << len(free)):
                x = fixed
                for j, i in enumerate(free):
                    if (bits >> j) & 1: x |= 1 << i
                nodes.append(x)
            self._qb[key] = nodes
        return self._qb[key]

def in_UH(cube, occ):
    occ = set(occ)
    if len(occ) == (1 << cube.d): return True
    if len(occ) == 2 and popcount(min(occ) ^ max(occ)) == 1: return True
    if len(occ) == 3:
        a, b, c = sorted(occ)
        ds = sorted(popcount(x ^ y) for x, y in ((a, b), (a, c), (b, c)))
        if ds == [1, 1, 2]: return True
    return False

def run(cube, pos, rng, max_epochs, trace=False):
    k = len(pos)
    order = list(range(k)); rng.shuffle(order)
    pos = list(pos)
    for ep in range(max_epochs):
        if len(set(pos)) == 1: return ep, None
        for j in order:
            occ = set(pos)
            if len(occ) == 1: break
            task, dests = cube.moves(occ, pos[j])
            if trace: print(ep, j, sorted(occ), pos[j], task, sorted(dests))
            if dests:
                pos[j] = rng.choice(sorted(dests))
    if len(set(pos)) == 1: return max_epochs, None
    return None, pos

def random_start(cube, rng, kmax):
    while True:
        n = 1 << cube.d
        m = rng.randint(2, min(n, kmax))
        occ = rng.sample(range(n), m)
        if in_UH(cube, occ): continue
        k = rng.randint(m, kmax + 2)
        pos = occ + [rng.choice(occ) for _ in range(k - m)]
        rng.shuffle(pos)
        return pos

if __name__ == "__main__":
    d = int(sys.argv[1]); trials = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    kmax = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    rng = random.Random(seed); cube = Cube(d)
    worst = 0; fails = 0
    for t in range(trials):
        pos = random_start(cube, rng, kmax)
        ep, bad = run(cube, pos, random.Random(rng.random()), 40 * d)
        if ep is None:
            fails += 1
            if fails <= 3: print("FAIL start", pos, "end", sorted(set(bad)))
        else: worst = max(worst, ep)
    print(f"d={d} trials={trials} fails={fails} worst_epochs={worst}")
