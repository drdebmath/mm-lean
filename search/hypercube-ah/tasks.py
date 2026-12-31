"""Session 4 (13 Nov 2026): the source's Lemmas 3-11 (Table 1 transitions, H1-H3) tested
exhaustively.  Every reachable state from an admitted start (robots labelled by their place in
the round-robin order, every adversary choice), on Q_d with k robots.  For each move made from a
set with b >= 4 (Tasks T2-T8):
  * H1: if b is unchanged and the set changes, the task of the new set must be one the lemma allows;
  * H3: the move never creates the full Q_b (b of the new set);
  * the time per dimension: the longest run of rounds with b constant and >= 4 (a cycle would be a
    failure), reported in rounds and in rounds / k (epochs).
Usage: tasks.py k d   (corrected move of class 4.4, the default of sim.py)."""
import sys, itertools, collections
from sim import *

ALLOWED = {  # Lemmas 3-11 (T5.a/b/c are T5.i/ii/iii)
 "T2": {"T2", "T5.a", "T5.b", "T5.c"},
 "T3": {"T2", "T3", "T4", "T5.a", "T5.b", "T5.c"},
 "T4": {"T2", "T4", "T5.a", "T5.b", "T5.c"},
 "T5.a": {"T5.a", "T5.b"},
 "T5.b": {"T5.c", "T2"},
 "T5.c": {"T5.c", "T2"},
 "T6": {"T2", "T3", "T4", "T5.a", "T5.b", "T5.c"},
 "T7": {"T2", "T3", "T4", "T5.a", "T5.b", "T5.c", "T6"},
 "T8": {"T5.a", "T5.b"},
}

def check(k, d):
    c = Cube(d); n = 1 << d
    def b_of(occ): return len(c.mbh(occ)[0])
    def task(occ): return c.moves(occ, next(iter(occ)))[0] if len(occ) > 1 else "G"
    def nexts(st):
        pos, i = st
        occ = set(pos)
        if len(occ) == 1: return []
        _, dests = c.moves(occ, pos[i])
        j = (i + 1) % k
        if not dests: return [(pos, j)]
        return [(pos[:i] + (q,) + pos[i+1:], j) for q in sorted(dests)]
    seen = set(); stack = []
    for pos in itertools.product(range(n), repeat=k):
        if len(set(pos)) > 1 and not in_UH(c, pos):
            s = (pos, 0)
            if s not in seen: seen.add(s); stack.append(s)
    bad = collections.Counter(); ex = {}; trans = collections.Counter(); h3 = 0
    succ = {}
    while stack:
        st = stack.pop()
        occ = frozenset(st[0]); b = b_of(occ)
        ns = nexts(st); succ[st] = ns
        for nx in ns:
            if nx not in seen: seen.add(nx); stack.append(nx)
            if b < 4: continue
            occ2 = frozenset(nx[0]); b2 = b_of(occ2)
            if len(occ2) == (1 << b2) and len(occ2) > 1: h3 += 1
            if occ2 == occ: continue
            t1, t2 = task(occ), task(occ2)
            if t1 == "T8" or b2 == b:
                trans[(t1, t2 if b2 == b else "b%+d" % (b2 - b))] += 1
                if t2 not in ALLOWED[t1] and not (t1 == "T8" and b2 != b + 1):
                    bad[(t1, t2, b2 - b)] += 1
                    ex.setdefault((t1, t2, b2 - b), (st, nx))
    # longest stretch of rounds at constant b >= 4
    memo = {}; worst = collections.Counter(); cyc = None
    sys.setrecursionlimit(1000000)
    for s0 in succ:
        if s0 in memo or b_of(frozenset(s0[0])) < 4: continue
        stack2 = [(s0, 0)]; onstack = {s0}
        while stack2:
            st, idx = stack2[-1]; B = b_of(frozenset(st[0]))
            same = [x for x in succ.get(st, []) if b_of(frozenset(x[0])) == B]
            if idx < len(same):
                stack2[-1] = (st, idx + 1); x = same[idx]
                if x in onstack: cyc = (st, x); break
                if x not in memo: stack2.append((x, 0)); onstack.add(x)
            else:
                memo[st] = 0 if not same else 1 + max(memo[x] for x in same)
                worst[B] = max(worst[B], memo[st]); onstack.discard(st); stack2.pop()
        if cyc: break
    print(f"d={d} k={k} states={len(seen)} H3-violations={h3} cycle-at-constant-b={cyc}")
    for B in sorted(worst): print(f"   b={B}: longest stretch {worst[B]} rounds = {worst[B]/k:.2f} epochs")
    for key, v in sorted(trans.items()): print("   ", key, v)
    for key, v in bad.items(): print("   NOT ALLOWED", key, v, ex[key])

if __name__ == "__main__":
    check(int(sys.argv[1]), int(sys.argv[2]))

def random_check(d, trials, kmax, seed=1):
    """The same checks on random runs (random admitted start with up to kmax robots, random order
    and choices): Table 1 transitions while b is constant and >= 4, H3, and the longest stretch at
    constant b >= 4 in epochs."""
    import random
    rng = random.Random(seed); c = Cube(d)
    def b_of(occ): return len(c.mbh(occ)[0])
    def task(occ): return c.moves(occ, next(iter(occ)))[0] if len(occ) > 1 else "G"
    bad = collections.Counter(); ex = {}; trans = collections.Counter(); h3 = 0; worst = 0
    for _ in range(trials):
        pos = random_start(c, rng, kmax); k = len(pos)
        order = list(range(k)); rng.shuffle(order)
        stretch_start = 0; t = 0; curb = b_of(set(pos))
        for ep in range(40 * d):
            for j in order:
                occ = frozenset(pos); b = b_of(occ)
                if len(occ) == 1: break
                _, dests = c.moves(occ, pos[j])
                if dests: pos[j] = rng.choice(sorted(dests))
                t += 1
                occ2 = frozenset(pos); b2 = b_of(occ2)
                if b2 != curb:
                    if curb >= 4: worst = max(worst, (t - stretch_start) / k)
                    curb = b2; stretch_start = t
                if b < 4: continue
                if len(occ2) == (1 << b2) and len(occ2) > 1: h3 += 1
                if occ2 == occ: continue
                t1, t2 = task(occ), task(occ2)
                if t1 == "T8" or b2 == b:
                    trans[(t1, t2 if b2 == b else "b%+d" % (b2 - b))] += 1
                    if t2 not in ALLOWED[t1] and not (t1 == "T8" and b2 != b + 1):
                        bad[(t1, t2, b2 - b)] += 1
                        ex.setdefault((t1, t2, b2 - b), (sorted(occ), sorted(occ2)))
            if len(set(pos)) == 1: break
    print(f"random d={d} trials={trials} kmax={kmax}: H3-violations={h3} longest stretch at constant b>=4: {worst:.2f} epochs")
    for key, v in sorted(trans.items()): print("   ", key, v)
    for key, v in bad.items(): print("   NOT ALLOWED", key, v, ex[key])
