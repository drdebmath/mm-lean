"""Session 6 (13 Nov 2026): the T2 sub-lemma, tested.  Statement (T2_epoch): if at round t the set
has b >= 4, is not full, and applies T2 with the cut c (L2 = {c}), then at some round t' <= t + k
either b has dropped, or the set applies T5 (L1 nonempty, L2 empty); and at every round in
between the set applies T2 with the same cut c.  Random runs, every T2 round of every run checked."""
import sys, random, collections
from sim import *
from lemma3 import lsets

def run(d, trials, kmax, seed):
    c = Cube(d); rng = random.Random(seed); stats = collections.Counter(); bad = []
    for _ in range(trials):
        pos = random_start(c, rng, kmax); k = len(pos); order = list(range(k)); rng.shuffle(order)
        hist = []
        for ep in range(30):
            for j in order:
                occ = frozenset(pos); hist.append(occ)
                if len(occ) == 1: break
                _, ds = c.moves(set(occ), pos[j])
                if ds: pos[j] = rng.choice(sorted(ds))
            if len(set(pos)) == 1: break
        hist.append(frozenset(pos))
        for t, occ in enumerate(hist):
            b, L0, L1, L2 = lsets(c, occ) if len(occ) > 1 else (0, [], [], [])
            if b < 4 or len(occ) == 1 << b or c.moves(set(occ), next(iter(occ)))[0] != "T2": continue
            cut = L2[0]; ok = False; stats["T2 rounds"] += 1
            for u in range(t + 1, min(t + k, len(hist) - 1) + 1):
                o = hist[u]
                if len(o) == 1: ok = True; break
                b2, _, L1n, L2n = lsets(c, o)
                if b2 < b: ok = True; stats["b drops"] += 1; break
                if L1n and not L2n: ok = True; stats["T5"] += 1; break
                if L2n != [cut]: break
            if not ok and t + k < len(hist) - 1: bad.append((sorted(occ), cut))
    print(f"d={d} trials={trials}: {dict(stats)}; failures {len(bad)} {bad[:2]}")

if __name__ == "__main__":
    run(4, 1500, 24, 1); run(5, 300, 24, 2)
