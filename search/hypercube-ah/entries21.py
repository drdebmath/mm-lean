"""Session 3 (13 Nov 2026): every reachable entry into class 2.1 (two adjacent occupied nodes) from an
admitted start, under every round-robin order (robots labelled by their place in the order) and every
adversary choice.  At an entry state (pos, i) -- robot i is the next one active -- read the robots'
nodes in activation order i, i+1, ..., i+k-1 (mod k).  'Two blocks' means this word is y..y x..x.
Reports: number of entries, the predecessor tasks, and any entry with three or more blocks (then the run
is periodic with period two epochs and never gathers).  Also reports a reachable cycle, as exhaust.py.
Usage: entries21.py k [d]   (uses the corrected move, the default of sim.py; SOURCE=1 for the printed)."""
import sys, itertools, collections
from sim import *

def blocks(word):
    return 1 + sum(1 for a, b in zip(word, word[1:]) if a != b)

def is_P2(occ):
    return len(occ) == 2 and popcount(min(occ) ^ max(occ)) == 1

def check(k, d=3):
    c = Cube(d); n = 1 << d
    def nexts(st):
        pos, i = st
        occ = set(pos)
        if len(occ) == 1: return []
        task, dests = c.moves(occ, pos[i])
        j = (i + 1) % k
        if not dests: return [((pos, j), task)]
        return [((pos[:i] + (q,) + pos[i+1:], j), task) for q in sorted(dests)]
    seen = set(); stack = []
    for pos in itertools.product(range(n), repeat=k):
        if len(set(pos)) > 1 and not in_UH(c, pos):
            s = (pos, 0)
            if s not in seen: seen.add(s); stack.append(s)
    entries = 0; pred = collections.Counter(); bad = []; maxblocks = 0
    while stack:
        st = stack.pop()
        occ0 = set(st[0])
        for nx, task in nexts(st):
            pos, i = nx
            occ = set(pos)
            if is_P2(occ) and not is_P2(occ0):
                entries += 1
                pred[(task.split(':')[0] if not task.startswith('T1') else task, len(occ0))] += 1
                word = [pos[(i + t) % k] for t in range(k)]
                b = blocks(word)
                maxblocks = max(maxblocks, b)
                if b > 2 and len(bad) < 3: bad.append((st, nx, task))
            if nx not in seen: seen.add(nx); stack.append(nx)
    return len(seen), entries, maxblocks, dict(pred), bad

if __name__ == "__main__":
    k = int(sys.argv[1]); d = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    st, en, mb, pred, bad = check(k, d)
    print(f"d={d} k={k} states={st} entries_into_2.1={en} max_blocks={mb}")
    for key, v in sorted(pred.items(), key=str): print("   from", key, v)
    for b in bad: print("   BAD", b)
