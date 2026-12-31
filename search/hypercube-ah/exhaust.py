"""Exhaustive check of Task T1 on Q_3 under round robin: robots are labelled by their place in the
order (so every start and every order is one tuple of positions); the adversary resolves every
choice.  A cycle of non-gathered states reachable from an admitted start is an execution that never
gathers; otherwise the longest path bounds the rounds."""
import sys, itertools
import sim
from sim import *

def check(k, fix, d=3):
    sim.use_fix(fix)
    c = Cube(d); n = 1 << d
    succ = {}
    def nexts(st):
        pos, i = st
        occ = set(pos)
        if len(occ) == 1: return []
        _, dests = c.moves(occ, pos[i])
        j = (i + 1) % k
        if not dests: return [(pos, j)]
        return [(pos[:i] + (q,) + pos[i+1:], j) for q in sorted(dests)]
    starts = [(pos, 0) for pos in itertools.product(range(n), repeat=k)
              if len(set(pos)) > 1 and not in_UH(c, pos)]
    # iterative DFS with colours; longest path to a gathered state (rounds)
    WHITE, GREY, BLACK = 0, 1, 2
    colour = {}; longest = {}
    for s0 in starts:
        if s0 in colour: continue
        stack = [(s0, iter(nexts(s0)))]; colour[s0] = GREY
        while stack:
            st, it = stack[-1]
            nxt = next(it, None)
            if nxt is None:
                stack.pop(); colour[st] = BLACK
                ns = nexts(st)
                longest[st] = 0 if not ns else 1 + max(longest[n] for n in ns)
                continue
            col = colour.get(nxt, WHITE)
            if col == GREY:
                return ("CYCLE", st, nxt, [s for s, _ in stack][:3])
            if col == WHITE:
                colour[nxt] = GREY; stack.append((nxt, iter(nexts(nxt))))
    worst = max(longest[s] for s in starts)
    return ("OK", len(colour), worst, -(-worst // k))

if __name__ == "__main__":
    k = int(sys.argv[1]); fix = sys.argv[2] == "fix"; d = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    sys.setrecursionlimit(10000)
    print("d", d, "k", k, "fix" if fix else "source", check(k, fix, d))
