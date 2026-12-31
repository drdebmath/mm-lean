"""Sequential (synchronous-sequential) execution of alg.decide: exactly one robot is enabled in every
configuration.  Prints the period, and checks for every adjacent start (follower F, leader L/R)
that (i) exactly one robot is enabled at every step, (ii) every cycle that is reached visits every node; prints the number of cycles, their lengths
and the longest pre-period."""
import sys
from alg import decide, add, UNITS
from check import view_of

def step(conf, m, n):
    pos, cols = [conf[0], conf[2]], [conf[1], conf[3]]
    en = []
    for i in (0, 1):
        mv, nc = decide(view_of(pos, cols, i, m, n))
        if mv is not None or nc != cols[i]:
            en.append((i, mv, nc))
    assert len(en) == 1, (conf, en)
    i, mv, nc = en[0]
    if mv is not None and nc != cols[i]:
        pass  # move + colour change by the leader (P and C rules); follower is idle meanwhile
    cols[i] = nc
    if mv is not None: pos[i] = add(pos[i], mv)
    return (pos[0], cols[0], pos[1], cols[1]), i, mv

def run(m, n):
    starts = []
    for X in range(n):
        for Y in range(m):
            for d in UNITS:
                q = add((X, Y), d)
                if 0 <= q[0] < n and 0 <= q[1] < m:
                    for c in 'LR':
                        starts.append(((X, Y), 'F', q, c))
    cycles = set(); maxpre = 0
    for s in starts:
        seen, seq, c = {}, [], s
        while c not in seen:
            seen[c] = len(seq); seq.append(c); c, _, _ = step(c, m, n)
        cyc = frozenset(seq[seen[c]:]); cycles.add(cyc); maxpre = max(maxpre, seen[c])
    covers = all(len({p for c in cyc for p in (c[0], c[2])}) == m * n for cyc in cycles)
    return len(cycles), sorted(len(c) for c in cycles), covers, maxpre

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for m in range(lo, hi + 1):
        print(m, [run(m, n) for n in range(lo, hi + 1)], flush=True)
