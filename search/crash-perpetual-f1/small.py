"""Every designated start on the rings of 2 and 3 nodes (Algorithm 1 at f = 1, the strong crash
adversary of alg1.py).  check_start(n, start) is reused by ring3.py."""
import alg1, itertools
from collections import defaultdict
cols = [alg1.F(0), alg1.F(1), alg1.Bc(0), alg1.Bc(1), alg1.S1]

def check_start(n, start, k=3):
    G = {}; seen = {start}; stack = [start]
    while stack:
        s = stack.pop(); G[s] = alg1.succ(n, s)
        for t in G[s]:
            if t not in seen: seen.add(t); stack.append(t)
    for v in range(n):
        sub = {s for s in G if not any(s[0][i] == v and s[2] != i for i in range(k))}
        indeg = defaultdict(int)
        for s in sub:
            for t in G[s]:
                if t in sub: indeg[t] += 1
        q = [s for s in sub if indeg[s] == 0]; rem = 0
        while q:
            s = q.pop(); rem += 1
            for t in G[s]:
                if t in sub:
                    indeg[t] -= 1
                    if indeg[t] == 0: q.append(t)
        if rem < len(sub): return False
    return True

if __name__ == "__main__":
    for n in (2, 3):
        good = [(pos, col) for pos in itertools.product(range(n), repeat=3)
                for col in itertools.product(cols, repeat=3) if check_start(n, (pos, col, None))]
        print(n, len(good), good[:6])
