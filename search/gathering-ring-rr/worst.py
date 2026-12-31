# Worst gathering time of GATHERRING (gring.py's reading) per start and order, with the run.
import itertools, sys
from gring import moves, unsolvable, task
def worst_run(n, k, start, perm):
    memo = {}
    def f(state):
        conf, ph = state
        if len(set(conf)) == 1: return (0, [])
        if state in memo: return memo[state]
        j = perm[ph]; occ = frozenset(conf); best = None
        for y in moves(occ, n, conf[j]):
            c2 = list(conf); c2[j] = y
            r, path = f((tuple(c2), (ph + 1) % k))
            if best is None or r + 1 > best[0]: best = (r + 1, [(j, conf[j], y)] + path)
        memo[state] = best; return best
    return f((tuple(start), 0))
def scan(n, k, distinct=False):
    best = (0, None); seen = set()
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
            r, path = worst_run(n, k, pos, perm)
            if r > best[0]: best = (r, (pos, perm, path))
    return best
if __name__ == "__main__":
    n, k = int(sys.argv[1]), int(sys.argv[2]); d = len(sys.argv) > 3
    r, (pos, perm, path) = scan(n, k, d)
    ep = -(-r // k)
    print(f"n={n} k={k}{' distinct' if d else ''}: worst {r} rounds = {ep} epochs (n-3 = {n-3})"
          f"{'  EXCEEDS' if ep > n - 3 else ''}")
    if len(sys.argv) > 4:
        print(" start", pos, "order", perm)
        conf = list(pos)
        for t, (j, a, b) in enumerate(path):
            conf[j] = b
            print(f"  round {t:2d} robot {j}: {a} -> {b}   occupancy {[conf.count(x) for x in range(n)]}  task {task(frozenset(conf), n)[0]}")
