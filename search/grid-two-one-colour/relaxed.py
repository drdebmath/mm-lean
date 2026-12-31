"""Two identical one-colour robots, FSYNC, phi = 2, common chirality (rotations only), terminating
exploration of the a x b grid.  The adversary S of the impossibility argument:
  * a robot that sees no wall (depth >= 2) and not its partner (distance > 2): its view is the same
    in every frame, so it either stays or (any step) is sent to its paired node (column c xor 1);
  * two robots that see no wall and see each other (or share a node): frames a half turn apart, so
    equal views, equal local actions, opposite global moves (midpoint fixed);
  * a robot that sees a wall: identity frame, any move.
RELAXED player (stronger than any program): every robot picks its action freely in every round,
except that the two robots of a 'pair' take opposite moves.  For every state with a robot in the
core (depth >= K) we compute all core nodes occupied in any state reachable from it; if the union
from each such state is smaller than the core, no program explores the grid against S (the first
state with a robot in the core is one of them, and no core node is visited before it)."""
import sys
from collections import deque

def run(a, b, K, verbose=False):
    def depth(p): return min(p[0], a - 1 - p[0], p[1], b - 1 - p[1])
    def ing(p): return 0 <= p[0] < a and 0 <= p[1] < b
    U = [(0, 1), (0, -1), (1, 0), (-1, 0)]
    def add(p, d): return (p[0] + d[0], p[1] + d[1])
    def dist(p, q): return abs(p[0] - q[0]) + abs(p[1] - q[1])
    def trap(p): return (p[0], p[1] ^ 1)
    def moves_free(p):           # sees a wall: any move (a move off the grid is a stay)
        out = {p}
        for d in U:
            q = add(p, d)
            if ing(q): out.add(q)
        return out
    def succ(s):
        P, Q = s
        dP, dQ = depth(P) >= 2, depth(Q) >= 2
        near = dist(P, Q) <= 2
        if dP and dQ and near:   # pair: opposite moves
            res = {(P, Q)}
            for d in U:
                res.add((add(P, d), (Q[0] - d[0], Q[1] - d[1])))
            return res
        def opts(X, deepX):
            if deepX and not near: return {X, trap(X)}
            return moves_free(X)
        return {(x, y) for x in opts(P, dP) for y in opts(Q, dQ)}
    nodes = [(r, c) for r in range(a) for c in range(b)]
    core = {p for p in nodes if depth(p) >= K}
    if not core: return None
    # sanity: trap partners of deep nodes are deep
    assert all(depth(trap(p)) >= 2 for p in nodes if depth(p) >= 2), "trap leaves the deep zone"
    worst = 0; worst_s = None
    memo = {}
    entries = [(P, Q) for P in nodes for Q in nodes if P in core or Q in core]
    for s0 in entries:
        seen = {s0}; dq = deque([s0]); cov = set()
        while dq:
            s = dq.popleft()
            for p in s:
                if p in core: cov.add(p)
            for t in succ(s):
                if t not in seen:
                    seen.add(t); dq.append(t)
        if len(cov) > worst: worst, worst_s = len(cov), s0
    return len(core), worst, worst_s

if __name__ == "__main__":
    for spec in sys.argv[1:]:
        a, b, K = map(int, spec.split(','))
        print(a, b, K, run(a, b, K), flush=True)
