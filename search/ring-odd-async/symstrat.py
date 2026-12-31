"""Search for a symmetric strategy on the abstract space of symmetric
tower-less configurations (a, c, b), a >= 1, c >= 1, b >= 0, a + b + c = h,
n = 2h + 1 (A twins across the even hole 2a, B twins across the odd hole
2b + 1, side holes c).

Moves (twin pairs): Ain (a-1, c+1), Aout (a+1, c-1), Bin (b-1, c+1),
Bout (b+1, c-1). F = (1, 1, h-2) forms the tower (A twins step onto the axis).

Constraint (completion must be well defined): the asymmetric configuration X
obtained when only one twin has moved determines the edge. Undirected
A-edge with larger endpoint (a, b) [i.e. {(a,b),(a-1,b)}] shares X with the
A-edge of larger endpoint (b+1, a-1); B-edge with larger endpoint (a, b)
[{(a,b),(a,b-1)}] shares X with B-edge of larger endpoint (b, a).
At most one edge of each such pair may be used; self-paired edges are
forbidden. Exception: the tower edge of F (larger endpoint (1, h-2)) pairs
with the A-edge of the 4-block (h-1, 0); this pair is allowed (handled by the
special rule in the algorithm).
Used directed edges must be acyclic and lead every point to F.
"""
import sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType


def solve(h, extra=None):
    pts = [(a, b) for a in range(1, h) for b in range(0, h) if h - a - b >= 1]
    P = {p: i for i, p in enumerate(pts)}
    F = (1, h - 2)
    vid = [0]

    def new():
        vid[0] += 1
        return vid[0]
    moves = {}  # (p, name) -> (var, target, edgekey)
    for (a, b) in pts:
        c = h - a - b
        cand = {"Ain": (a - 1, b), "Aout": (a + 1, b), "Bin": (a, b - 1), "Bout": (a, b + 1)}
        for nm, t in cand.items():
            if t not in P:
                continue
            if nm in ("Ain", "Aout"):
                big = (a, b) if nm == "Ain" else t
                key = ("A", big)
            else:
                big = (a, b) if nm == "Bin" else t
                key = ("B", big)
            moves[((a, b), nm)] = (new(), t, key)
    S = Cadical153()
    # each non-F point exactly one move; F none (tower)
    for p in pts:
        vs = [v for (q, nm), (v, t, k) in moves.items() if q == p]
        if p == F:
            for v in vs:
                S.add_clause([-v])
            continue
        if not vs:
            return None
        S.add_clause(vs)
        for i in range(len(vs)):
            for j in range(i + 1, len(vs)):
                S.add_clause([-vs[i], -vs[j]])
    # edge usage
    used = {}
    for (p, nm), (v, t, key) in moves.items():
        used.setdefault(key, []).append(v)

    def partner(key):
        kind, (a, b) = key
        return ("A", (b + 1, a - 1)) if kind == "A" else ("B", (b, a))
    for key, vs in used.items():
        pk = partner(key)
        if pk == key:
            for v in vs:
                S.add_clause([-v])
        elif pk in used and key < pk:
            for v in vs:
                for w in used[pk]:
                    S.add_clause([-v, -w])
    # acyclicity via ranks: r(p) in 0..m, order encoding ge[p][k] <-> r(p) >= k
    m = len(pts)
    ge = {p: [None] + [new() for _ in range(m)] for p in pts}
    for p in pts:
        for k in range(1, m):
            S.add_clause([-ge[p][k + 1], ge[p][k]])
    for (p, nm), (v, t, key) in moves.items():
        # used -> r(p) > r(t): for all k: r(t) >= k -> r(p) >= k+1 ; and r(p) >= 1
        S.add_clause([-v, ge[p][1]])
        for k in range(1, m):
            S.add_clause([-v, -ge[t][k], ge[p][k + 1]])
        S.add_clause([-v, -ge[t][m]])
    if extra:
        extra(S, moves, pts)
    if not S.solve():
        return None
    model = set(x for x in S.get_model() if x > 0)
    strat = {}
    for (p, nm), (v, t, key) in moves.items():
        if v in model:
            strat[p] = nm
    return strat


if __name__ == "__main__":
    for h in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        s = solve(h)
        print("h =", h, "n =", 2 * h + 1, "SAT" if s else "UNSAT")
        if s:
            # print grid: rows b, columns a
            for b in range(h - 1, -1, -1):
                row = []
                for a in range(1, h):
                    if (a, b) == (1, h - 2):
                        row.append("  T ")
                    elif (a, b) in s:
                        row.append({"Ain": " A< ", "Aout": " A> ", "Bin": " Bv ", "Bout": " B^ "}[s[(a, b)]])
                    else:
                        row.append("  . ")
                print(f"b={b:2d} " + "".join(row))
