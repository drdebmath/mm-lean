"""Minimum number of shared-X conflicts (pairs of used partner edges, or used
self-paired edges) needed by a symmetric strategy; MaxSAT (RC2)."""
import sys
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

def solve(h):
    pts = [(a, b) for a in range(1, h) for b in range(0, h) if h - a - b >= 1]
    P = set(pts); F = (1, h - 2)
    W = WCNF(); top = [0]
    def new():
        top[0] += 1; return top[0]
    moves = {}
    for (a, b) in pts:
        for nm, t in {"Ain": (a-1, b), "Aout": (a+1, b), "Bin": (a, b-1), "Bout": (a, b+1)}.items():
            if t not in P: continue
            big = (a, b) if nm in ("Ain", "Bin") else t
            moves[((a, b), nm)] = (new(), t, (nm[0], big))
    for p in pts:
        vs = [v for (q, nm), (v, t, k) in moves.items() if q == p]
        if p == F:
            for v in vs: W.append([-v])
            continue
        W.append(vs)
        for i in range(len(vs)):
            for j in range(i+1, len(vs)): W.append([-vs[i], -vs[j]])
    used = {}
    for (p, nm), (v, t, key) in moves.items(): used.setdefault(key, []).append(v)
    def partner(key):
        kind, (a, b) = key
        return ("A", (b+1, a-1)) if kind == "A" else ("B", (b, a))
    confl = []
    for key, vs in used.items():
        pk = partner(key)
        if pk == key:
            for v in vs:
                z = new(); W.append([-v, z]); W.append([-z], weight=1); confl.append((z, key, None))
        elif pk in used and key < pk:
            for v in vs:
                for w in used[pk]:
                    z = new(); W.append([-v, -w, z]); W.append([-z], weight=1); confl.append((z, key, pk))
    m = len(pts)
    ge = {p: [None] + [new() for _ in range(m)] for p in pts}
    for p in pts:
        for k in range(1, m): W.append([-ge[p][k+1], ge[p][k]])
    for (p, nm), (v, t, key) in moves.items():
        W.append([-v, ge[p][1]])
        for k in range(1, m): W.append([-v, -ge[t][k], ge[p][k+1]])
        W.append([-v, -ge[t][m]])
    r = RC2(W); model = set(x for x in r.compute() if x > 0)
    strat = {p: nm for (p, nm), (v, t, k) in moves.items() if v in model}
    return r.cost, strat, [(k, pk) for z, k, pk in confl if z in model]

if __name__ == "__main__":
    for h in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        cost, s, c = solve(h)
        print("h", h, "n", 2*h+1, "min conflicts", cost, c)
        for b in range(h-1, -1, -1):
            print(f"b={b:2d} " + "".join("  T " if (a,b)==(1,h-2) else {"Ain":" A< ","Aout":" A> ","Bin":" Bv ","Bout":" B^ "}.get(s.get((a,b)),"  . ") for a in range(1,h)))
