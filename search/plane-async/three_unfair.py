# Does the library's three-colour SSYNC rule (ThreeColourWitness.threeColourRule) gather three
# robots under UNFAIR SSYNC (Nakai et al. 2021, Section 2.3): each round the adversary activates
# any nonempty subset of the ENABLED robots (a robot is enabled when its rule changes its colour
# or its position), all activated robots see the same configuration, and every move may be cut
# (non-rigid, at least DELTA travelled).  Exhaustive search over rounds up to a depth, with the
# stops {destination, half-way}; reports a reachable configuration with no enabled robot that is
# not gathered, and any repeated configuration on a path (an unfair non-gathering lasso).
# Usage: python3 three_unfair.py depth
import sys, itertools
from fractions import Fraction as Fr
A, B, C = 0, 1, 2
DELTA = Fr(1, 4)

def centre(pts):
    pts = list(pts); n = len(pts)
    return (sum(p[0] for p in pts)/n, sum(p[1] for p in pts)/n)

def rule(own, oc, others):
    pts = lambda c: {p for p, cc in others if cc == c}
    a, b, c = pts(A), pts(B), pts(C)
    if c: return (C, own) if oc == C else (oc, centre(c))
    if not b: return (B, own)
    if not a: return (A, centre({own} | {p for p, _ in others}))
    if oc == B: return (B, own)
    if oc == A: return (C, own) if own == centre(b) else (A, centre(b))
    return (oc, own)

def outs(conf):
    pos, col = conf
    res = []
    for i in range(3):
        others = [(pos[j], col[j]) for j in range(3) if j != i]
        res.append(rule(pos[i], col[i], others))
    return res

def d2(a, b): return (a[0]-b[0])**2 + (a[1]-b[1])**2

def rounds(conf):
    pos, col = conf
    o = outs(conf)
    en = [i for i in range(3) if o[i] != (col[i], pos[i])]
    for r in range(1, len(en)+1):
        for sub in itertools.combinations(en, r):
            opts = []
            for i in sub:
                nc, d = o[i]
                st = [d]
                h = ((pos[i][0]+d[0])/2, (pos[i][1]+d[1])/2)
                if h != pos[i] and d2(pos[i], h) >= DELTA*DELTA: st.append(h)
                opts.append([(i, nc, y) for y in st])
            for ch in itertools.product(*opts):
                p2, c2 = list(pos), list(col)
                for i, nc, y in ch: p2[i] = y; c2[i] = nc
                yield sub, (tuple(p2), tuple(c2))

def gathered(conf): return len(set(conf[0])) == 1

def search(start, depth):
    conf0 = (tuple(start), (A, A, A))
    bad = []
    def dfs(conf, d, path, onpath):
        if conf in onpath:
            if not gathered(conf): bad.append(('LASSO', path)); return True
            return False
        en = list(rounds(conf))
        if not en:
            if not gathered(conf): bad.append(('STUCK', path)); return True
            return False
        if d == 0: return False
        onpath.add(conf)
        for sub, c2 in en:
            if dfs(c2, d-1, path + [(sub, c2)], onpath): return True
        onpath.discard(conf)
        return False
    dfs(conf0, depth, [], set())
    return bad

F = Fr
STARTS = [[(F(0), F(0)), (F(4), F(0)), (F(1), F(3))], [(F(0), F(0)), (F(2), F(0)), (F(4), F(0))],
          [(F(0), F(0)), (F(0), F(0)), (F(2), F(0))], [(F(0), F(0)), (F(1), F(0)), (F(4), F(0))]]
if __name__ == '__main__':
    D = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    for s in STARTS:
        b = search(s, D)
        print([tuple(map(str, p)) for p in s], 'BAD' if b else 'ok')
        for kind, path in b:
            print(' ', kind)
            for sub, (p, c) in path: print('   ', sub, [tuple(map(str, q)) for q in p], c)
