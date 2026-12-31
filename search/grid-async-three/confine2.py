"""Far lemma, finite part: confinement of a group of at most two robots that sees no third robot.

Two labelled robots A, B (the third robot is invisible to them; its activations change nothing),
round-robin activation, global controller, adversary resolving each requested move inside the orbit of
the stabiliser (in D4) of the mover's labelled view, walls = the north row 0 and the west column 0 of a
quarter plane (this covers the open plane, an edge and a corner; homes far from the corner see no wall).
Objective of the adversary: keep A within Manhattan distance rho of its home hA and B within rho of hB,
forever.  Instances: every home hA in [0, rho+2]^2 and every hB with |hB - hA| <= M (M = 2 rho + 2 by
default, beyond which the two robots can never become adjacent and each is a lone robot).
With 'lone' only robot A is simulated (B absent).
usage: python confine2.py rho [M] [lone]"""
import sys, itertools
rho = int(sys.argv[1]); M = int(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2] != 'lone' else 2 * rho + 2
LONE = 'lone' in sys.argv
DIRS = [(-1, 0), (0, 1), (1, 0), (0, -1)]
D4 = [((1, 0), (0, 1)), ((0, -1), (1, 0)), ((-1, 0), (0, -1)), ((0, 1), (-1, 0)),
      ((1, 0), (0, -1)), ((-1, 0), (0, 1)), ((0, 1), (1, 0)), ((0, -1), (-1, 0))]
def act(g, v): return (g[0][0] * v[0] + g[0][1] * v[1], g[1][0] * v[0] + g[1][1] * v[1])
def inside(p): return p[0] >= 0 and p[1] >= 0
def md(p, q): return abs(p[0] - q[0]) + abs(p[1] - q[1])

def solve(hA, hB):
    homes = [hA] if LONE else [hA, hB]
    k = len(homes)
    balls = [[(h[0] + a, h[1] + b) for a in range(-rho, rho + 1) for b in range(-rho, rho + 1)
              if abs(a) + abs(b) <= rho and inside((h[0] + a, h[1] + b))] for h in homes]
    states = [(ps, t) for ps in itertools.product(*balls) for t in range(k)]
    SUC = {}
    for ps, t in states:
        p = ps[t]
        cont = {}
        for v in DIRS:
            q = (p[0] + v[0], p[1] + v[1])
            cont[v] = 'wall' if not inside(q) else frozenset(j for j in range(k) if j != t and ps[j] == q)
        G = [g for g in D4 if all(cont[act(g, v)] == cont[v] for v in DIRS)]
        opts = [[(ps, (t + 1) % k)]]
        for v in DIRS:
            if cont[v] == 'wall': continue
            outs = []
            for w in {act(g, v) for g in G}:
                q = list(ps); q[t] = (p[0] + w[0], p[1] + w[1]); q = tuple(q)
                outs.append('X' if md(q[t], homes[t]) > rho else (q, (t + 1) % k))
            opts.append(outs)
        SUC[(ps, t)] = opts
    lose = set(); ch = True
    while ch:
        ch = False
        for s in states:
            if s in lose: continue
            if any(all(o == 'X' or o in lose for o in outs) for outs in SUC[s]): lose.add(s); ch = True
    start = tuple(homes)
    return [t for t in range(k) if (start, t) in lose]

bad = 0; n = 0
for a1 in range(rho + 3):
    for a2 in range(rho + 3):
        hA = (a1, a2)
        if LONE:
            n += 1
            if solve(hA, None): bad += 1; print('lost lone home', hA)
            continue
        for d1 in range(-M, M + 1):
            for d2 in range(-M, M + 1):
                if abs(d1) + abs(d2) > M: continue
                hB = (a1 + d1, a2 + d2)
                if not inside(hB): continue
                n += 1
                r = solve(hA, hB)
                if r: bad += 1; (bad <= 10) and print('lost: homes', hA, hB, 'turns', r)
print('rho', rho, 'M', M, 'lone' if LONE else 'pair', 'instances', n, 'lost', bad)
