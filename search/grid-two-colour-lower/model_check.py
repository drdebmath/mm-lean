"""Independent check against the Lean model (Assemble/LuminousGridVariants.lean, assembleChirality).

The rule is a function of the VIEW: own colour, content of the own node (count per colour), and
the canonical copy of the four neighbours (the least of the four rotated copies).  The scheduler
gives each robot ANY rotation that realises the canonical copy, and the move is read through it.
Here the rule is computed on the canonical copy only (as the Lean rule `Rw` will be), and for
every round of the run from the designated start, on every grid with sides 2..N, and for EVERY
admissible rotation of each robot, the resulting robot is compared with the simulator tsim.step.
So: (1) the scheduler never has an effective choice, (2) the run of the model is the run of tsim."""
import sys
from tsim import step
from v2 import T
from check_phases import s0   # runs the lemma checks once, then gives the designated starts

DR = (-1, 0, 1, 0); DC = (0, 1, 0, -1)
WALL = 'wall'


def content(bots, p):
    return (sum(1 for b in bots if (b[0], b[1]) == p and b[2] == 0),
            sum(1 for b in bots if (b[0], b[1]) == p and b[2] == 1))


def nbhd(m, n, bots, p):
    out = []
    for d in range(4):
        q = (p[0] + DR[d], p[1] + DC[d])
        out.append(content(bots, q) if 0 <= q[0] < m and 0 <= q[1] < n else WALL)
    return tuple(out)


def key(c): return (0,) if c == WALL else (1,) + c


def rule(own, selfc, nb):
    """the table on a neighbourhood given in the frame of the view; returns (colour, direction or None)"""
    walls = [d for d in range(4) if nb[d] == WALL]
    occ = [d for d in range(4) if nb[d] != WALL and sum(nb[d]) > 0]
    tower = sum(selfc) == 2
    if tower:
        oc = own if selfc[own] == 2 else 1 - own
        rel = 1
    elif occ:
        p = occ[0]; oc = 0 if nb[p] == (1, 0) else 1
    else:
        rel = 0; oc = 0
    if len(walls) == 0:
        wt = 0; an = occ[0] if (occ and not tower) else 0
        if not tower: rel = 2 if occ else 0
    elif len(walls) == 1:
        wt = 1; an = walls[0]
        if not tower and occ: rel = 2 if p == (an + 2) % 4 else 3 if p == (an + 3) % 4 else 4
    else:
        wt = 2; a, b = walls
        an = a if b == (a + 1) % 4 else b
        if not tower and occ: rel = 2 if p == (an + 2) % 4 else 3
    v = (wt, rel, own, oc)
    if v not in T: return own, None
    col, mv = T[v]
    if mv == 0: return col, None
    if wt == 0: return (col, None) if rel < 2 else (col, (an + mv - 1) % 4)
    if wt == 1: return col, (an + mv) % 4
    return col, (an + mv + 1) % 4


N = int(sys.argv[1]) if len(sys.argv) > 1 else 12
rounds = 0; choices = 0
for m in range(2, N + 1):
    for n in range(2, N + 1):
        if m == 2 and n == 2: continue
        s = s0(m, n)
        x = (s[0][0], s[0][1], s[0][2], s[1][0], s[1][1], s[1][2])
        while True:
            bots = (x[:3], x[3:])
            y = step(m, n, x, T)
            for i in range(2):
                b = bots[i]; p = (b[0], b[1])
                nb = nbhd(m, n, bots, p)
                copies = [tuple(nb[(j + k) % 4] for j in range(4)) for k in range(4)]
                canon = min(copies, key=lambda c: tuple(key(z) for z in c))
                adm = [k for k in range(4) if copies[k] == canon]
                choices += len(adm) > 1
                for k in adm:
                    col, d = rule(b[2], content(bots, p), canon)
                    q = p
                    if d is not None:
                        w = (d + k) % 4
                        q2 = (p[0] + DR[w], p[1] + DC[w])
                        if 0 <= q2[0] < m and 0 <= q2[1] < n: q = q2
                    assert (q[0], q[1], col) == y[3 * i:3 * i + 3], (m, n, x, i, k)
            rounds += 1
            if y == x: break
            x = y
print('model check passed: sides 2..%d, %d rounds, %d robot-rounds with more than one admissible rotation' % (N, rounds, choices))
