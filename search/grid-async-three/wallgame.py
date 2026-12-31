"""Local game for three robots near walls (and in the open plane), phi = 1, no chirality.

Model (over-approximation of any real algorithm, as in search/grid-async-stop/game3c.py):
  * 3 labelled robots ("generic colours"); round-robin activation (robot `turn` acts);
  * a global controller chooses the action of the active robot: stay, or a requested direction;
  * the adversary replaces the requested direction by its image under any element of the
    stabiliser (in D4) of the mover's labelled view; the view = contents of the 4 neighbours,
    each 'wall' or the set of labels there (the own node is invariant under D4).

Walls.  Each axis has a context: rows 'F' (no N/S wall within reach), 'N' (north wall: rows are
absolute, boundary row 0, robots at rows >= 0, kept while min row <= 1) or 'S' (boundary row 0,
robots at rows <= 0, kept while max row >= -1); columns likewise 'F', 'W', 'E'.  From 'F' a move that
extends the bounding box outwards may bring a wall into reach: the CONTROLLER chooses (this
over-approximates the robots: in reality the distance to the wall is fixed).

Phase 1 (safety).  Controller wins if it forces the spread (bounding-box side minus 1) above D.
Starts: EVERY state with spread <= D, in every wall context (connected or not).
Phase 2 (drift).  Open plane only (context F/F, no summons).  A non-aligned period starts in any
safe non-aligned F/F state; the controller wins if it forces the displacement of the anchor (the
bounding-box corner) to Chebyshev distance > R before the configuration becomes aligned, while the
adversary stays in phase-1-safe states.

usage: python wallgame.py D R [plane]      ('plane': F/F context only, no summons)
"""
import sys, itertools, time
from collections import defaultdict

D = int(sys.argv[1]); R = int(sys.argv[2]); PLANE = 'plane' in sys.argv[3:]
DIRS = [(-1, 0), (0, 1), (1, 0), (0, -1)]          # N E S W
D4 = [((1, 0), (0, 1)), ((0, -1), (1, 0)), ((-1, 0), (0, -1)), ((0, 1), (-1, 0)),
      ((1, 0), (0, -1)), ((-1, 0), (0, 1)), ((0, 1), (1, 0)), ((0, -1), (-1, 0))]
def act(g, v): return (g[0][0] * v[0] + g[0][1] * v[1], g[1][0] * v[0] + g[1][1] * v[1])

def inside(p, rc, cc):
    r, c = p
    if rc == 'N' and r < 0: return False
    if rc == 'S' and r > 0: return False
    if cc == 'W' and c < 0: return False
    if cc == 'E' and c > 0: return False
    return True

def content(ps, i, v, rc, cc):
    q = (ps[i][0] + v[0], ps[i][1] + v[1])
    if not inside(q, rc, cc): return 'wall'
    return frozenset(j for j in range(3) if j != i and ps[j] == q)

def stab(ps, i, rc, cc):
    cont = {v: content(ps, i, v, rc, cc) for v in DIRS}
    return [g for g in D4 if all(cont[act(g, v)] == cont[v] for v in DIRS)], cont

def spread(ps):
    return max(max(p[0] for p in ps) - min(p[0] for p in ps), max(p[1] for p in ps) - min(p[1] for p in ps))

def aligned(ps): return len({p[0] for p in ps}) == 1 or len({p[1] for p in ps}) == 1

def canon(ps, rc, cc):
    """normalise a raw configuration in context (rc, cc); returns (ps, rc, cc), offset of translation"""
    rmin = min(p[0] for p in ps); rmax = max(p[0] for p in ps)
    cmin = min(p[1] for p in ps); cmax = max(p[1] for p in ps)
    dr = dc = 0
    if rc == 'N' and rmin >= 2: rc = 'F'
    if rc == 'S' and rmax <= -2: rc = 'F'
    if cc == 'W' and cmin >= 2: cc = 'F'
    if cc == 'E' and cmax <= -2: cc = 'F'
    if rc == 'F': dr = rmin
    if cc == 'F': dc = cmin
    return (tuple((p[0] - dr, p[1] - dc) for p in ps), rc, cc), (dr, dc)

def successors(state):
    """list over controller options of a list over adversary outcomes of a list over summon
    alternatives of ('X',) or (next_state, translation_offset)"""
    ps, rc, cc, t = state
    G, cont = stab(ps, t, rc, cc)
    opts = [[[((ps, rc, cc, (t + 1) % 3), (0, 0))]]]
    for v in DIRS:
        if cont[v] == 'wall': continue
        outs = []
        for w in {act(g, v) for g in G}:
            q = list(ps); old = q[t]; q[t] = (old[0] + w[0], old[1] + w[1]); q = tuple(q)
            alts = []
            rcs = [rc]; ccs = [cc]
            if not PLANE:
                if rc == 'F':
                    if w == (-1, 0) and q[t][0] < min(p[0] for p in ps): rcs.append('N*')
                    if w == (1, 0) and q[t][0] > max(p[0] for p in ps): rcs.append('S*')
                if cc == 'F':
                    if w == (0, -1) and q[t][1] < min(p[1] for p in ps): ccs.append('W*')
                    if w == (0, 1) and q[t][1] > max(p[1] for p in ps): ccs.append('E*')
            for r2 in rcs:
                for c2 in ccs:
                    qq = q
                    rr, cx = r2, c2
                    # summoned wall: the new extreme robot is at distance 1 from the boundary row/col
                    if r2 == 'N*': m = min(p[0] for p in qq); qq = tuple((p[0] - m + 1, p[1]) for p in qq); rr = 'N'
                    if r2 == 'S*': m = max(p[0] for p in qq); qq = tuple((p[0] - m - 1, p[1]) for p in qq); rr = 'S'
                    if c2 == 'W*': m = min(p[1] for p in qq); qq = tuple((p[0], p[1] - m + 1) for p in qq); cx = 'W'
                    if c2 == 'E*': m = max(p[1] for p in qq); qq = tuple((p[0], p[1] - m - 1) for p in qq); cx = 'E'
                    if spread(qq) > D: alts.append(('X',)); continue
                    (n, rr2, cc2), off = canon(qq, rr, cx)
                    # translation offset is only meaningful in the open plane (F/F)
                    alts.append(((n, rr2, cc2, (t + 1) % 3), off))
            outs.append(alts)
        opts.append(outs)
    return opts

def all_starts():
    ctxs_r = ['F'] if PLANE else ['F', 'N', 'S']
    ctxs_c = ['F'] if PLANE else ['F', 'W', 'E']
    res = set()
    for rc in ctxs_r:
        rows = {'F': range(0, D + 1), 'N': range(0, D + 2), 'S': range(-D - 1, 1)}[rc]
        for cc in ctxs_c:
            cols = {'F': range(0, D + 1), 'W': range(0, D + 2), 'E': range(-D - 1, 1)}[cc]
            cells = [(r, c) for r in rows for c in cols]
            for ps in itertools.product(cells, repeat=3):
                if spread(ps) > D: continue
                (n, r2, c2), _ = canon(ps, rc, cc)
                if (r2, c2) != (rc, cc): continue
                for t in range(3): res.add((n, rc, cc, t))
    return res

if __name__ == '__main__':
    t0 = time.time()
    starts = all_starts()
    ST = set(starts); todo = list(starts); SUC = {}
    while todo:
        s = todo.pop(); SUC[s] = op = successors(s)
        for outs in op:
            for alts in outs:
                for a in alts:
                    if a[0] != 'X' and a[0] not in ST: ST.add(a[0]); todo.append(a[0])
    print('D', D, 'plane' if PLANE else 'walls', 'states', len(ST), 'starts', len(starts), '%.1fs' % (time.time() - t0))
    # attractor for the controller (least fixed point), by repeated sweeps
    lose = set()
    def ctrl_wins(s):
        for outs in SUC[s]:
            if all(any(a[0] == 'X' or a[0] in lose for a in alts) for alts in outs): return True
        return False
    changed = True
    while changed:
        changed = False
        for s in ST:
            if s not in lose and ctrl_wins(s): lose.add(s); changed = True
    lost_starts = [s for s in starts if s in lose]
    print('phase 1: controller forces spread > D from', len(lose), 'states;', len(lost_starts), 'of the starts')
    byctx = defaultdict(int)
    for s in lost_starts: byctx[(s[1], s[2])] += 1
    print('   lost starts by context:', dict(byctx))
    for s in sorted(lost_starts, key=lambda s: spread(s[0]))[:8]: print('   e.g.', s, 'spread', spread(s[0]))
    safe = ST - lose
    import pickle
    pickle.dump({'D': D, 'plane': PLANE, 'lose': lose, 'ST': ST}, open('(temporary folder)' % (D, 'plane' if PLANE else 'walls'), 'wb'))
    # phase 2: open plane
    NA = [s for s in safe if s[1] == 'F' and s[2] == 'F' and not aligned(s[0])]
    anchors = [(a, b) for a in range(-R, R + 1) for b in range(-R, R + 1)]
    W2 = set(); changed = True
    while changed:
        changed = False
        for s in NA:
            for anc in anchors:
                if (s, anc) in W2: continue
                for outs in SUC[s]:
                    ok = True
                    for alts in outs:
                        # only plane outcomes (no summon) are relevant in the deep zone: take alts[0]
                        a = alts[0]
                        if a[0] == 'X' or a[0] in lose: continue          # adversary would not choose it
                        n = a[0]
                        if n[1] != 'F' or n[2] != 'F': ok = False; break  # cannot happen without summon
                        if aligned(n[0]): ok = False; break               # period over: adversary fine
                        na = (anc[0] + a[1][0], anc[1] + a[1][1])
                        if max(abs(na[0]), abs(na[1])) > R: continue      # drift exceeded: controller
                        if (n, na) not in W2: ok = False; break
                    if ok: W2.add((s, anc)); changed = True; break
    lost2 = [s for s in NA if (s, (0, 0)) in W2]
    print('phase 2: non-aligned safe plane states', len(NA), '; controller forces drift > %d from' % R, len(lost2))
    for s in lost2[:5]: print('   e.g.', s)
    print('total %.1fs' % (time.time() - t0))
