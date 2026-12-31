"""Size-independent check of the CAT3 algorithm (rules.py) for every ring with n >= NBIG.

Decomposition of a run on a large ring (report, Section 5.2):
 1. Start phase: rounds 0..TS-1, simulated jointly on the line Z with every crash schedule.
    At time TS every live robot must be at distance >= 2 (on the line) from every robot of the
    other team ("near separation"), and from then on no live robot of a team may move behind
    its team's backstop (the rearmost live position of the team at TS), so the near arc never
    produces an interaction.
 2. Independent phase: each team, in its own frame (forward = +; team A is mirrored), is
    explored alone on the line, with every crash schedule within the remaining budget.
    States are normalised to the team's extent E (the farthest node ever reached); robots more
    than R behind E are dropped, which is allowed only for crashed robots or disabled robots
    with empty neighbourhood; live robots must stay >= E - R + 3.
 3. Liveness: from every reachable state, the crash-free continuation is classified as
    frozen / moving (positive drift of E) / stuck (cycle without drift).  If both teams can
    reach a non-moving fate within a common budget, the far arc is never closed: FAIL.
 4. Meeting: for every budget-compatible pair of reachable team states, placed so that the
    nearest robots across the far arc are at distance d in {2, 3}, the joint line system is
    explored with the remaining budget: it must terminate (no correct robot enabled) with every
    node strictly between the two extents visited.
"""
import sys, itertools
sys.setrecursionlimit(100000)
from rules import TABLE, START

TS = 6
R = 6
F = 2

def step_views(pos, col):
    occ = {}
    for p, c in zip(pos, col): occ.setdefault(p, []).append(c)
    out = []
    for i, p in enumerate(pos):
        own = list(occ[p]); own.remove(col[i])
        L = tuple(sorted(occ.get(p - 1, ()))); Rr = tuple(sorted(occ.get(p + 1, ())))
        if L <= Rr: k, da, db = (col[i], tuple(sorted(own)), L, Rr), -1, +1
        else: k, da, db = (col[i], tuple(sorted(own)), Rr, L), +1, -1
        a = TABLE.get(k)
        if a is None: out.append(None)
        else:
            nc, mv = a
            out.append((nc, p + (0 if mv == 0 else (da if mv == 'A' else db))))
    return out

def crash_choices(alive_idx, budget):
    ch = [()]
    for m in range(1, budget + 1):
        for S in itertools.combinations(alive_idx, m):
            for ph in itertools.product('ab', repeat=m):
                ch.append(tuple(zip(S, ph)))
    return ch

def apply(pos, col, alive, acts, ch):
    dead = {i for i, ph in ch if ph == 'a'}; half = {i for i, ph in ch if ph == 'b'}
    npos = list(pos); ncol = list(col)
    for i in range(len(pos)):
        if not alive[i] or i in dead or acts[i] is None: continue
        ncol[i] = acts[i][0]
        if i not in half: npos[i] = acts[i][1]
    nal = tuple(alive[i] and i not in dead and i not in half for i in range(len(pos)))
    return tuple(npos), tuple(ncol), nal

# ---------- 1. start phase ----------
def start_phase():
    outs = set()
    def rec(t, pos, col, alive, used):
        if t == TS:
            outs.add((pos, col, alive, used)); return
        acts = step_views(pos, col)
        for ch in crash_choices([i for i in range(5) if alive[i]], F - used):
            npos, ncol, nal = apply(pos, col, alive, acts, ch)
            rec(t + 1, npos, ncol, nal, used + len(ch))
    rec(0, tuple(START[0]), tuple(START[1]), (True,) * 5, 0)
    return outs

class Abort(Exception): pass

# team state: (robots, bs) robots = sorted tuple of (rel, colour, alive); bs = backstop rel or None (far)
def normalise(pos, col, alive, E, back):
    rob = []
    for p, c, a in zip(pos, col, alive):
        r = p - E
        if r < -R:
            if a:
                # must be disabled with empty neighbourhood: checked by caller via assert_droppable
                pass
            continue
        rob.append((r, c, a))
    bs = back - E
    if bs < -R + 3: bs = None
    return tuple(sorted(rob)), bs

def team_step(state, budget):
    """all successors of a team state in isolation: list of (newstate, crashes_used, dE)."""
    rob, bs = state
    pos = [r for r, c, a in rob]; col = [c for r, c, a in rob]; alive = [a for r, c, a in rob]
    acts = step_views(pos, col)
    res = []
    for ch in crash_choices([i for i in range(len(rob)) if alive[i]], budget):
        npos, ncol, nal = apply(pos, col, alive, acts, ch)
        E2 = max(0, max(npos))
        for p, a in zip(npos, nal):
            if a and bs is not None and p < bs: raise Abort(('behind backstop', state, ch))
            if a and p - E2 < -R + 3: raise Abort(('live robot too far behind', state, ch))
        # dropped live robots must be disabled with empty neighbourhood
        for i, (p, a) in enumerate(zip(npos, nal)):
            if a and p - E2 < -R:
                raise Abort(('dropping live robot', state))
        st = normalise(npos, ncol, nal, E2, (bs if bs is not None else -10**6))
        res.append((st, len(ch), E2))
    return res

def explore_team(s0, budget):
    """reachable (state, used) pairs and the crash-free fate of each state."""
    seen = set([(s0, 0)]); todo = [(s0, 0)]; succ0 = {}
    while todo:
        s, u = todo.pop()
        for s2, k, dE in team_step(s, budget - u):
            if k == 0: succ0[s] = (s2, dE)
            key = (s2, u + k)
            if key not in seen:
                seen.add(key); todo.append(key)
    fate = {}
    def get_fate(s):
        path = []; idx = {}
        while s not in fate and s not in idx:
            idx[s] = len(path); path.append(s)
            s2, dE = succ0[s]
            if s2 == s and dE == 0:
                rob = s[0]
                pos = [r for r, c, a in rob]; col = [c for r, c, a in rob]
                acts = step_views(pos, col)
                if all(acts[i] is None for i, (r, c, a) in enumerate(rob) if a):
                    fate[s] = 'frozen'; break
            s = s2
        if s in idx and s not in fate:
            cyc = path[idx[s]:]
            drift = sum(succ0[x][1] for x in cyc)
            for x in cyc: fate[x] = 'moving' if drift > 0 else 'stuck'
        f = fate[s]
        for x in path: fate.setdefault(x, f)
        return f
    for (s, u) in seen: get_fate(s)
    return seen, fate

# ---------- 4. meeting ----------
def meeting(sB, sA, d, budget):
    robB, _ = sB; robA, _ = sA
    fB = max(r for r, c, a in robB); fA = max(r for r, c, a in robA)
    DE = d + fB + fA
    pos = [r for r, c, a in robB] + [DE - r for r, c, a in robA]
    col = [c for r, c, a in robB] + [c for r, c, a in robA]
    alive = [a for r, c, a in robB] + [a for r, c, a in robA]
    gap = set(range(1, DE))
    good = set()
    def rec(pos, col, alive, budget, vis, path):
        st = (pos, col, alive, budget, vis)
        if st in good: return True
        acts = step_views(pos, col)
        en = [i for i in range(len(pos)) if alive[i] and acts[i] is not None]
        if not en:
            if not gap <= vis: raise Abort(('unvisited', sB, sA, d, pos, col, alive))
            good.add(st); return True
        if st in path: raise Abort(('cycle', sB, sA, d, pos, col, alive))
        for p, a in zip(pos, alive):
            if a and (p < -R + 3 or p > DE + R - 3): raise Abort(('wander', sB, sA, d, pos, col, alive))
        path.add(st)
        for ch in crash_choices([i for i in range(len(pos)) if alive[i]], budget):
            npos, ncol, nal = apply(pos, col, alive, acts, ch)
            rec(npos, ncol, nal, budget - len(ch), vis | (frozenset(npos) & frozenset(gap)), path)
        path.discard(st); good.add(st); return True
    rec(tuple(pos), tuple(col), tuple(alive), budget, frozenset(p for p in pos if p in gap), set())

FAILS = []
def main():
    starts = start_phase()
    print('start-phase outcomes:', len(starts), flush=True)
    team_cache = {}
    nmeet = 0
    meet_done = set()
    for pos, col, alive, used in sorted(starts):
        A = [0, 1]; B = [2, 3, 4]
        # near separation: backstops (joint coordinates)
        posA = [pos[i] for i in A]; posB = [pos[i] for i in B]
        backB = max(min(posB), max(posA) + 2)
        backAj = min(max(posA), min(posB) - 2)
        for i in B:
            if alive[i] and pos[i] < backB: raise Abort(('near separation B', pos, col, alive))
        for i in A:
            if alive[i] and pos[i] > backAj: raise Abort(('near separation A', pos, col, alive))
        EB = max(max(posB), 2); EA = min(min(posA), -2)
        # B in its own frame
        sB = normalise([pos[i] for i in B], [col[i] for i in B], [alive[i] for i in B], EB, backB)
        sA = normalise([-pos[i] for i in A], [col[i] for i in A], [alive[i] for i in A], -EA, -backAj)
        budget = F - used
        for key in ((sB, budget), (sA, budget)):
            if key not in team_cache: team_cache[key] = explore_team(*key)
        RB, fateB = team_cache[(sB, budget)]; RA, fateA = team_cache[(sA, budget)]
        # 3. liveness
        nmB = [u for s, u in RB if fateB[s] != 'moving']
        nmA = [u for s, u in RA if fateA[s] != 'moving']
        if nmA and nmB and min(nmA) + min(nmB) <= budget:
            raise Abort(('both teams can stop', pos, col, alive, used, min(nmA), min(nmB)))
        # 4. meeting
        for (b, ub) in RB:
            for (a, ua) in RA:
                if ub + ua > budget: continue
                for d in (2, 3):
                    key = (b, a, d, budget - ub - ua)
                    if key in meet_done: continue
                    meet_done.add(key)
                    try:
                        meeting(b, a, d, budget - ub - ua)
                    except Abort as e:
                        FAILS.append(e.args[0])
                    nmeet += 1
    print('team explorations:', len(team_cache), ' meeting checks:', nmeet)
    if FAILS:
        print('meeting failures:', len(FAILS))
        seen = set()
        for f in FAILS:
            k = (f[0], f[1][0], f[2][0])
            if k in seen: continue
            seen.add(k)
            print(' ', f[0], 'B=', f[1][0], 'A=', f[2][0], 'd=', f[3], 'end', f[4], f[5], f[6])
    else:
        print('ALL CHECKS PASSED')

if __name__ == '__main__':
    try:
        main()
    except Abort as e:
        print('FAIL', e.args[0])
