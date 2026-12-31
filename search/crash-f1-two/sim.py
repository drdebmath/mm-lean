"""Exhaustive check of the 4-robot, 2-colour algorithm PAIRS for terminating ring
exploration with at most one crash (FSYNC, phi = 1, unoriented ring, towers allowed).

Algorithm PAIRS (no robot ever changes colour):
  R1: (empty, (G), {W})  -> stay G, move towards the empty side   (G moves away from W)
  R2: (empty, (W), {G})  -> stay W, move towards the G             (W follows the G)
  R3: ({G},   (W), {W})  -> stay W, move towards the G
Guards are exact: the middle column is the whole multiset of the robot's node and each side
column is the exact multiset of the neighbouring node (strong multiplicity detection).
A guard also matches the mirrored view, with the mirrored movement.
Initial pattern: G W W G on four consecutive nodes 0,1,2,3.

Crash scenarios: no crash, or robot r crashes at time t (it executes no cycle at rounds >= t),
for every r and every t up to the fault-free termination time + 2.  A crash "between phases"
is the same thing here, since no rule changes a colour.

Checked: (a) the execution reaches a configuration in which NO robot (crashed or not) is
enabled -- the strict definition of [Ooshita2022Ring], Def. 2; (b) every node was visited.
Option --weak: weak multiplicity (a node's content is seen as a set, not a multiset).
"""
import sys

E = ()
RULES = {
    (E, 'G', ('G',), ('W',)): ('G', -1),   # -1 = towards the left column of the guard
    (E, 'W', ('W',), ('G',)): ('W', +1),   # +1 = towards the right column
    (('G',), 'W', ('W',), ('W',)): ('W', -1),
}
WEAK = '--weak' in sys.argv


def content(occ, i):
    c = tuple(sorted(occ.get(i, [])))
    if WEAK:
        c = tuple(sorted(set(c)))
    return c


def decide(n, pos, col, occ, j):
    """Return (enabled, newcolour, step in {-1,0,+1} in ring coordinates)."""
    p = pos[j]
    L, M, R = content(occ, (p - 1) % n), content(occ, p), content(occ, (p + 1) % n)
    v = (L, col[j], M, R)
    vm = (R, col[j], M, L)
    if v in RULES:
        c, d = RULES[v]
        if vm in RULES and L != R:
            raise RuntimeError('ambiguous view %r' % (v,))
        if L == R and d != 0:
            raise RuntimeError('symmetric moving view %r' % (v,))
        return True, c, d
    if vm in RULES:
        c, d = RULES[vm]
        return True, c, -d
    return False, col[j], 0


def run(n, crash=None, tmax=None):
    pos = [0, 1, 2, 3]
    col = ['G', 'W', 'W', 'G']
    visited = set(pos)
    crashed = [False] * 4
    t = 0
    seen = set()
    if tmax is None:
        tmax = 4 * n + 20
    while True:
        if crash is not None and crash[1] == t:
            crashed[crash[0]] = True
        occ = {}
        for j in range(4):
            occ.setdefault(pos[j], []).append(col[j])
        dec = [decide(n, pos, col, occ, j) for j in range(4)]
        any_enabled = any(d[0] for d in dec)
        correct_enabled = any(d[0] and not crashed[j] for j, d in enumerate(dec))
        if not any_enabled:
            return dict(ok=len(visited) == n, term=True, time=t,
                        unvisited=n - len(visited), strict=True)
        if not correct_enabled and (crash is None or t >= crash[1]):
            # frozen, but some crashed robot is enabled (weak termination only)
            return dict(ok=len(visited) == n, term=True, time=t,
                        unvisited=n - len(visited), strict=False)
        key = (tuple(pos), tuple(col), tuple(crashed), t >= (crash[1] if crash else 0))
        if crash is None or t > crash[1]:
            if key in seen:
                return dict(ok=False, term=False, time=t, unvisited=n - len(visited), strict=False)
            seen.add(key)
        if t > tmax:
            return dict(ok=False, term=False, time=t, unvisited=n - len(visited), strict=False)
        for j in range(4):
            if crashed[j]:
                continue
            en, c, d = dec[j]
            col[j] = c
            pos[j] = (pos[j] + d) % n
            visited.add(pos[j])
        t += 1


def main():
    lo, hi = 4, 200
    bad = []
    worst = 0
    for n in range(lo, hi + 1):
        r0 = run(n)
        cases = [(None, r0)]
        for r in range(4):
            for tc in range(0, r0['time'] + 3):
                cases.append(((r, tc), run(n, (r, tc))))
        for cr, res in cases:
            worst = max(worst, res['time'] - (0 if cr is None else 0))
            if not (res['ok'] and res['term']):
                bad.append((n, cr, res))
            elif not res['strict']:
                bad.append((n, cr, 'weak-only', res))
        if n <= 12 or n % 50 == 0:
            print(n, 'fault-free:', r0, 'cases:', len(cases))
    print('failures:', len(bad))
    for b in bad[:40]:
        print(b)
    print('max termination time observed:', worst)


if __name__ == '__main__':
    main()
