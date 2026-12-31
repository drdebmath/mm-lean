"""Rule sets for the grids V^one_33 does not cover (min(a, b) <= 2), checked exactly with the
engine of vone33.py (same model: FSYNC, phi = 1, 8 frames per robot per round, towers allowed,
strong multiplicity, light = only memory).  The program knows (a, b) and dispatches:

  min(a, b) >= 3 : V^one_33 (vone33.RULES_RAW), start vone33.designated_start
  min(a, b) == 2 : TRAIN  -- three robots X, F, L in a row along the boundary cycle of the
                   2 x n grid (every node of a 2 x n grid is on its boundary cycle); L leads
                   (straight on if it can, else round the corner), F follows L, X follows F.
  min(a, b) == 1 : PATH   -- a landmark X parked on the end node 0 for ever; a pair L (ahead),
                   F (behind) bounces between node 1 and node n-1; the turn uses a tower:
                   L facing a wall or the landmark turns X and stays, F steps onto it, then
                   the X of the tower {F, X} steps to the free side and turns L.
                   On 1 x 1 and 1 x 2 the start is a static cover and no rule ever applies.

Views are (centre, up, left, down, right); a neighbour spec with several codes is a wildcard;
centre 'X|FX' = own colour X inside a tower {F, X}.

Usage: python thin.py N1 N2      (checks a x b and b x a for a in {1, 2}, b in N1..N2)
       python thin.py --mutate    (mutation tests)
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vone33 as V

TRAIN = [
    ('TL1', 'train: L straight on', ('L', 'W', 'F', '.', '.'), [4], 'L'),
    ('TL2', 'train: L round a corner', ('L', 'W', 'F', '.', 'W'), [3], 'L'),
    ('TF1', 'train: F follows L (mid-side)', ('F', 'W', 'X', '.', 'L'), [4], 'F'),
    ('TF2', 'train: F follows L (corner)', ('F', 'W', 'X', 'L', 'W'), [3], 'F'),
    ('TX1', 'train: X follows F (mid-side)', ('X', 'W', '.', '.', 'F'), [4], 'X'),
    ('TX2', 'train: X follows F (corner)', ('X', 'W', 'W', '.', 'F'), [4], 'X'),
]

PATH = [
    ('B1', 'path: L moves away from F', ('L', 'W', 'F', 'W', '.'), [4], 'L'),
    ('B2', 'path: L facing wall/landmark stops, turns X', ('L', 'W', 'F', 'W', 'WX'), [0], 'X'),
    ('B3', 'path: F follows L', ('F', 'W', '.WX', 'W', 'L'), [4], 'F'),
    ('B4', 'path: X of tower {F,X} leaves to the free side, turns L', ('X|FX', 'W', 'WX', 'W', '.'), [4], 'L'),
]


def transpose(s):
    return tuple(sorted((y, x, c) for (x, y, c) in s))


def start_train(a, b):
    """2 x n (a = 2) or n x 2 (b = 2), n >= 2: X(1,0), F(0,0), L(0,1) in the 2-row orientation"""
    s = tuple(sorted([(1, 0, 'X'), (0, 0, 'F'), (0, 1, 'L')]))
    return s if a == 2 else transpose(s)


def start_path(a, b):
    n = max(a, b)
    if n == 1:
        s = [(0, 0, 'X'), (0, 0, 'F'), (0, 0, 'L')]
    elif n == 2:
        s = [(0, 0, 'X'), (0, 1, 'F'), (0, 1, 'L')]
    else:
        s = [(0, 0, 'X'), (0, 1, 'F'), (0, 2, 'L')]
    s = tuple(sorted(s))
    return s if a == 1 else transpose(s)


def program(a, b):
    """(rule list, start) the program uses on the a x b grid"""
    if min(a, b) >= 3:
        return V.RULES_RAW, V.designated_start(a, b)
    if min(a, b) == 2:
        return TRAIN, start_train(a, b)
    return PATH, start_path(a, b)


def check(a, b, raw, start):
    table, conflicts = V.build_table(V.rules_from_raw(raw))
    assert not conflicts, conflicts
    g, st = V.explore(a, b, [start], table)
    fails, rec = V.perpetual_check(a, b, g)
    ok = not fails and not st['wallMoves']
    return ok, g, st, fails, rec


def main():
    if '--mutate' in sys.argv:
        tests = [('TRAIN', 'TL2', [1]), ('TRAIN', 'TX1', [0]), ('TRAIN', 'TF1', [0]),
                 ('PATH', 'B2', [2]), ('PATH', 'B4', [0]), ('PATH', 'B3', [0])]
        for setname, rname, newcodes in tests:
            base = TRAIN if setname == 'TRAIN' else PATH
            raw = [(n, f, v, newcodes if n == rname else d, c) for (n, f, v, d, c) in base]
            nok = ntot = 0
            for n in range(2, 9):
                for (a, b) in ([(2, n), (n, 2)] if setname == 'TRAIN' else [(1, n), (n, 1)]):
                    st = start_train(a, b) if setname == 'TRAIN' else start_path(a, b)
                    ok, *_ = check(a, b, raw, st)
                    ntot += 1; nok += ok
            print('mutation %s.%s -> dirs %s : OK on %d / %d grids' % (setname, rname, newcodes, nok, ntot))
        return
    N1, N2 = map(int, sys.argv[1:3])
    bad = 0
    seen = set()
    for small in (1, 2):
        for n in range(N1, N2 + 1):
            for (a, b) in ((small, n), (n, small)):
                if (a, b) in seen:
                    continue
                seen.add((a, b))
                raw, start = program(a, b)
                ok, g, st, fails, rec = check(a, b, raw, start)
                bad += not ok
                print('%2dx%-2d set=%s states=%d recurrent=%d towers=%d swaps=%d wallMoves=%d '
                      'noRuleViews=%s %s' % (a, b, 'TRAIN' if raw is TRAIN else 'PATH' if raw is PATH else 'VONE33',
                                             len(g), len(rec), st['towers'], st['swaps'],
                                             len(st['wallMoves']), sorted(st['noRuleViews']),
                                             'OK' if ok else 'FAIL %s' % [f[0] for f in fails][:5]))
    print('grids failing:', bad)


if __name__ == '__main__':
    main()
