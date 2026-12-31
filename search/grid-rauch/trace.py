"""Print one run of V^one_33 (the adversary's choice at an ambiguous rule: always the first
option in a fixed order, or random with --random=SEED) as a compressed list of events:
the rules applied in each round, straight-line rounds (only M1/M2 and the idle landmark)
run-length compressed.  Also prints the configuration at each event.

Usage: python trace.py A B ROUNDS [--random=SEED] [--grid]
"""
import sys, os, random, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vone33 as V


def step_with_rules(a, b, state, table, rng):
    occ = collections.defaultdict(list)
    for (x, y, c) in state:
        occ[(x, y)].append(c)
    new, names = [], []
    for (x, y, c) in state:
        key = tuple(V.cell_code(a, b, occ, (x + d[0], y + d[1])) for d in V.DIRS)
        centre = c if len(occ[(x, y)]) == 1 else c + '|' + ''.join(sorted(occ[(x, y)]))
        ent = table.get((centre, key))
        if ent is None:
            new.append((x, y, c)); names.append('-')
            continue
        moves, nc, name = ent
        ms = sorted(moves)
        m = rng.choice(ms) if rng else ms[0]
        new.append((x + m[0], y + m[1], nc)); names.append(name)
    return tuple(sorted(new)), names


def show(a, b, s):
    g = [['.'] * b for _ in range(a)]
    for (x, y, c) in s:
        g[x][y] = c
    return '\n'.join('      ' + ''.join(r) for r in g)


def main():
    a, b, T = map(int, sys.argv[1:4])
    rng = None
    for o in sys.argv[4:]:
        if o.startswith('--random='):
            rng = random.Random(int(o.split('=')[1]))
    table, _ = V.build_table(V.rules_from_raw(V.RULES_RAW))
    s = V.corner_start(a, b) if '--start=corner' in sys.argv else V.designated_start(a, b)
    straight = 0
    for t in range(T):
        ns, names = step_with_rules(a, b, s, table, rng)
        ev = sorted(n for n in names if n not in ('-', 'M1', 'M1w', 'M2', 'M2w'))
        if not ev:
            straight += 1
        else:
            if straight:
                print('   ... %d straight rounds' % straight); straight = 0
            print('t=%4d %-40s %s' % (t, ','.join(ev), V.fmt_state(s)))
            if '--grid' in sys.argv:
                print(show(a, b, s))
        s = ns
    if straight:
        print('   ... %d straight rounds' % straight)


if __name__ == '__main__':
    main()
