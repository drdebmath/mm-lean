"""Weak multiplicity variant: a node's content is seen as a SET of colours (a tower {G,G} looks
like a lone G on a neighbouring node; on the robot's own node, guard (X) with no others then
also matches a robot sharing its node with robots of its own colour only)."""
import refsim
_occ = refsim.occupancy
refsim.occupancy = lambda n, pos, col: {k: tuple(sorted(set(v))) for k, v in _occ(n, pos, col).items()}
from refsim import make_rules, explore
P = ((0, 1, 2, 3), ('G', 'W', 'W', 'G'))
for nm, rs in [('PAIRS', ['0GW', '0WG', 'GWW']), ('PAIRS+R4', ['0GW', '0WG', 'GWW', 'R4'])]:
    bad = []; weak = 0
    for n in range(4, 61):
        r = explore(n, make_rules(rs), P)
        if r['fails']: bad.append((n, r['fails'][0]))
        weak += len(r['weak_only'])
    print(nm, 'weak multiplicity n=4..60: failing n', [b[0] for b in bad][:10], 'weak-only terminal states', weak)
    if bad: print('  e.g.', bad[0])
