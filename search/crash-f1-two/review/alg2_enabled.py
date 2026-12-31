"""Are rules 0WW / GWG ever enabled for ANY robot (crashed or not) in any reachable state of
Algorithm 2 from GWWG with <= 1 crash (all phases), n = 4..60?"""
import refsim
from refsim import make_rules, explore
seen = set()
_opt = refsim.options
def spy(rules, n, pos, col, j, occ):
    o = _opt(rules, n, pos, col, j, occ)
    for x in o:
        if x[0] in ('0WW', 'GWG'): seen.add((n, x[0]))
    return o
refsim.options = spy
A2 = make_rules(['0GW', '0WG', '0WW', 'GWW', 'GWG'])
for n in range(4, 61):
    explore(n, A2, ((0, 1, 2, 3), ('G', 'W', 'W', 'G')))
print('0WW/GWG enabled anywhere:', sorted(seen) or 'never')
