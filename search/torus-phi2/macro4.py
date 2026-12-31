"""Compose meeting phases in absolute coordinates (travel compressed: after an
exit the triple keeps its perpendicular coordinates and re-approaches the
landmark from the other side).  Prints the macro transitions: for an approach
(L position, travel direction d, landmark row offset dy) the possible next
approaches and the landmark displacement."""
import sys
from macro3 import run
from common import D4, DIRS
import itertools

TAB = {}
for dy in [0, 2, -2, 4]:
    TAB[dy] = []
    for cl, c, vis, t in run(dy):
        assert cl[0] == 'EXIT'
        TAB[dy].append((cl[1], cl[2], cl[3], tuple(sorted(p for p in c if p != cl[3])), vis))

def uniq(xs):
    out = []
    for x in xs:
        if x[:4] not in [y[:4] for y in out]: out.append(x)
    return out
for dy in TAB:
    TAB[dy] = uniq(TAB[dy])
    for nd, d, L, tri, vis in TAB[dy]:
        print('canonical approach dy=%d (L at (6,%d)) -> exit dir %s, L at %s (moved by %s), next dy %d' % (dy, dy, d, L, (L[0]-6, L[1]-dy), nd))
