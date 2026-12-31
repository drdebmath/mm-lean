"""Mutation tests: does the referee's ASYNC checker (indep4.async_check) catch faults?  Also the alternative
colour-visibility reading.  usage: python mutate.py"""
import indep4 as I
from indep4 import ms, G, GM, one, EMP, WALL
def mut(name, newguard):
    R = dict(I.R); R[name] = newguard; return R
tests = {
 # C1 accepts the marker beside the head: two robots can become enabled near the marker
 'C1 sides GM': mut('C1', ('c', ms('b','c'), one(EMP), GM, one(ms('a')), GM, ('c', 'N'))),
 # G1 merged with G2: recolour and move at once (c->e is skipped; b moves away with colour change)
 'G6 widened': mut('G6', ('a', ms('a'), one(ms('e')), {ms('b'), EMP}, G, G, ('a', 'E'))),
 # R2 made a combined recolour+move
 'R2 recolour+move': mut('R2', ('a', ms('a'), one(ms('a','b')), G, GM, G, ('c', 'N'))),
}
for nm, R in tests.items():
    for m, n in [(4, 4), (5, 6)]:
        s = I.seq(m, n, rules=R)[0]
        a = I.async_check(m, n, rules=R)
        print(nm, m, n, 'seq:', s, 'async:', a)
print('alternative reading (colour visible only with the move):')
for m in range(3, 9):
    for n in range(3, 9):
        a = I.async_check(m, n, colour_at_move=True)
        assert a['terminal'] == 1 and a['bad_terminal'] == 0 and not a['cycle'] and a['maxenabled'] == 1, (m, n, a)
print('3..8 x 3..8 OK under the alternative reading')
