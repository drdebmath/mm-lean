"""Exact (rational) verification of a collision of Algorithm 1 (Shrink, Di Luna et al. 2017)
under a non-rigid SSYNC scheduler.

Robots: vertices C, A, B of a triangle and one internal robot Q (all lights Off).
Round 0: the scheduler activates C, A, B.  Q has level > 1/2 for each of them, so all three make
         the default move (rigid, not interrupted); all set their light to Vertex.
Round 1: the scheduler activates C and Q.
   Q (line 22): the only non-Vertex robot, internal, moves toward the midpoint M of edge C'B'.
   C (lines 10-21): Q has alpha+beta = 1/2 = gamma exactly, so line 19 sets u = Q, and C moves
         to (Q + M)/2.
   The scheduler interrupts Q exactly halfway, at (Q + M)/2 (legal if delta <= |QM|/2).
   => C and Q occupy the same point: a collision.
All arithmetic is exact (fractions); distances are compared through their squares.
"""
from fractions import Fraction as F
import types
import shrink_sim as s

s.EPS = F(0); s.HALF = F(1, 2)
s.math = types.SimpleNamespace(dist=lambda p, q: (p[0]-q[0])**2 + (p[1]-q[1])**2)  # squared: used only in comparisons

def bary(wc, wa, wb, C, A, B):
    return (wc*C[0] + wa*A[0] + wb*B[0], wc*C[1] + wa*A[1] + wb*B[1])

C, A, B = (F(0), F(0)), (F(10), F(0)), (F(3), F(9))
eps = F(1, 10)
Q = bary(F(3, 8), F(1, 4) + eps/4, F(3, 8) - eps/4, C, A, B)
pos = [C, A, B, Q]; light = ['O']*4
names = ['C', 'A', 'B', 'Q']

class FixedRng:
    def __init__(self, k): self.k = k
    def randrange(self, m): return self.k % m
    def choice(self, xs): return xs[0]
    def uniform(self, a, b): return a

# Round 0: activate C, A, B; rigid moves.
plans = {i: s.compute(pos, light, i, FixedRng(0), False) for i in (0, 1, 2)}
for i, (act, d, lt) in plans.items():
    print('round 0', names[i], act, d, lt)
new = list(pos)
for i, (act, d, lt) in plans.items():
    light[i] = lt
    if act == 'move': new[i] = d
pos = new
C1, A1, B1, Q1 = pos
M = ((C1[0]+B1[0])/2, (C1[1]+B1[1])/2)
print('after round 0:', pos, light)
print('Q internal:', s.in_interior(pos, 3), ' strict hull:', s.hull_strict(pos))

# Round 1: Q's move. Its rule 'midpoint of any edge': find the k for which the chosen edge is C'B'.
q_choice = None
for k in range(3):
    act, d, lt = s.compute(pos, light, 3, FixedRng(k), False)
    if act == 'move' and d == M: q_choice = (k, d)
assert q_choice, 'edge C1B1 not selectable'
# C's move, for both handedness choices.
for mirror in (False, True):
    act, dC, lt = s.compute(pos, light, 0, FixedRng(0), mirror)
    print('round 1 C (mirror=%s):' % mirror, act, dC)
    if dC == ((Q1[0]+M[0])/2, (Q1[1]+M[1])/2):
        stopQ = ((Q1[0]+M[0])/2, (Q1[1]+M[1])/2)
        dist2 = (M[0]-Q1[0])**2 + (M[1]-Q1[1])**2
        print('Q heads to M =', M, '; interrupted halfway at', stopQ,
              '; legal for every delta with delta^2 <= |QM|^2/4 =', dist2/4, '~', float(dist2/4)**0.5)
        print('C destination  =', dC)
        print('COLLISION:', stopQ == dC)
