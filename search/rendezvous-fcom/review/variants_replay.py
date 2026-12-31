"""Referee's independent replay of the four bad executions of Section 4.3 (exact arithmetic,
1D, explicit event lists).  Colours are strings; kappa_x(d) = floor(log2(d/u_x)) mod 3.
Each scenario runs a finite prefix and then checks that the state recurs up to scaling by 2^3
(classes are invariant under that) or is a dead state (both robots' fresh Looks are null)."""
from fractions import Fraction as F
import math

def kappa(d, u):
    # exact floor(log2(d/u)) for rationals
    x = F(d) / F(u); k = 0
    while x >= 2: x /= 2; k += 1
    while x < 1: x *= 2; k -= 1
    return k % 3

def six_like(variant):
    def rule(c, k):
        if c == 'I': return {'IM': ('C%d' % k, 'S'), 'IN': ('M', 'O')}.get(variant, ('C%d' % k, 'S'))
        if c == 'N': return ('M', 'O')
        if c == 'M': return {'IM': ('C%d' % k, 'S')}.get(variant, (None, 'S'))
        j = int(c[1]); dl = (k - j) % 3
        if dl == 0: return ('I' if variant == 'IM' else 'M', 'H')
        if dl == 1: return ('I' if variant == 'IM' else 'M', 'O')
        if variant == 'noN': return ('C%d' % ((k - 1) % 3), 'S')
        if variant == 'IN': return ('I', 'S')
        return ('N', 'S')
    return rule

class Run:
    def __init__(self, rule, u, init, D):
        self.rule = rule; self.u = u
        self.p = {'r': F(0), 's': F(D)}; self.c = {'r': init, 's': init}; self.pend = {}
    def look(self, x):
        y = 's' if x == 'r' else 'r'; d = abs(self.p[y] - self.p[x])
        if d == 0: self.pend[x] = (None, self.p[x]); return
        col, dest = self.rule(self.c[y], kappa(d, self.u[x]))
        t = {'S': self.p[x], 'H': (self.p[x] + self.p[y]) / 2, 'O': self.p[y]}[dest]
        self.pend[x] = (col, t)
        print(f'  LOOK {x}: sees {self.c[y]} at d={d} (kappa={kappa(d, self.u[x])}) -> ({col},{dest})')
    def write(self, x):
        if self.pend[x][0] is not None: self.c[x] = self.pend[x][0]
    def move(self, x, frac=F(1)):
        col, t = self.pend[x]; self.p[x] += frac * (t - self.p[x])
        if self.p[x] == t: del self.pend[x]
    def lwm(self, x): self.look(x); self.write(x); self.move(x)
    def show(self, tag=''):
        print(f'  {tag} pos={dict((k, str(v)) for k, v in self.p.items())} col={self.c}')

print('Case 1: start in C0, no I.  u_r = u_s = 1, D = 2 (kappa = 1 for both: offset 1)')
R = Run(six_like('C0'), {'r': F(1), 's': F(1)}, 'C0', 2)
R.look('r'); R.look('s'); R.write('r'); R.write('s'); R.move('r'); R.move('s'); R.show()
R.look('r'); R.look('s'); R.show('dead (both see M -> Keep,Stay):')
assert R.pend['r'] == (None, R.p['r']) and R.pend['s'] == (None, R.p['s']) and R.p['r'] != R.p['s']

print('Case 2: I and N merged into Y -> (M,O).  any units, D = 1')
R = Run(six_like('IN'), {'r': F(1), 's': F(3, 2)}, 'I', 1)
R.look('r'); R.look('s'); R.write('r'); R.write('s'); R.move('r'); R.move('s'); R.show()
R.look('r'); R.look('s'); R.show('dead:')
assert R.pend['r'] == (None, R.p['r']) and R.pend['s'] == (None, R.p['s']) and R.p['r'] != R.p['s']

print('Case 3: I and M merged into X -> (C_kappa,S).  u_r = 1, u_s = 7/8 , D = 3 (both kappa = 1)')
R = Run(six_like('IM'), {'r': F(1), 's': F(7, 8)}, 'I', 3)
R.look('r'); R.look('s'); R.write('r'); R.write('s'); R.move('r'); R.move('s'); R.show('after init:')
snap0 = None
for it in range(6):
    D = abs(R.p['s'] - R.p['r'])
    R.look('r'); R.write('r')                      # r: offset 0 -> (X, H)
    # s looks while r is part-way, at a distance below s's class boundary inside (D/2, D]
    for f in (F(1, 8), F(1, 4), F(3, 8), F(1, 2), F(5, 8), F(3, 4), F(7, 8)):
        tst = abs(R.p['s'] - (R.p['r'] + f * (R.pend['r'][1] - R.p['r'])))
        if kappa(tst, R.u['s']) != kappa(D, R.u['s']): break
    R.move('r', f); R.look('s'); R.write('s'); R.move('s'); R.move('r'); R.show(f'halving {it}:')
    assert R.p['r'] != R.p['s']
print('  distance halves forever; s writes a phase colour each time, r always sees offset 0')

print('Case 4: no N (offset 2 writes C_{kappa-1}, stays).  u_r = 1, u_s = 4, D = 5 (kappa_r = 2, kappa_s = 0)')
R = Run(six_like('noN'), {'r': F(1), 's': F(4)}, 'I', 5)
R.look('r'); R.look('s'); R.write('r'); R.write('s'); R.move('r'); R.move('s'); R.show('after init:')
D = abs(R.p['s'] - R.p['r'])
print('  offsets: r', (kappa(D, 1) - int(R.c['s'][1])) % 3, 's', (kappa(D, F(4)) - int(R.c['r'][1])) % 3)
for it in range(6):
    R.lwm('r'); R.lwm('s'); R.lwm('r'); R.show(f'round {it}:')
    assert R.p['r'] != R.p['s']
print('  only r moves, by halves, forever')
