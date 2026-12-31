"""Keep-free variants of NS-FCOM-6-color where seeing M writes a colour that depends on the
robot's distance class: C_{kappa+k} (k = 0, 1, 2); distance 0 writes a constant x0."""
from fractions import Fraction as Fr
import ns_fcom6_replay as N
orig = N.rule
COLS = ['I', ('C', 0), 'M', 'N']
def variant(k, x0):
    def rule(own, oth, ocol, s):
        d = abs(oth - own)
        if d == 0: return x0, own
        if ocol == 'M': return ('C', (N.kappa(s * d) + k) % 3), own
        return orig(own, oth, ocol, s)
    return rule
N.PROG = 1; N.CAP = 20000
ds = [Fr(1), Fr(3), Fr(5, 7), Fr(12), Fr(1, 3), Fr(2)]
scs = [Fr(1), Fr(3, 2), Fr(2), Fr(5, 2), Fr(3), Fr(4), Fr(1, 3), Fr(5, 4)]
for k in range(3):
    for x0 in COLS:
        N.rule = variant(k, x0); bad = None; n = 0
        for d in ds:
            for a in scs:
                for b in scs:
                    r = N.check(d, (a, b)); n += 1
                    if 'OK' not in r: bad = (d, a, b, r[:150]); break
                if bad: break
            if bad: break
        print('M-> C_{kappa+%d}' % k, ' d0->', x0, ':', 'OK on %d' % n if not bad else 'FAILS %s' % (bad,))
