"""NS-FCOM-6-color with every `Keep` replaced by an explicit colour (our FCOM programs write a
colour that is a function of the view; the view has no own light, so `Keep` is not expressible).
Variant (xM, x0): seeing M -> (xM, Stay); distance 0 -> (x0, Stay).  Same checker as
ns_fcom6_replay.py."""
import sys
from fractions import Fraction as Fr
import ns_fcom6_replay as N

COLS = ['I', ('C', 0), ('C', 1), ('C', 2), 'M', 'N']
orig = N.rule

def variant(xM, x0):
    def rule(own, oth, ocol, s):
        d = abs(oth - own)
        if d == 0: return x0, own
        if ocol == 'M': return xM, own
        return orig(own, oth, ocol, s)
    return rule

if __name__ == '__main__':
    N.PROG = 1; N.CAP = 20000
    ds = [Fr(1), Fr(3), Fr(5, 7), Fr(12), Fr(1, 3), Fr(2)]
    scs = [Fr(1), Fr(3, 2), Fr(2), Fr(5, 2), Fr(3), Fr(4), Fr(1, 3), Fr(5, 4)]
    for xM in COLS:
        for x0 in COLS:
            N.rule = variant(xM, x0)
            bad = None; n = 0
            for d in ds:
                for a in scs:
                    for b in scs:
                        r = N.check(d, (a, b)); n += 1
                        if 'OK' not in r: bad = (d, a, b, r[:140]); break
                    if bad: break
                if bad: break
            print('M->', xM, ' d0->', x0, ':', 'OK on %d instances' % n if not bad else 'FAILS %s' % (bad,))
