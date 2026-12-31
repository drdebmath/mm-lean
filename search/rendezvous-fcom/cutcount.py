"""Count the transitions that sim.py drops silently because a normalised coordinate has a
denominator above 2^K (added after the referee report). Runs the two validation settings of the
report: known.py (fractions {1/2,1}, K = 6) and the first line of variants.py
(fractions {1/4,1/2,1}, K = 6), on NS-FCOM-6-color and NS-FCOM-4-color."""
from fractions import Fraction as Fr
from sim import Model, explore
from known import six, four


class CountingModel(Model):
    def __init__(self, *a, **kw):
        super().__init__(*a, **kw)
        self.cut = 0

    def _mk(self, P, R, C):
        v = super()._mk(P, R, C)
        if v is None:
            self.cut += 1
        return v


if __name__ == '__main__':
    for label, fr, lim in (('known.py {1/2,1}', (Fr(1, 2), Fr(1)), 50000),
                           ('variants.py {1/4,1/2,1}', (Fr(1, 4), Fr(1, 2), Fr(1)), 20000)):
        for name, alg in (('six', six()), ('four', four())):
            md = CountingModel(3, K=6, fracs=fr)
            for u in md.unit_pairs:
                md.cut = 0
                r = explore(md, alg, u, limit=lim)
                print(label, name, u, r[0], 'states' if r[0] != 'bad' else '',
                      r[1] if r[0] != 'bad' else '', 'cut', md.cut)
