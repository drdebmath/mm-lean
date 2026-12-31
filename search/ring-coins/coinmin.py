"""Coin-Min: the Min-Algorithm of Blin et al. (DISC 2010) with rule RC5 corrected by
Berard et al. (Distrib. Comput. 2016, Table 7 and Sect. 7.3), plus ONE probabilistic
rule for the periodic configuration (x,x,x) that exists when 3 | n:

  RP :: all three gaps equal  ->  move with probability 1/2 (the scheduler picks the edge).

Patterns are read from the robot itself: delta(r, dir) = run-length encoding of the
occupancy of r, r+dir, r+2dir, ..., as blocks ('R', a) / ('F', b).
Front = dir, Back = -dir.
"""
import sys, time
from mdp import check, readings

def rle(seq):
    out = []
    for x in seq:
        t = 'R' if x else 'F'
        if out and out[-1][0] == t: out[-1][1] += 1
        else: out.append([t, 1])
    return tuple((t, c) for t, c in out)

def match(d, n):
    """d: RLE read from r (starting with r itself). Returns 'Front'/'Back'/'Doubt'/'Coin'/None."""
    pat = [t for t, _ in d]; c = [x for _, x in d]
    # Legitimate phase
    if d == (('R', 2), ('F', 2), ('R', 1), ('F', n - 5)): return 'Back'      # RL1
    if d == (('R', 1), ('F', 1), ('R', 1), ('F', n - 6), ('R', 1), ('F', 2)): return 'Front'  # RL2
    if d == (('R', 1), ('F', 3), ('R', 2), ('F', n - 6)): return 'Front'     # RL3
    # Convergence phase
    if pat == ['R', 'F', 'R', 'F'] and c[0] == 1 and c[2] == 2:
        x, z = c[1], c[3]
        if 4 <= x < z: return 'Front'                                          # RC1
        if x == z and x > 0: return 'Doubt'      # RC2 for B_n(x,0,x): Berard et al.'s B_n includes y = 0 (Def. 9, Lemma 3);
                                                 # the run-length encoding drops F0, so (R1,Fx,R1,F0,R1,Fx) reads as (R1,Fx,R2,Fx)
    if pat == ['R', 'F', 'R', 'F', 'R', 'F'] and c[0] == c[2] == c[4] == 1:
        x, y, z = c[1], c[3], c[5]
        if x == z and x != y and x > 0: return 'Doubt'                         # RC2
        if 0 < x < z < y and (x, z) != (1, 2): return 'Front'                  # RC3
        if x == y == z: return 'Coin'                                          # RP (new)
    if d == (('R', 3), ('F', n - 3)): return 'Back'                            # RC4
    if d == (('R', 2), ('F', 1), ('R', 1), ('F', n - 4)): return 'Back'        # RC5 (corrected)
    return None

def make_rule(n, coin=True):
    cache = {}
    def rule(key, sym):
        # key = canonical reading (the smaller one); '+' = toward key's first node
        if (key, sym) in cache: return cache[(key, sym)]
        other = tuple(reversed(key))   # reading in the opposite direction
        res = set()
        for reading, plus in ((key, '+'), (other, '-')):
            d = rle((1,) + reading)
            m = match(d, n)
            if m is None: continue
            minus = '-' if plus == '+' else '+'
            if m == 'Front': res.add(plus)
            elif m == 'Back': res.add(minus)
            elif m == 'Doubt': res.add('M')
            elif m == 'Coin': res.add('COIN')
        if sym:
            if res & {'+', '-'}: res = {'M'}        # symmetric view: any move is a move with scheduler-chosen edge
        if 'COIN' in res:
            out = ('S', 'M') if coin else ('S',)
        elif 'M' in res: out = ('M',)
        elif len(res) == 2: raise ValueError('two directions in asymmetric view %r' % (key,))
        elif len(res) == 1: out = (res.pop(),)
        else: out = ('S',)
        cache[(key, sym)] = out
        return out
    return rule

if __name__ == '__main__':
    sched = sys.argv[1]
    for n in map(int, sys.argv[2:]):
        t = time.time()
        st, ec = check(n, 3, make_rule(n), sched)
        print('n=%d %s Coin-Min: %s  (%.1fs)' % (n, sched, st, time.time() - t), (ec[:5] if ec else ''), flush=True)
