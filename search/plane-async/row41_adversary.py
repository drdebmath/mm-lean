"""Row 41 (proof/gathering-fcom-row41.md): the round adversary with LOOKAHEAD on commit chains,
against two-colour FCOM programs that may terminate.  1-D programs (target own + lam*(other-own))
reading the distance in bands; exact Fractions; mirror frames (only the distance matters);
full moves.  The adversary:
  * certificate distance d (every colour at d: stay, go-to-other or terminate): FSYNC from (c0,c0);
  * otherwise, from d = 1, per round with both robots alive:
      - both views terminate  -> both (both stop apart);
      - one view terminates (commit) -> look ahead along the chain of solo moves of the other
        robot: if the chain of commits is infinite (here: >= LOOK steps) activate both, else
        the mover alone;
      - no view terminates -> both unless they would meet, else the robot `turn` (flip turn);
    one robot alive -> it.
Checks: never at distance 0 at a round boundary; every live robot active in the last
quarter of the run (fairness proxy); the commit states have a genuine move for the mover.
"""
import random, sys
from fractions import Fraction as Fr
from itertools import product

BANDS = [Fr(1, 2), Fr(1), Fr(2)]
LAMS = [Fr(x) for x in ('-1', '-1/2', '0', '1/4', '1/2', '3/4', '1', '3/2', '2')]
LOOK = 60
ROUNDS = 400

def band(r):
    for k, b in enumerate(BANDS):
        if r <= b: return k
    return len(BANDS)

def act(prog, r, seen):
    return prog[band(r)][seen]          # (new colour, lam, halt)

def typ(prog, r, c):
    nc, lam, h = act(prog, r, c)
    if h: return 'H'
    if lam == 1: return 'G'
    if lam == 0: return 'S'
    return 'M'

def cert(prog, r): return all(typ(prog, r, c) in 'SGH' for c in (0, 1))

def views(prog, r, col):
    return [typ(prog, r, col[1 - i]) for i in (0, 1)]

def solo(prog, r, col, i):
    nc, lam, h = act(prog, r, col[1 - i])
    col = list(col); col[i] = nc
    return abs(1 - lam) * r, tuple(col)

def commit_u(prog, r, col):
    v = views(prog, r, col)
    if v[0] == 'H' and v[1] != 'H': return 0
    if v[1] == 'H' and v[0] != 'H': return 1
    return None

def chain_inf(prog, r, col, u):
    for _ in range(LOOK):
        if commit_u(prog, r, col) != u: return False
        r, col = solo(prog, r, col, 1 - u)
    return True

def run(prog, c0=0):
    # certificate start
    for d in (Fr(1, 3), Fr(3, 4), Fr(3, 2), Fr(3)):
        if cert(prog, d):
            return 'cert', True
    r, col, alive, turn = Fr(1), (c0, c0), [True, True], 0
    act_at = {0: [], 1: []}
    for t in range(ROUNDS):
        if r == 0: return 'GATHERED', False
        live = [i for i in (0, 1) if alive[i]]
        if not live: return 'both stopped apart', True
        if len(live) == 1:
            A = live
        else:
            v = views(prog, r, col)
            u = commit_u(prog, r, col)
            if v[0] == 'H' and v[1] == 'H': A = [0, 1]
            elif u is not None:
                if typ(prog, r, col[u]) != 'M':          # the mover sees u's colour
                    return 'LEMMA FAILS: mover not genuine', False
                A = [0, 1] if chain_inf(prog, r, col, u) else [1 - u]
            else:
                lam = [act(prog, r, col[1 - i])[1] for i in (0, 1)]
                if 1 - lam[0] - lam[1] != 0: A = [0, 1]
                else: A = [turn]; turn = 1 - turn
        # the round
        outs = {i: act(prog, r, col[1 - i]) for i in A}
        ncol = list(col); move = {0: Fr(0), 1: Fr(0)}
        for i in A:
            nc, lam, h = outs[i]
            ncol[i] = nc
            if h: alive[i] = False
            else: move[i] = lam
            act_at[i].append(t)
        r = abs(1 - move[0] - move[1]) * r
        col = tuple(ncol)
    if r == 0: return 'GATHERED', False
    fair = all(any(x > ROUNDS * 3 // 4 for x in act_at[i]) for i in (0, 1) if alive[i])
    return ('running, fair' if fair else 'UNFAIR'), fair

def colour_only():
    rules = list(product((0, 1), LAMS, (False, True)))
    for a in rules:
        for b in rules:
            rule = (a, b)
            yield [rule] * (len(BANDS) + 1)

def random_progs(n, seed):
    rnd = random.Random(seed)
    rules = list(product((0, 1), LAMS, (False, True)))
    for _ in range(n):
        yield [tuple(rnd.choice(rules) for _ in (0, 1)) for _ in range(len(BANDS) + 1)]

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    bad = 0; tot = 0; kinds = {}
    for prog in list(colour_only()) + list(random_progs(n, 7)):
        for c0 in (0, 1):
            k, ok = run(prog, c0)
            tot += 1; kinds[k] = kinds.get(k, 0) + 1
            if not ok:
                bad += 1
                if bad <= 5: print('FAIL', k, c0, prog)
    print('runs', tot, 'failures', bad, kinds)
