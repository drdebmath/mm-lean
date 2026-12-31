"""Counterexample-guided search for class-rule algorithms (see sim.py).

usage: cegis.py k m [K] [limit] [maxiter] [dests]
k colours (colour 0 is the designated initial colour), m distance classes.
A SAT solver proposes a rule table; sim.explore looks for a fair
non-rendezvous cycle; the rules used by the counterexample are forbidden.
Ends with UNSAT (no algorithm of the class survives this adversary) or with
a survivor (printed), which must then be checked by hand.
"""
import sys, time, itertools
from pysat.solvers import Cadical153
from sim import Model, explore, KEEP


def main():
    k = int(sys.argv[1]); m = int(sys.argv[2])
    K = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    limit = int(sys.argv[4]) if len(sys.argv) > 4 else 20000
    maxiter = int(sys.argv[5]) if len(sys.argv) > 5 else 100000
    dests = tuple(sys.argv[6]) if len(sys.argv) > 6 else ('S', 'H', 'O')
    vals = [(u, d) for u in [KEEP] + list(range(k)) for d in dests]
    keys = [(c, j) for c in range(k) for j in range(m)]
    var = {}
    n = 0
    for key in keys:
        for v in vals:
            n += 1; var[(key, v)] = n
    S = Cadical153()
    for key in keys:
        lits = [var[(key, v)] for v in vals]
        S.add_clause(lits)
        for a, b in itertools.combinations(lits, 2):
            S.add_clause([-a, -b])
    # symmetry: classes can be rotated (units are arbitrary): no cheap breaking here.
    # colour symmetry: non-initial colours 1..k-1 are interchangeable; require the
    # first non-initial colour that is written by rules of colour 0 (in key order)
    # to be... (left out: correctness first).
    md = Model(m, K=K)
    order = list(md.unit_pairs)
    it = 0; t0 = time.time()
    while S.solve():
        it += 1
        model = set(l for l in S.get_model() if l > 0)
        alg = {key: v for (key, v), x in var.items() if x in model}
        bad = None
        for idx, units in enumerate(order):
            r = explore(md, alg, units, limit=limit)
            if r[0] == 'bad':
                bad = r[1]
                if idx: order.insert(0, order.pop(idx))
                break
        if bad is None:
            print('SURVIVOR after', it, 'iterations', round(time.time() - t0, 1), 's')
            for key in keys:
                print('  ', key, '->', alg[key])
            sys.stdout.flush()
            return alg
        S.add_clause([-var[(key, v)] for (key, v) in bad])
        if it % 200 == 0:
            print('iter', it, 'last nogood size', len(bad), round(time.time() - t0, 1), 's'); sys.stdout.flush()
        if it >= maxiter:
            print('maxiter'); return None
    print('UNSAT after', it, 'iterations', round(time.time() - t0, 1), 's: no class-rule algorithm with',
          k, 'colours and', m, 'classes survives')


if __name__ == '__main__':
    main()
