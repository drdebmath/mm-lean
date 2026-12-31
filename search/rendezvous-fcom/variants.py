"""Five-colour simplifications of NS-FCOM-6-color, checked against the sim.py adversary."""
from fractions import Fraction as Fr
from sim import Model, explore, KEEP
from known import six

def merge_IM():   # I and M merged: X -> (C_kappa, S); colours X=0, C=1..3, N=4
    alg = {}
    for k in range(3):
        alg[(0, k)] = (1 + k, 'S'); alg[(4, k)] = (0, 'O')
        for j in range(3):
            alg[(1 + j, k)] = [(0, 'H'), (0, 'O'), (4, 'S')][(k - j) % 3]
    return alg

def no_N():       # offset 2 writes C_{kappa-1} instead of N; colours I=0, C=1..3, M=4
    alg = {}
    for k in range(3):
        alg[(0, k)] = (1 + k, 'S'); alg[(4, k)] = (KEEP, 'S')
        for j in range(3):
            alg[(1 + j, k)] = [(4, 'H'), (4, 'O'), (1 + (k - 1) % 3, 'S')][(k - j) % 3]
    return alg

def start_C0():   # no I: both start in C0; colours C=0..2, M=3, N=4
    alg = {}
    for k in range(3):
        alg[(3, k)] = (KEEP, 'S'); alg[(4, k)] = (3, 'O')
        for j in range(3):
            alg[(j, k)] = [(3, 'H'), (3, 'O'), (4, 'S')][(k - j) % 3]
    return alg

def merge_IN():   # I and N merged into Y -> (M, O); colours Y=0, C=1..3, M=4
    alg = {}
    for k in range(3):
        alg[(0, k)] = (4, 'O'); alg[(4, k)] = (KEEP, 'S')
        for j in range(3):
            alg[(1 + j, k)] = [(4, 'H'), (4, 'O'), (0, 'S')][(k - j) % 3]
    return alg

if __name__ == '__main__':
    md = Model(3, K=6, fracs=(Fr(1, 4), Fr(1, 2), Fr(1)))
    print('six', [explore(md, six(), u, limit=20000)[0] for u in md.unit_pairs])
    for name, f in (('merge_IM', merge_IM), ('no_N', no_N), ('start_C0', start_C0), ('merge_IN', merge_IN)):
        md = Model(3, K=4)
        res = [explore(md, f(), u, limit=5000) for u in md.unit_pairs]
        print(name, [r[0] for r in res], sorted(next((r[1] for r in res if r[0] == 'bad'), [])))
