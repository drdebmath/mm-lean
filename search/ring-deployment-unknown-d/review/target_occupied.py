"""Deterministic check that the free-path test must include the target point tau_i.
n = 5, L = 1: x = (0, 1/10, 1/2, 7/10, 9/10); residues (0, -1/10, 1/10, 1/10, 1/10), median 1/10.
r_0's target is 1/10, exactly where r_1 stands. MED (arc includes tau_0) keeps r_0 still;
the mutant 'free if rel[1] >= delta' sends r_0 onto r_1 (a collision)."""
from fractions import Fraction as F
from med_adversary import med_local
from mutants import m4
x = [F(0), F(1, 10), F(1, 2), F(7, 10), F(9, 10)]
rel = sorted((p - x[0]) % 1 for p in x)
print('MED move of r_0     :', med_local(rel, F(1), 5)[0])
print('mutant move of r_0  :', m4(rel, F(1), 5)[0], '(= position of r_1: collision)')
