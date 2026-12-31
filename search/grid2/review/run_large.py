"""Large-grid runs of the referee's independent simulator, plus the round count."""
import indep_alg32 as A
for m, n in [(60, 60), (100, 5), (5, 100), (3, 100), (100, 3), (41, 77), (77, 41), (4, 3), (3, 4), (4, 100), (100, 4)]:
    init = A.INIT if m >= 4 else A.INIT_T
    st, t, br, _ = A.run(A.RULES_STRICT, init, m, n)
    print(m, n, st, 'terminal round', t, 'branching', br)
