import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
from rev import Sched
alt = [(0.0, 0), (1.0, 0)]
mir = [(1.0, 0), (0.0, 0)]
for K in (3, 5, 7):
    m = (K-1)//2
    print('K', K, 'mirrored alternation', round(Sched(alt, alt, 1.0).mu(K, 400), 6), 'target', m+1)
    print('   same-phase alternations', round(Sched(alt, alt, 0.0).mu(K, 400), 6))
    print('   phase 0.37', round(Sched(alt, alt, 0.37).mu(K, 400), 6))
    print('   one alternation alone (lane 2 parked at 0)', Sched(alt, [(0.0, 0)], 0.0, P=2).mu(K, 100))
# per-level profile of mirrored alternation, K=7: expect max(m+1-2y, m+2y)
s = Sched(alt, alt, 1.0); nper = 40
for y in (0.05, 0.1, 0.2, 0.25, 0.3, 0.45, 0.5-1e-9):
    print('K7 y', y, s.mu_b(y, 7, nper), max(4-2*y, 3+2*y))
# K=3 tight bounce family X,R(h),Y,L(1-h) vs half shift
for h in (0.5, 0.6, 0.7):
    c = [(0.0, 0), (1.0, 0), (1-h, 0), (1.0, 0), (0.0, 0), (1-h, 0)]
    from rev import cyc_len
    print('K3 XRYL h', h, round(Sched(c, c, cyc_len(c)/2).mu(3, 400), 6))
