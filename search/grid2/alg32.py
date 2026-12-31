"""THREE robots, TWO colours (W = 0, K = 1): terminating exploration of an m x n grid, FSYNC, phi = 1,
no chirality, towers allowed.  Main phase = main2.rule (columns 1..n-1); column 0 is swept first and the
5 extra views below (found by gadget.py) hand over to the main phase.

Start: K at (0,0), W at (2,0), K at (3,0)   (needs m >= 4; node (1,0) is visited on the way back).
usage: python alg32.py H   -> checks all m x n grids with 4 <= m <= H, 2 <= n <= H"""
import sys
from model import simulate, actions
from main2 import rule, W, K
from model import NONE_KEY
X = NONE_KEY
E = (0, 0); w = (1, 0); k = (0, 1)
EXTRA = {   # canonical view (own, M(self), M(N), M(E), M(S), M(W)) -> (new colour, direction 0..4)
    (K, k, E, k, X, w): (W, 1),   # g1: leader at (1,0) sees K ahead, W behind, wall: turn W, climb onto the corner K
    (W, w, E, w, k, X): (K, 3),   # g2
    (W, w, E, E, E, w): (K, 0),   # g3
    (K, k, E, k, k, X): (W, 1),   # g4
    (K, k, E, E, E, k): (W, 0),   # g5
    (W, w, E, E, E, E): (W, 0),   # g6
    (W, w, E, E, E, X): (K, 2),   # g7
}
class Alg(dict):
    def get(self, v, d=None):
        if v in EXTRA: return EXTRA[v]
        a = rule(v)
        return a if a is not None else (v[0], 0)      # no rule: not enabled
INIT = [(0, 0, K), (2, 0, W), (3, 0, K)]
if __name__ == '__main__':
    H = int(sys.argv[1]); bad = 0; V = set()
    for m in range(4, H + 1):
        for n in range(2, H + 1):
            st, info, used = simulate(INIT, Alg(), m, n, 2)
            if st != 'OK': bad += 1; print(m, n, st, info)
            V |= used
    for v in V:
        assert Alg().get(v) in actions(v, 2), v
    print('bad', bad, 'views', len(V))
