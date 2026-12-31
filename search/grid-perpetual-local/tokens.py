"""Tokenise the cycle: R = pair in the open moving straight (broad run), W = both robots alone on
walls (walking), L = anything else (local).  Print each token with duration and start config."""
import sys
from sim import NEW_EXCL, step, canon, view
from validate_local import load
def kind(m, n, x):
    v0, v1 = view(m, n, x, 0)[0], view(m, n, x, 1)[0]
    if v0[0] == 0 and v1[0] == 0 and v0[1] == 2 and v1[1] == 2 and v0[2] != v1[2]: return 'R'
    if v0[1] == 0 and v1[1] == 0 and v0[0] >= 1 and v1[0] >= 1: return 'W'
    return 'L'
def tokens(T, m, n, x):
    seen = {}; hist = []; t = 0
    while canon(x) not in seen:
        seen[canon(x)] = t; hist.append(x); x = step(m, n, x, T); t += 1
    t0 = seen[canon(x)]
    cyc = hist[t0:]
    toks = []
    for i, z in enumerate(cyc):
        k = kind(m, n, z)
        if not toks or toks[-1][0] != k: toks.append([k, i, 0, z])
        toks[-1][2] += 1
    return t0, len(cyc), toks
if __name__ == '__main__':
    T = load(sys.argv[1]); x = tuple(map(int, sys.argv[2].split(',')))
    for g in sys.argv[3:]:
        m, n = map(int, g.split('x'))
        t0, P, toks = tokens(T, m, n, x)
        print('== %dx%d period %d' % (m, n, P))
        for k, i, d, z in toks: print('  %s t=%-4d d=%-3d %s' % (k, i, d, z))
