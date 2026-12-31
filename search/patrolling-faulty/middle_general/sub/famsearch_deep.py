"""Structured local search (K=5 by default): each lane = n cycles of X,[Rb(d)],Y,[Lb(d)] with
optional waits; depths/waits/phase optimised by random local search.  Looks for max_b mu_b < m+1."""
import sys, os, time, random
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from vev import evaluate, lane_len
def build(p, ncyc):
    # p: list of 4 numbers per cycle: right-bounce depth, left-bounce depth, wait at 1, wait at 0
    wp = []
    for c in range(ncyc):
        rd, ld, w1, w0 = p[4*c:4*c+4]
        wp.append((0.0, w0)); wp.append((1.0, w1))
        if rd > 0.005: wp.append((1-rd, 0.0)); wp.append((1.0, 0.0))
        if ld > 0.005: wp.append((0.0, 0.0)); wp.append((ld, 0.0))
    # remove consecutive duplicates of position with zero wait
    out = []
    for x, w in wp:
        if out and abs(out[-1][0]-x) < 1e-12: out[-1] = (x, out[-1][1]+w)
        else: out.append((x, w))
    if len(out) > 1 and abs(out[0][0]-out[-1][0]) < 1e-12:
        out[0] = (out[0][0], out[0][1]+out[-1][1]); out.pop()
    return out
def score(s, K, nb):
    p1, p2, ph, n1, n2 = s
    l1, l2 = build(p1, n1), build(p2, n2)
    P = max(lane_len(l1), lane_len(l2))
    return evaluate(l1, l2, ph % P, K, nb=nb, cap=8*K)[0]
def clip(v): return min(0.95, max(0.0, v))
if __name__ == '__main__':
    K = int(sys.argv[1]); R = random.Random(int(sys.argv[2])); T = float(sys.argv[3])
    m = (K-1)//2; t0 = time.time(); best = (1e9, None); npat = 0
    while time.time()-t0 < T:
        n1 = R.choice([1, 1, 2]); n2 = R.choice([1, 1, 2])
        p1 = [R.choice([0, 0.5+0.2*R.random(), R.random()*0.7]) if i % 4 < 2 else (0 if R.random() < 0.8 else R.random()*0.3) for i in range(4*n1)]
        p2 = [R.choice([0, 0.5+0.2*R.random(), R.random()*0.7]) if i % 4 < 2 else (0 if R.random() < 0.8 else R.random()*0.3) for i in range(4*n2)]
        s = [p1, p2, R.random()*3, n1, n2]; v = score(s, K, 120); npat += 1; stall = 0
        while stall < 150 and time.time()-t0 < T:
            q1, q2, ph = list(s[0]), list(s[1]), s[2]
            r = R.random()
            if r < 0.4: i = R.randrange(len(q1)); q1[i] = clip(q1[i] + R.gauss(0, 0.05))
            elif r < 0.8: i = R.randrange(len(q2)); q2[i] = clip(q2[i] + R.gauss(0, 0.05))
            else: ph = ph + R.gauss(0, 0.05)
            s2 = [q1, q2, ph, n1, n2]; v2 = score(s2, K, 120)
            if v2 <= v:
                if v2 < v - 1e-9: stall = 0
                s, v = s2, v2
            stall += 1
        vf = score(s, K, 1500)
        if vf < best[0]:
            best = (vf, s); print(f'{time.time()-t0:6.1f}s #{npat}: {vf:.5f}', [round(x,3) for x in s[0]], [round(x,3) for x in s[1]], round(s[2],3), s[3], s[4], flush=True)
    print('patterns', npat, 'best', round(best[0], 6), 'target', m+1)
