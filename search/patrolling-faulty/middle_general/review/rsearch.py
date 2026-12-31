"""Referee's adversarial search (independent of the author's search.py).
Usage: rsearch.py K seed seconds mode   (mode: rand = random waypoint lanes,
                                          word = words over X,Y,L(d),R(d) with waits)
Two INDEPENDENT lanes (not copies or mirrors), common period by padding at a random waypoint,
random phase; local search; final re-evaluation on a dense level grid."""
import sys, os, time, random; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from rev import Sched, cyc_len
K = int(sys.argv[1]); seed = int(sys.argv[2]); secs = float(sys.argv[3]); mode = sys.argv[4]
m = (K-1)//2; R = random.Random(seed)

def rand_lane_rand():
    n = R.randint(2, 9); c = []
    for _ in range(n):
        u = R.random()
        x = 0.0 if u < 0.3 else 1.0 if u < 0.6 else R.random()
        w = R.random()*0.5 if R.random() < 0.2 else 0.0
        c.append([x, w])
    if not any(x in (0.0, 1.0) for x, _ in c): c[0][0] = 0.0
    return c

def word_to_lane(word):
    # word: list of (kind, depth, wait); position starts at 0 (left end)
    c = []; pos = 0.0
    for kind, d, w in word:
        if kind == 'X': target = 1.0
        elif kind == 'Y': target = 0.0
        if kind in 'XY':
            c.append([pos, w]); pos = target
        elif kind == 'B':  # bounce on the current side, depth d
            c.append([pos, w]); c.append([d if pos == 0.0 else 1-d, R.random()*0.1 if R.random()<0.1 else 0.0])
    c.append([pos, 0.0])
    return c

def rand_lane_word():
    word = []; side = 0
    ncyc = R.randint(1, 3)
    for _ in range(ncyc):
        for _ in range(R.choice([0, 0, 1, 1, 2])):
            word.append(('B', R.choice([R.random()*0.3, R.random(), 0.5+R.random()*0.5]), 0.0))
        word.append(('X', 0, R.random()*0.3 if R.random() < 0.15 else 0.0))
        for _ in range(R.choice([0, 0, 1, 1, 2])):
            word.append(('B', R.choice([R.random()*0.3, R.random(), 0.5+R.random()*0.5]), 0.0))
        word.append(('Y', 0, R.random()*0.3 if R.random() < 0.15 else 0.0))
    c = word_to_lane(word)
    # drop the duplicated closing point if it equals the first
    if len(c) > 1 and c[-1][0] == c[0][0]: c = c[:-1]
    return c

def mk(s, nb):
    c1, c2, ph, p1, p2 = s
    try:
        S = Sched([tuple(x) for x in c1], [tuple(x) for x in c2], ph, p1, p2)
        return S.mu(K, nb, cap=3*K)
    except AssertionError:
        return 1e18

def perturb(s, sc):
    c1, c2, ph, p1, p2 = [list(map(list, s[0])), list(map(list, s[1])), s[2], s[3], s[4]]
    for _ in range(R.randint(1, 3)):
        r = R.random()
        if r < 0.15: ph += R.gauss(0, sc)
        else:
            c = c1 if R.random() < 0.5 else c2
            i = R.randrange(len(c))
            if R.random() < 0.75:
                if c[i][0] not in (0.0, 1.0) or R.random() < 0.1:
                    c[i][0] = min(1.0, max(0.0, c[i][0] + R.gauss(0, sc)))
            else:
                c[i][1] = max(0.0, c[i][1] + R.gauss(0, sc))
    return (c1, c2, ph, p1, p2)

t0 = time.time(); best = (1e18, None); npat = 0
gen = rand_lane_rand if mode == 'rand' else rand_lane_word
while time.time() - t0 < secs:
    s = (gen(), gen(), 0.0, R.randrange(9), R.randrange(9))
    P = max(cyc_len([tuple(x) for x in s[0]]), cyc_len([tuple(x) for x in s[1]]))
    s = (s[0], s[1], R.random()*P, s[3], s[4])
    v = mk(s, 40)
    if v > 3*K: continue
    npat += 1
    sc = 0.1
    for it in range(150):
        s2 = perturb(s, sc); v2 = mk(s2, 40)
        if v2 <= v: s, v = s2, v2
        else: sc = max(0.002, sc*0.97)
    if v < best[0] + 0.05:
        vf = mk(s, 800)
        if vf < best[0]:
            best = (vf, s); print(f'{time.time()-t0:7.1f}s pattern {npat}: {vf:.6f} {s}', flush=True)
print(f'K={K} mode={mode} patterns {npat} best {best[0]:.6f} target {m+1}')
