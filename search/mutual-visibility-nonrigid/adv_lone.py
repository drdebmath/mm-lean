"""Adversarial variant for the lone internal robot (line 22 of Shrink): the robot's frame is chosen
so that it heads for the edge midpoint FARTHEST from it, and every move is interrupted after
exactly delta.  Checks whether the lone internal robot can be kept inside forever."""
import math, random, sys
import shrink_sim as s

orig = s.compute
def compute(pos, light, i, rng, mirror):
    act, d, lt = orig(pos, light, i, rng, mirror)
    V = s.visible(pos, i); P = [pos[i]] + [pos[j] for j in V]
    hv = s.hull_strict(P)
    if act == 'move' and 0 not in hv and len(P) > 3 and all(light[j] == 'V' for j in V) and s.in_interior(P, 0):
        m = len(hv)
        mids = [((P[hv[t]][0]+P[hv[(t+1)%m]][0])/2, (P[hv[t]][1]+P[hv[(t+1)%m]][1])/2) for t in range(m)]
        d = max(mids, key=lambda q: math.dist(q, pos[i]))
    return act, d, lt
s.compute = compute
if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
    for trial in range(12):
        n = rng.choice([5, 7, 9]); pos = s.gen('symcentre', n, rng)
        for delta in [0.05, 0.01]:
            for act in ['all', 'random']:
                print(n, delta, act, s.run(pos, delta, 'early', rng, maxr=20000, act=act), flush=True)
