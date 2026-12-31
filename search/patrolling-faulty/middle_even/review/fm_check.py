"""Adversarial tests of the averaged inequalities (F) at (a,a') and (M), and of Lemma A,
using only the referee's evaluator.  Each inequality is tested with mu := the evaluated
idle value at exactly the levels the inequality's proof uses (a, c=1-a', and 1/2), on
schedules where that value is < 3."""
import sys, random, time
import numpy as np
from rev import waypoints, mu_level, segments_visits
from search import mk, period, rand_lane, mutate

def build(A, B, phi, reps=6):
    l1 = mk(*A); l2 = mk(*B)
    P1, P2 = period(l1), period(l2)
    if P2 < P1: l2 = l2[:-1] + [(l2[-1][0], l2[-1][1] + P1 - P2)]
    elif P1 < P2: l1 = l1[:-1] + [(l1[-1][0], l1[-1][1] + P2 - P1)]
    P = max(P1, P2)
    if P < 1e-9: return None
    return [waypoints(l1, reps, 0.0), waypoints(l2, reps, -P + (phi % P))], P

def segs(pts):
    """segments: list of dict(start,end,kind,depth) indexed like segments_visits ids"""
    out = []; inside = False
    for (ta, pa), (tb, pb) in zip(pts[:-1], pts[1:]):
        if pa == pb and pa in (0.0, 1.0):
            inside = False; continue
        if (pa in (0.0, 1.0) and pa != pb) or not inside:
            out.append(dict(start=ta, side0=pa, lo=min(pa, pb), hi=max(pa, pb)))
            inside = True
        else:
            out[-1]['lo'] = min(out[-1]['lo'], pb); out[-1]['hi'] = max(out[-1]['hi'], pb)
        if pb in (0.0, 1.0) and pa != pb:
            out[-1]['end'] = tb; out[-1]['side1'] = pb; inside = False
    res = []
    for s in out:
        if 'end' not in s: s['end'] = np.inf; s['side1'] = None
        if s['side0'] == 0.0 and s['side1'] == 0.0: s['kind'] = 'L'; s['D'] = s['hi']
        elif s['side0'] == 1.0 and s['side1'] == 1.0: s['kind'] = 'R'; s['D'] = 1 - s['lo']
        elif s['side0'] == 0.0 and s['side1'] == 1.0: s['kind'] = 'X'; s['D'] = None
        elif s['side0'] == 1.0 and s['side1'] == 0.0: s['kind'] = 'Y'; s['D'] = None
        else: s['kind'] = '?'; s['D'] = None
        res.append(s)
    return res

def visits_by_seg(pts, b):
    d = {}
    for s, t in segments_visits(pts, b): d.setdefault(s, []).append(t)
    return d

def F_slack(W, P, a, a2, mu):
    s = a + a2; k3 = (mu + s - 1) / (mu + s); c = 1 - a2
    tot = 0.0
    for pts in W:
        S = segs(pts); va = visits_by_seg(pts, a); vc = visits_by_seg(pts, c)
        for side, lvl, vis, kind in (('L', a, va, 'L'), ('R', a2, vc, 'R')):
            ids = sorted(vis)
            for n, i in enumerate(ids):
                sg = S[i]
                if sg['kind'] != kind or not (P + 0.1234567 <= sg['start'] < 2 * P + 0.1234567) or n == 0: continue
                D = sg['D']
                double = (kind == 'L' and D > c) or (kind == 'R' and D > 1 - a)
                if double:
                    tot += 2 * lvl - 2 * s * k3
                else:
                    ell = max(vis[i]) - max(vis[ids[n - 1]])
                    tot += 0.0 if ell > mu else 2 * D - 1 + s / (mu + s)
    avg = tot * mu / P
    return (2 * mu - 6 + 2 * s) - (mu + s) / mu * avg

def M_slack(W, P, mu):
    tot = 0.0
    for pts in W:
        S = segs(pts)
        for sg in S:
            if sg['kind'] in 'LR' and P + 0.1234567 <= sg['start'] < 2 * P + 0.1234567:
                D = sg['D']
                tot += 2 * D if D < 0.5 else (1 - 1 / mu) * (2 * D - 1)
    return (2 * mu - 5) - tot * mu / P

def lemmaA(W, P, mu):
    """check (i), (ii), (*) on last visits of 1/2 in [1.5P, 3.5P]"""
    eps = 3 - mu
    ev = []
    for r, pts in enumerate(W):
        vb = visits_by_seg(pts, 0.5)
        for i in sorted(vb):
            ev.append((max(vb[i]), min(vb[i]), r))
    ev.sort()
    x = [e[0] for e in ev]; f = [e[1] for e in ev]; own = [e[2] for e in ev]
    J = [j for j in range(len(ev)) if 1.5 * P <= x[j] <= 3.5 * P and j + 6 < len(ev)]
    worst = 9
    for j in J:
        if own[j] == own[j + 1]: return 'alternation fails', j
        d = x[j + 1] - x[j]
        if d < eps - 1e-9 or d > 1 - eps + 1e-9: return 'spacing fails', d, eps
        e = lambda k: f[k + 2] - x[k] - 1
        h = lambda k: x[k] - f[k]
        lhs = d + e(j + 1) + h(j + 3) + e(j + 3)
        worst = min(worst, 1 - eps - lhs)
    return 'ok', worst

def mu_at(W, P, levels):
    return max(mu_level(W, b, 5, P, 2 * P) for b in levels)

def search(seed, secs, which, a=0.125, a2=0.125):
    rng = random.Random(seed); t0 = time.time()
    if which == 'F': lev = [a, 1 - a2, 0.5]
    elif which == 'M' or which == 'A': lev = [0.5]
    def obj(A, B, phi):
        r = build(A, B, phi)
        if r is None: return 1e9, None
        W, P = r
        mu = mu_at(W, P, lev)
        if not mu < 3 - 1e-9: return 100 + min(mu, 1e6), None
        if which == 'F': return F_slack(W, P, a, a2, mu), mu
        if which == 'M': return M_slack(W, P, mu), mu
        res = lemmaA(W, P, mu)
        return (res[1] if res[0] == 'ok' else -1e3), (mu, res)
    best = (1e9,); n = 0
    while time.time() - t0 < secs:
        A = rand_lane(rng); tie = rng.random()
        B = rand_lane(rng) if tie < 0.5 else [[1 - p for p in A[0]], list(A[1])] if tie < 0.8 else [list(A[0]), list(A[1])]
        phi = rng.random() * 6
        cur, info = obj(A, B, phi)
        for it in range(200):
            if time.time() - t0 > secs: break
            A2, B2, phi2 = A, B, phi; r = rng.random()
            if r < 0.4: A2 = mutate(A, rng)
            elif r < 0.8: B2 = mutate(B, rng)
            else: phi2 = phi + rng.gauss(0, 0.1)
            v, inf2 = obj(A2, B2, phi2); n += 1
            if v <= cur: A, B, phi, cur, info = A2, B2, phi2, v, inf2
        if cur < best[0]:
            best = (cur, info, A, B, phi); print(which, 'best slack', round(cur, 6), 'info', info, flush=True)
    print('evals', n); print('BEST', best)

if __name__ == '__main__':
    which = sys.argv[1]; secs = float(sys.argv[2]); seed = int(sys.argv[3])
    a = float(sys.argv[4]) if len(sys.argv) > 4 else 0.125
    a2 = float(sys.argv[5]) if len(sys.argv) > 5 else a
    search(seed, secs, which, a, a2)
