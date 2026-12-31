"""Open-pair dynamics for two robots, two colours, phi = 1, chirality: for every choice of
the two rules V01 (own 0 sees a 1 at p) and V10 (own 1 sees a 0 at p), each an action
(colour, move in {stay, p, p+1, p+2, p+3}), simulate an adjacent pair of different colours on
Z^2 and report the ones whose orbit stays an adjacent pair of different colours and drifts.
(A pair of equal colours in the open is invariant under the half-turn about its midpoint, and
non-adjacent or towered robots in the open are free; with 'stay' at symmetric views both are
stuck, so only these orbits travel through the interior.)"""
VEC = [(-1, 0), (0, 1), (1, 0), (0, -1)]
MOVES = [None, 0, 1, 2, 3]
acts = [(c, m) for c in range(2) for m in MOVES]
res = []
for a01 in acts:
    for a10 in acts:
        rule = {0: a01, 1: a10}
        # robot A colour 0 at (0,0), B colour 1 at (-1,0)
        st = ((0, 0), 0, (-1, 0), 1)
        seen = {}
        t = 0
        ok = True
        while True:
            pa, ca, pb, cb = st
            d = (pb[0] - pa[0], pb[1] - pa[1])
            if ca == cb or d not in VEC:
                ok = False; break
            # normalise by translation
            key = (d, ca)
            if key in seen:
                t0, pa0 = seen[key]
                drift = (pa[0] - pa0[0], pa[1] - pa0[1])
                break
            seen[key] = (t, pa)
            e = VEC.index(d)
            na, nb = [], []
            for (p, c, q, f) in ((pa, ca, pb, e), (pb, cb, pa, (e + 2) % 4)):
                nc, mv = rule[c]
                if mv is None:
                    na.append((p, nc))
                else:
                    v = VEC[(f + mv) % 4]
                    na.append(((p[0] + v[0], p[1] + v[1]), nc))
            st = (na[0][0], na[0][1], na[1][0], na[1][1])
            t += 1
        if ok and drift != (0, 0):
            res.append((a01, a10, t - t0, drift))
for r in res:
    print('V01', r[0], 'V10', r[1], 'period', r[2], 'drift', r[3])
print(len(res), 'drifting open pairs')
