import chiral2 as Ch, a2phi2 as M, sys
def norm(conf):
    # translate so that the min robot is at origin; compare shapes in the plane (big torus)
    ps = sorted(conf)
    (x0, y0), _ = ps[0]
    return tuple(sorted((((x - x0), (y - y0)), c) for (x, y), c in conf))
def trace(name, C=31, R=37, frames=[0,1,2,3], steps=400):
    rules, init = Ch.ALG[name]
    M.A2[:] = Ch.parse(rules); M.RULE_FRAMES[:] = [0,1,2,3]
    conf = tuple(((x, y), c - 1) for x, y, c in init)
    seen = {}
    for t in range(steps):
        out, err = M.succs(conf, C, R, frames, {})
        if err: print('err', err); return
        k = norm(conf)
        if k in seen:
            t0, c0 = seen[k]
            print(name, 'repeat shape at', t, 'first', t0, 'from', sorted(c0), 'to', sorted(conf), 'branches', len(out))
        else:
            seen[k] = (t, conf)
        if len(out) > 1: print('  branch at', t, len(out))
        conf = out[0]
        if t > 200 and k in seen and seen[k][0] < t - 10: pass
    return
for n in Ch.ALG:
    trace(n, steps=150)
