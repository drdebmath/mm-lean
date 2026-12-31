"""Sanity check of the checker: broken variants must be rejected."""
import alg, check
orig = alg.decide
def m1(v):   # corner rule removed: leader idles at a corner
    mv, c = orig(v)
    me, robots, missing = v
    if me in 'LR' and len(robots) == 1:
        (d, o), = robots.items()
        g = alg.neg(d); s = alg.side(me, g)
        if abs(d[0]) + abs(d[1]) == 1 and g in missing and s in missing and alg.neg(s) not in missing:
            return (None, me)
    return (mv, c)
def m2(v):   # leader also moves when follower at distance 2 (non-sequential): may break under ASYNC
    mv, c = orig(v)
    me, robots, missing = v
    if me in 'LR' and len(robots) == 1:
        (d, o), = robots.items()
        if d[0] == 0 or d[1] == 0:
            if abs(d[0]) + abs(d[1]) == 2:
                g = (-d[0] // 2, -d[1] // 2)
                if g not in missing: return (g, me)
    return (mv, c)
for name, f in (('no-corner', m1), ('leader-runs', m2)):
    check.decide = f
    for m, n in ((4, 5), (5, 6)):
        try:
            print(name, m, n, check.check_grid(m, n, check.initial_states(m, n))[1][:3])
        except RuntimeError as e:
            print(name, m, n, 'ERROR', str(e)[:80])
