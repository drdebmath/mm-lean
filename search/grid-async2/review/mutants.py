"""Referee: the independent checker must reject broken variants."""
import c3_indep as C
orig = C.local_decide
def no_corner(col, robots, exists):
    if col in 'LR' and len(robots) == 1:
        (d, oc), = robots.items()
        g = -d; s = C.side(col, g)
        if abs(d.real) + abs(d.imag) == 1 and exists(-s) and not exists(g) and not exists(s):
            return None, col
    return orig(col, robots, exists)
def no_P(col, robots, exists):   # rule P never fires
    if col in 'LR' and len(robots) == 1:
        (d, oc), = robots.items()
        g = -d; s = C.side(col, g)
        if abs(d.real) + abs(d.imag) == 1 and oc == 'F' and not exists(-s):
            if exists(g): return g, col
            if exists(s): return s, col
            return -s, C.other(col)
    return orig(col, robots, exists)
def follower_wrong(col, robots, exists):  # follower picks the other node in diagonal case
    mv, nc = orig(col, robots, exists)
    if col == 'F' and mv is not None:
        (d, oc), = robots.items()
        if d.real != 0 and d.imag != 0:
            return d - mv, nc
    return mv, nc
def leader_runs(col, robots, exists):  # leader also moves when follower straight at distance 2
    if col in 'LR' and len(robots) == 1:
        (d, oc), = robots.items()
        if (d.real == 0 or d.imag == 0) and abs(d.real) + abs(d.imag) == 2 and exists(-d / 2):
            return -d / 2, col
    return orig(col, robots, exists)
for name, f in (('no-corner', no_corner), ('no-P', no_P), ('follower-wrong', follower_wrong), ('leader-runs', leader_runs)):
    C.local_decide = f
    for W, H in ((4, 5), (5, 6)):
        try:
            r = C.check(W, H)
            print(name, W, H, 'states', r[0], 'both-enabled', r[3], 'unvisited', [(int(z.real), int(z.imag)) for z in r[4][:4]])
        except RuntimeError as e:
            print(name, W, H, 'ERROR', str(e)[:90])
C.local_decide = orig
for W, H in ((2, 5), (5, 2), (2, 2)):
    try:
        print('orig', W, H, C.check(W, H)[:4])
    except RuntimeError as e:
        print('orig', W, H, 'ERROR', str(e)[:90])
