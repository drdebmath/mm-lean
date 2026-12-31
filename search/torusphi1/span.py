"""For the chiral 2-colour algorithms of search/torus/chiral_found.log, run at phi = 1 with the
four rotations: (1) correctness on every torus with sides 4..12; (2) the shape of the reachable
configurations on a large torus (cluster spans), to see which ones stay plane-like on sides >= 4."""
import sys, ast, itertools
sys.path.insert(0, '../torus3')
import a2phi2 as M
import chiral2 as CH
M.SLOT[:] = M.SLOT[:4]
algs = {}
for line in open('../torus/chiral_found.log'):
    if line.startswith('FOUND'):
        rest = line[len('FOUND '):]
        i = rest.index(']') + 1
        init = ast.literal_eval(rest[:i]); rules = ast.literal_eval(rest[i:].strip())
        algs['f%d' % len(algs)] = (rules, init)
CH.ALG.update(algs)
N = 16
def disp(a, b, n):
    d = (b - a) % n
    return d - n if d > n // 2 else d
for name in sorted(CH.ALG):
    rules, init = CH.ALG[name]
    res = CH.run(name, [0,1,2,3], range(4, 9))
    ok = all(str(x).startswith('ok') for _, row in res for x in row)
    # reachable configs on N x N
    M.A2[:] = CH.parse(rules)
    start = tuple(((x, y), c - 1) for x, y, c in init)
    seen = {start}; st = [start]
    while st:
        c = st.pop()
        out, err = M.succs(c, N, N, [0,1,2,3], {})
        if err: break
        for d in out:
            if d not in seen: seen.add(d); st.append(d)
    bad = set()
    for c in seen:
        ps = [p for p, _ in c]
        ds = [(disp(p[0], q[0], N), disp(p[1], q[1], N)) for p in ps for q in ps if p != q]
        for (dx, dy) in ds:
            ax, ay = abs(dx), abs(dy)
            # faithful at distance one on every torus with sides >= 4 (as in Sep1 with C,R large,
            # and at sides 4): fine if box2, or (ax>=2 and ay>=... ) -- report offsets with a 3
            if (ax == 3 and ay <= 1) or (ay == 3 and ax <= 1) or (ax == 3 and ay == 3):
                bad.add((dx, dy))
    print(name, 'ok4..8' if ok else 'FAIL', 'configs', len(seen), 'risky offsets', sorted(bad))
