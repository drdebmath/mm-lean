"""Try to merge colours of alg4: collect every (view -> world-frame-free action) used on all grids up to H,
apply a colour map, detect conflicts, then re-simulate the merged table strictly on all grids."""
import sys, itertools
from model import nodes, world_nb, SYMS, sequential, actions
from alg4 import rule, INIT

def canon(own, node, wnb):
    best = None
    for g in SYMS:
        loc = tuple(wnb[g[j]] for j in range(4))
        key = tuple(('~',) if x == 'X' else x for x in loc)
        if best is None or key < best[0]: best = (key, g, loc)
    return best

def collect(H):
    table = {}
    for m in range(3, H + 1):
        for n in range(3, H + 1):
            st, t, vis, conf, trace = sequential(rule, INIT, m, n)
            assert st == 'OK'
            for cf in trace:
                M = nodes(cf)
                for i, (r, c, k) in enumerate(cf):
                    wnb = world_nb(M, r, c, m, n)
                    key, g, loc = canon(k, M[(r, c)], wnb)
                    acts = actions(rule, cf, i, m, n, M)
                    assert len(acts) <= 1
                    if not acts: a = None
                    else:
                        nk, w = next(iter(acts))
                        a = (nk, 0 if w == 0 else [j for j in range(4) if g[j] == w - 1][0] + 1)
                    table.setdefault((k, M[(r, c)], key), set()).add(a)
    return table

def mapped(table, phi):
    f = lambda t: tuple(sorted(phi[x] for x in t)) if isinstance(t, tuple) and t != ('~',) else t
    out = {}
    for (k, node, key), acts in table.items():
        nkey = tuple(('~',) if x == ('~',) else tuple(sorted(phi[c] for c in x)) for x in key)
        # canonical form may change after mapping: recanonicalise with frames
        for a in acts:
            na = None if a is None else (phi[a[0]], a[1])
            out.setdefault((phi[k], tuple(sorted(phi[c] for c in node)), nkey), set()).add(na)
    return out

if __name__ == '__main__':
    H = int(sys.argv[1])
    T = collect(H)
    print('views', len(T), 'enabled', sum(1 for v in T.values() if v != {None}))
    cols = ['a', 'b', 'c', 'm', 'e']
    for target in (3, 4, 5):
        for phi_vals in itertools.product(range(target), repeat=5):
            if set(phi_vals) != set(range(target)) or phi_vals[0] != 0: continue
            phi = dict(zip(cols, [str(v) for v in phi_vals]))
            # rule for merged colours: look up via all frames
            def mrule(own, node, nb, phi=phi):
                inv = None
                return None
            # build merged table in local-frame form: key = (own,node,loc tuple) for all 8 frames
            MT = {}; bad = False
            for (k, node, key), acts in T.items():
                for g in SYMS:
                    loc = tuple(key[g[j]] for j in range(4))
                    mloc = tuple('X' if x == ('~',) else tuple(sorted(phi[c] for c in x)) for x in loc)
                    for a in acts:
                        if a is None: na = None
                        else:
                            nk, d = a
                            # direction d is in the canonical frame (key); in frame loc, canonical dir j sits at index inv(g)[j]
                            if d == 0: nd = 0
                            else:
                                j = d - 1; nd = [i for i in range(4) if g[i] == j][0] + 1
                            na = (phi[nk], nd)
                        mk = (phi[k], tuple(sorted(phi[c] for c in node)), mloc)
                        if mk in MT and MT[mk] != na: bad = True; break
                        MT[mk] = na
                    if bad: break
                if bad: break
            if bad: continue
            def r2(own, node, nb, MT=MT):
                return MT.get((own, node, tuple(nb)))
            init = tuple((r, c, phi[k]) for r, c, k in INIT)
            ok = True
            for m in range(3, 10):
                for n in range(3, 10):
                    st = sequential(r2, init, m, n)[0]
                    if st != 'OK': ok = False; break
                if not ok: break
            print(target, phi, 'OK' if ok else 'sim-fail', flush=True)
