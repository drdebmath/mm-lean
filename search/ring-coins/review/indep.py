"""Independent re-implementation (referee) of Coin-Min, written from Berard et al. 2016,
Table 7 + corrected RC5 (Sect. 7.3) + the report's rule RP, in GAP form (no RLE strings).

Gap reading of robot r in direction d: (g1, g2, g3) = free nodes between r and the next robot
in direction d, between that robot and the following one, and between the last one and r.
An F-R-T pattern with only R1/R2/R3 blocks corresponds to a gap triple as follows:
 (R1,Fx,R1,Fy,R1,Fz) <-> (x,y,z), x,y,z>0 ; (R1,Fx,R2,Fz) <-> (x,0,z) ; (R2,Fx,R1,Fz) <-> (0,x,z);
 (R3,F n-3) <-> (0,0,n-3).
Front = move in direction d, Back = move in direction -d, Doubt = move, edge chosen by scheduler.
Model M2: in a symmetric view every move is a scheduler-chosen edge.
literal_B=True: RC2 only matches when all three blocks are R1 with F_y, y>0 (an RLE-literal
implementation of the pattern (R1,Fx,R1,Fy,R1,Fx)); False: y = 0 allowed (B_n of Def. 9).
"""
import itertools, sys, time
import networkx as nx

def gaps(c, i, d, n):
    p = c[i]; occ = set(c); out = []; g = 0
    for s in range(1, n + 1):
        q = (p + d * s) % n
        if q in occ:
            out.append(g); g = 0
        else:
            g += 1
    return tuple(out)  # length 3, last entry ends back at r

def rule(g, n, literal_B=False):
    x, y, z = g
    if g == (0, 2, n - 5): return 'B'                     # RL1
    if g == (1, n - 6, 2): return 'F'                     # RL2
    if g == (3, 0, n - 6): return 'F'                     # RL3
    if y == 0 and x > 0 and z > 0 and 4 <= x < z: return 'F'   # RC1 (A_n)
    if x == z and x > 0 and x != y and (y > 0 or not literal_B): return 'D'  # RC2 (B_n)
    if 0 < x < z < y and (x, z) != (1, 2): return 'F'    # RC3 (C_n)
    if g == (0, 0, n - 3): return 'B'                     # RC4 (D_n)
    if g == (0, 1, n - 4): return 'B'                     # RC5 corrected (E_n)
    if x == y == z: return 'C'                            # RP (new)
    return None

def actions(c, i, n, coin=True, literal_B=False):
    """list of chance outcomes; each outcome = tuple of displacements the scheduler may pick."""
    ga, gb = gaps(c, i, +1, n), gaps(c, i, -1, n)
    sym = ga == gb
    ms = set()
    for d, g in ((+1, ga), (-1, gb)):
        r = rule(g, n, literal_B)
        if r == 'F': ms.add(d)
        elif r == 'B': ms.add(-d)
        elif r == 'D': ms.add('M')
        elif r == 'C': ms.add('C')
    if 'C' in ms:
        assert ms == {'C'}
        return [(0,), (1, -1)] if coin else [(0,)]
    if sym and ms: return [(1, -1)]
    if 'M' in ms: raise AssertionError('Doubt in asymmetric view %r' % (c,))
    if len(ms) > 1: raise AssertionError('conflict %r %d' % (c, i))
    if ms: return [(ms.pop(),)]
    return [(0,)]

def build(n, sched='ssync', coin=True, literal_B=False):
    configs = list(itertools.permutations(range(n), 3))
    subsets = {'ssync': [s for r in (1, 2, 3) for s in itertools.combinations(range(3), r)],
               'seq': [(0,), (1,), (2,)], 'fsync': [(0, 1, 2)]}[sched]
    G = {}  # node -> list of (label set, list of successor nodes)  [prob. choice among successors]
    unsafe = []
    for c in configs:
        acts = [actions(c, i, n, coin, literal_B) for i in range(3)]
        al = []
        for A in subsets:
            succ = []
            for chance in itertools.product(*[acts[i] for i in A]):
                alts = set()
                for disp in itertools.product(*chance):
                    new = list(c)
                    for i, dd in zip(A, disp): new[i] = (c[i] + dd) % n
                    if len(set(new)) < 3: unsafe.append((c, A, disp)); continue
                    sw = False
                    for (i, di), (j, dj) in itertools.combinations(zip(A, disp), 2):
                        if di and dj and new[i] == c[j] and new[j] == c[i]: sw = True
                    if sw: unsafe.append((c, A, disp)); continue
                    alts.add(tuple(new))
                alts = sorted(alts)
                if len(alts) == 1: succ.append(alts[0])
                else:
                    node = ('sched', c, A, chance)
                    G[node] = [(frozenset(), [t]) for t in alts]
                    succ.append(node)
            al.append((frozenset(A), succ))
        G[c] = al
    return G, unsafe

def fair_ec(G, avoid):
    """maximal end components of the sub-MDP avoiding `avoid` states; return one whose
    action labels cover all 3 robots, or None."""
    alive = {u: list(al) for u, al in G.items() if not avoid(u)}
    while True:
        changed = False
        # remove actions leaving alive set; remove states with no actions
        stable = False
        while not stable:
            stable = True
            for u in list(alive):
                new = [(A, s) for A, s in alive[u] if all(t in alive for t in s)]
                if len(new) != len(alive[u]): alive[u] = new; changed = True
                if not new: del alive[u]; stable = False; changed = True
        H = nx.DiGraph(); H.add_nodes_from(alive)
        for u, al in alive.items():
            for A, s in al:
                for t in s: H.add_edge(u, t)
        cid = {}
        for k, comp in enumerate(nx.strongly_connected_components(H)):
            for u in comp: cid[u] = k
        for u in list(alive):
            new = [(A, s) for A, s in alive[u] if all(cid[t] == cid[u] for t in s)]
            if len(new) != len(alive[u]): alive[u] = new; changed = True
        if not changed: break
    comps = {}
    for u in alive: comps.setdefault(cid[u], []).append(u)
    for k, us in comps.items():
        lab = set()
        for u in us:
            for A, s in alive[u]: lab |= A
        if lab == {0, 1, 2}: return us
    return None

def check(n, sched='ssync', coin=True, literal_B=False, robots=(0, 1, 2), nodes=(0,)):
    G, unsafe = build(n, sched, coin, literal_B)
    if unsafe: return 'UNSAFE', unsafe[:3]
    for r in robots:
        for v in nodes:
            ec = fair_ec(G, lambda u, r=r, v=v: (not isinstance(u[0], str)) and u[r] == v)
            if ec: return 'LIVENESS FAILS (robot %d avoids node %d)' % (r, v), [u for u in ec if not isinstance(u[0], str)][:4]
    return 'ok', None

if __name__ == '__main__':
    sched = sys.argv[1]; flags = sys.argv[2]
    for n in map(int, sys.argv[3:]):
        t = time.time()
        res = check(n, sched, coin='nocoin' not in flags, literal_B='literal' in flags)
        print('n=%d %s %s: %s %s (%.1fs)' % (n, sched, flags, res[0], res[1] if res[1] else '', time.time() - t), flush=True)
