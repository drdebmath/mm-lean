"""Stress test: the unfolding Lemma 3 of proof/trees-known-n.md applied to a 16K_eff-deep
ball with a PATH hung at one of its leaves (the trees T_L of the closure report).

Re-uses (read-only) the referee's independent checker search/trees/review/check_unfold.py:
its analyse() checks (C1)-(C3), (I1)-(I3), builds T'' explicitly as a port-labelled tree,
validates it, re-simulates the robot on it with a plain simulator, and checks that the robot
halts on T'' with unvisited nodes.  Here the tree class is extended so that one leaf a of the
ball carries a path of P extra nodes (a becomes a degree-2 terminal; path nodes are degree-2
terminals; the tip is a leaf). Path words are reduced, so the embedding in Gamma is injective.
"""
import random, sys
sys.path.insert(0, 'search/trees/review')
import check_unfold as cu

class PathTree(cu.Tree):
    def __init__(s, H, a, P, seed):
        super().__init__(H, 0, seed)
        s.a, s.P = a, P
    def kind(s, z):
        if len(z) < s.H: return 3
        if s.P > 0 and z[:s.H] == s.a:
            k = len(z) - s.H
            return 2 if k < s.P else 1
        return 1

def leaves_visited(R, T, w0, cap=200000):
    tr, halted = cu.simulate(R, T.deg, T.nbr, w0, cap)
    return [z for z, s in tr if len(z) == T.H], halted

def main(trials, seed):
    rng = random.Random(seed)
    st = dict(tried=0, halted=0, inhyp=0, entered_path=0, inhyp_and_path=0, fails={}, longs_max=0)
    for it in range(trials):
        if rng.random() < 0.6:
            R = cu.modal_robot(rng.randrange(2, 10), rng, rng.choice([0.02, 0.05, 0.1]))
            H = 48
        else:
            K = 3
            R = cu.random_robot(K, rng, rng.choice([0.05, 0.15, 0.3])); H = 48
        base = PathTree(H, None, 0, rng.random())
        w0 = cu.adaptive_start(R, H, rng)
        if w0 is None: w0 = cu.random_leaf(base, rng)
        lv, _ = leaves_visited(R, base, w0)
        lv = [z for z in lv if z != w0]
        if not lv: continue
        a = rng.choice(lv)
        P = rng.randrange(1, 40)
        T = PathTree(H, a, P, base.seed)
        st['tried'] += 1
        try:
            r = cu.analyse(R, T, w0)
        except cu.Fail as e:
            st['fails'][str(e)] = st['fails'].get(str(e), 0) + 1
            continue
        if r is None: continue
        st['halted'] += 1
        tr, _ = cu.simulate(R, T.deg, T.nbr, w0, 200000)
        entered = any(len(z) > H for z, s in tr)
        st['entered_path'] += entered
        if r['inhyp']:
            st['inhyp'] += 1
            st['inhyp_and_path'] += entered
            st['longs_max'] = max(st['longs_max'], r['longs'])
    print(st)

if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]))
