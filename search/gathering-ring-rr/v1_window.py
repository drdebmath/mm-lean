# Lemma V.1 of [Navarra2025Oblivious], window form: tests for proof/gatherring-lemma-v1.md
# (section of 12 Nov 2026, "Step 5 closed").  One core, small.
#
# A window is k consecutive rounds: every robot is activated exactly once, in an order the
# adversary chooses (any order is the restriction of some round robin to some k rounds).  A state
# is (un, ac): per node, the robots not yet activated in the window and those already activated.
#
#   pure  n k        Theorem A: from every configuration of T1 case (iii) with k robots on n nodes,
#                    no window keeps case (iii) at its k rounds with the biggest hole not bigger.
#   mixed n k        the per-epoch claim on all of T1 (lemmaV1.py's): a window that stays in T1
#                    with the biggest hole not bigger.  Reports the counterexamples.
#   unique n k       Proposition B: with a unique biggest hole, a window that stays in T1 makes the
#                    biggest hole grow by at least two.
#   steps n k        one-step claims on every configuration of T1 (F1, monotonicity, uniqueness,
#                    the step out of case (i) with several biggest holes).
#   rand N nlo nhi klo khi seed   Theorem A on N random starts.
#   claims n k       the intermediate claims A1, A2, A4 of the proof, on every partial window.
#   reenter n        after the step out of case (i) with several biggest holes, case (i) is not
#                    met again while the biggest hole keeps its size (occupancy level).
#   stretch n start  every round-robin order from one start: the longest stay in T1 with the
#                    biggest hole constant (start as a string of counts, '.' for empty).
#   rule n           the hypotheses (H-iii), (H-ia), (H-ib) of the note against gring.moves.
#   rand2 N seed     Theorem A on N random starts in which every hole is biggest.
#   example          the explicit run on the 11-ring with 8 robots: an epoch that starts in case
#                    (iii), stays in T1 and does not grow the biggest hole (it passes through case (i)).
import itertools, random, sys
from functools import lru_cache
from gring import task, moves as gmoves

def occ_of(un, ac):
    return frozenset(x for x in range(len(un)) if un[x] + ac[x] > 0)

@lru_cache(maxsize=None)
def info(occ, n):
    """(task, case, M, set of nodes of biggest holes, number of biggest holes)."""
    t, holes, isl = task(occ, n)
    if not holes:
        return t, None, 0, frozenset(), 0
    mx = max(l for _, l in holes)
    big = frozenset((s + i) % n for s, l in holes if l == mx for i in range(l))
    nb = sum(1 for _, l in holes if l == mx)
    case = None
    if t == 1:
        if all(l == 2 for _, l in isl):
            case = "ib" if nb > 1 else "ia"
        elif len(occ) == n - 2 and len(isl) > 1:
            case = "ii"
        else:
            case = "iii"
    return t, case, mx, big, nb

@lru_cache(maxsize=None)
def mv(occ, n, x):
    return tuple(sorted(gmoves(occ, n, x)))

def canon_starts(n, k):
    seen = set()
    for pos in itertools.combinations_with_replacement(range(n), k):
        cnt = [0] * n
        for p in pos: cnt[p] += 1
        key = min(tuple(cnt[(r + s * i) % n] for i in range(n)) for r in range(n) for s in (1, -1))
        if key not in seen:
            seen.add(key)
            yield key

def window(n, start, mode):
    """Search every window from `start` (tuple of counts).  Returns a bad run (list of states) or None.
    mode 'pure':   bad = case (iii) at the k rounds and M(end) <= M(start).
    mode 'mixed':  bad = T1 at the k rounds and at the end, and M(end) <= M(start).
    mode 'unique': start has a unique biggest hole; bad = T1 at the k rounds and at the end, and
                   M(end) < M(start) + 2."""
    zero = (0,) * n
    occ0 = frozenset(x for x in range(n) if start[x])
    m0 = info(occ0, n)[2]
    s0 = (tuple(start), zero)
    parent = {s0: None}
    stack = [s0]
    while stack:
        st = stack.pop()
        un, ac = st
        occ = occ_of(un, ac)
        t, case, m, big, nb = info(occ, n)
        assert m >= m0 or t != 1, ("biggest hole shrank", start, st)
        done = not any(un)
        if mode == "pure":
            if done:
                if m <= m0: return path(parent, st)
                continue
            if case != "iii" or m > m0: continue
        elif mode == "mixed":
            if t != 1 or m > m0: continue
            if done: return path(parent, st)
        else:
            if t != 1 or m >= m0 + 2: continue
            if done: return path(parent, st)
        for x in range(n):
            if un[x]:
                for y in mv(occ, n, x):
                    u2 = list(un); a2 = list(ac)
                    u2[x] -= 1; a2[y] += 1
                    s2 = (tuple(u2), tuple(a2))
                    if s2 not in parent:
                        parent[s2] = st
                        stack.append(s2)
    return None

def path(parent, st):
    p = []
    while st is not None:
        p.append(st); st = parent[st]
    return p[::-1]

def show(n, p):
    for un, ac in p:
        occ = occ_of(un, ac)
        t, case, m, big, nb = info(occ, n)
        print("   ", "".join(str(un[x] + ac[x]) if un[x] + ac[x] else "." for x in range(n)),
              "unactivated", "".join(str(un[x]) if un[x] else "." for x in range(n)),
              "task", t, "case", case, "M", m, "biggest holes", nb)

def run_all(n, k, mode):
    tested = bad = 0; first = None
    for start in canon_starts(n, k):
        occ = frozenset(x for x in range(n) if start[x])
        t, case, m, big, nb = info(occ, n)
        if mode == "pure" and case != "iii": continue
        if mode == "mixed" and t != 1: continue
        if mode == "unique" and (t != 1 or nb != 1): continue
        tested += 1
        p = window(n, start, mode)
        if p is not None:
            bad += 1
            if first is None: first = p
    print(mode, "n", n, "k", k, "starts tested", tested, "bad", bad)
    if first is not None: show(n, first)
    return bad

def steps(n, k):
    """One-step claims, on every configuration of T1 with k robots (occupancy and towers)."""
    cnt = 0
    for start in canon_starts(n, k):
        occ = frozenset(x for x in range(n) if start[x])
        t, case, m, big, nb = info(occ, n)
        if t != 1: continue
        for x in occ:
            for y in mv(occ, n, x):
                cnt += 1
                if y == x:
                    # a robot that stays has no empty neighbour in a biggest hole, except the lone
                    # node of case (ii)
                    if case in ("iii", "ia", "ib"):
                        assert (x - 1) % n not in big and (x + 1) % n not in big, (start, x)
                    continue
                if True:
                    occ2 = (occ | {y}) if start[x] >= 2 else ((occ - {x}) | {y})
                    t2, case2, m2, big2, nb2 = info(frozenset(occ2), n)
                    emptied = x not in occ2
                    # monotone (also out of T1)
                    assert m2 >= m, ("M shrinks", start, x, y)
                    if case in ("iii", "ia"):
                        # F1: a node that empties makes the biggest hole grow
                        assert (not emptied) or m2 >= m + 1, ("F1", start, x, y)
                        # the mover flees a biggest hole
                        assert (2 * x - y) % n in big, ("flee", start, x, y)
                        if m2 > m: assert nb2 == 1, ("unique after growth", start, x, y)
                        if nb == 1 and t2 == 1: assert nb2 == 1, ("unique kept", start, x, y)
                        if m2 == m and not emptied:
                            assert big2 <= big, ("biggest holes only die", start, x, y)
                    if case == "ib":
                        assert y in big and m2 == m, ("ib", start, x, y)
                        if t2 == 1:
                            assert case2 in ("iii", "ii"), ("ib leaves case (i)", start, x, y, case2)
                            if m >= 2: assert nb2 == nb - 1, ("ib kills one", start, x, y)
                    if case == "ii":
                        assert t2 != 1 or occ2 == occ, ("ii", start, x, y)
    print("steps n", n, "k", k, "moves checked", cnt, "ok")

def rule(n):
    """The hypotheses on the rule used in the note, against gring.moves, on every occupancy of the
    n-ring in T1: with L = big(x-1), R = big(x+1),
      case (iii) and case (i) with one biggest hole: the answers are {x - d : big(x + d)}, or stay;
      case (i) with several biggest holes: the answers are {x + d : big(x + d)}, or stay."""
    cnt = {}
    for mask in range(1, 1 << n):
        occ = frozenset(x for x in range(n) if mask >> x & 1)
        t, case, m, big, nb = info(occ, n)
        if t != 1: continue
        assert n >= m + 3
        for x in occ:
            ds = [d for d in (1, -1) if (x + d) % n in big]
            got = set(mv(occ, n, x))
            if case in ("iii", "ia"):
                assert got == ({(x - d) % n for d in ds} or {x}), (sorted(occ), x, got)
            elif case == "ib":
                assert got == ({(x + d) % n for d in ds} or {x}), (sorted(occ), x, got)
            cnt[case] = cnt.get(case, 0) + 1
    print("rule n", n, "answers checked by case", sorted(cnt.items()), "ok")

def rand(N, nlo, nhi, klo, khi, seed):
    rng = random.Random(seed); tested = bad = 0
    while tested < N:
        n = rng.randint(nlo, nhi); k = rng.randint(klo, khi)
        # a start with towers and few occupied nodes, to favour several biggest holes
        m = rng.randint(2, min(k, n - 2))
        nodes = rng.sample(range(n), m)
        start = [0] * n
        for x in nodes: start[x] = 1
        for _ in range(k - m): start[rng.choice(nodes)] += 1
        occ = frozenset(nodes)
        if info(occ, n)[1] != "iii": continue
        tested += 1
        p = window(n, tuple(start), "pure")
        if p is not None:
            bad += 1; print("BAD", n, start); show(n, p)
    print("rand pure: starts tested", tested, "bad", bad, "n in", (nlo, nhi), "k in", (klo, khi))

def rand2(N, seed):
    """Theorem A on N random starts whose holes all have the same size (every hole is biggest):
    islands of one to three nodes, towers of one to three robots."""
    rng = random.Random(seed); tested = bad = 0; maxn = maxk = 0
    while tested < N:
        j = rng.randint(2, 5); M = rng.randint(1, 3)
        start = []
        for _ in range(j):
            for _ in range(rng.choice((1, 1, 2, 2, 3))): start.append(rng.choice((1, 2, 2, 3)))
            start += [0] * M
        n = len(start); k = sum(start)
        if k > 16 or info(frozenset(x for x in range(n) if start[x]), n)[1] != "iii": continue
        tested += 1; maxn = max(maxn, n); maxk = max(maxk, k)
        p = window(n, tuple(start), "pure")
        if p is not None:
            bad += 1; print("BAD", n, start); show(n, p)
    print("rand2 pure (all holes biggest): starts tested", tested, "bad", bad, "largest n", maxn, "largest k", maxk)

def example():
    """11 nodes, 8 robots (the smallest found): a window from case (iii) that stays in T1 and does
    not grow the biggest hole.  Robots a on 2; b1 b2 on 3; c on 6; d1 d2 on 7; e1 e2 on 10."""
    n = 11
    pos = dict(a=2, b1=3, b2=3, c=6, d1=7, d2=7, e1=10, e2=10)
    order = [("d1", 6), ("c", 7), ("d2", 6), ("b1", 2), ("a", 3), ("e1", 9), ("e2", 0), ("b2", 2)]
    def line(r):
        occ = frozenset(pos.values())
        t, case, m, big, nb = info(occ, n)
        cnt = [list(pos.values()).count(x) for x in range(n)]
        print("  round", r, "".join(str(c) if c else "." for c in cnt), "task", t, "case", case,
              "M", m, "biggest holes", nb)
        return t, m
    t, m0 = line(0); assert t == 1 and info(frozenset(pos.values()), n)[1] == "iii"
    for r, (name, target) in enumerate(order, 1):
        occ = frozenset(pos.values())
        allowed = mv(occ, n, pos[name])
        assert target in allowed, (name, pos[name], target, allowed)
        print("   ", name, "on", pos[name], "allowed", allowed, "->", target)
        pos[name] = target
        t, m = line(r)
        assert t == 1 and m == m0
    assert len({name for name, _ in order}) == len(pos) == len(order)
    print("  every robot activated once; task T1 at every round; biggest hole", m0, "at the end")

def claims(n, k):
    """The intermediate claims of the proof of Theorem A, on every partial window (pure case (iii),
    biggest hole constant).  State: (un, ac, events), events = the entries into a biggest hole so
    far, as (node left, direction).
      A1  a robot that can step into a biggest hole stands on a node with no activated robot;
      A2  a robot that stays on a node y from which an entry (y, d) was made: the biggest hole on
          the other side of y was entered from its far end, event (y - d(M+1), d);
      A4  an activated robot on a node e next to a biggest hole (side d): e - d is occupied, and
          e - 2d is in a biggest hole or event (e - d(M+2), d) occurred."""
    zero = (0,) * n; nstates = nA1 = nA2 = nA4 = 0
    for start in canon_starts(n, k):
        occ0 = frozenset(x for x in range(n) if start[x])
        if info(occ0, n)[1] != "iii": continue
        m0 = info(occ0, n)[2]
        s0 = (tuple(start), zero, frozenset())
        seen = {s0}; stack = [s0]
        while stack:
            un, ac, ev = stack.pop()
            occ = occ_of(un, ac)
            t, case, m, big, nb = info(occ, n)
            if case != "iii" or m > m0: continue
            nstates += 1
            for e in occ:
                if ac[e]:
                    for d in (1, -1):
                        if (e + d) % n in big:
                            nA4 += 1
                            assert (e - d) % n in occ, ("A4 occupied", start, un, ac, e, d)
                            assert (e - 2 * d) % n in big or ((e - d * (m + 2)) % n, d) in ev, \
                                ("A4 hole", start, un, ac, e, d, ev)
            for x in range(n):
                if not un[x]: continue
                for y in mv(occ, n, x):
                    ev2 = ev
                    if y == x:
                        for (yy, d) in ev:
                            if yy == x:
                                nA2 += 1
                                assert ((x - d * (m + 1)) % n, d) in ev, ("A2", start, un, ac, x, d, ev)
                    elif y in big:
                        nA1 += 1
                        assert ac[x] == 0, ("A1", start, un, ac, x, y)
                        ev2 = ev | {(x, (y - x + 1) % n - 1)}
                    u2 = list(un); a2 = list(ac); u2[x] -= 1; a2[y] += 1
                    s2 = (tuple(u2), tuple(a2), ev2)
                    if s2 not in seen: seen.add(s2); stack.append(s2)
    print("claims n", n, "k", k, "states", nstates, "A1 checks", nA1, "A2 checks", nA2,
          "A4 checks", nA4, "ok")

def reenter(n):
    """Occupancy level (towers free): from every configuration of case (i) with several biggest
    holes, after the step into a biggest hole (the node left empties or not), follow the moves of
    cases (iii), (i) with one biggest hole and (ii) that empty no node (so the biggest hole keeps
    its size).  Claim: case (i) is never met again; with M >= 2 neither is case (ii)."""
    nconf = 0; cases_seen = set()
    for mask in range(1, 1 << n):
        occ = frozenset(x for x in range(n) if mask >> x & 1)
        t, case, m, big, nb = info(occ, n)
        if case != "ib": continue
        nconf += 1
        for x in occ:
            for y in mv(occ, n, x):
                if y == x: continue
                for occ1 in (occ | {y}, (occ - {x}) | {y}):
                    seen = {occ1}; stack = [occ1]
                    while stack:
                        o = stack.pop()
                        t2, case2, m2, big2, nb2 = info(o, n)
                        if t2 != 1 or m2 != m: continue
                        cases_seen.add((min(m, 2), case2))
                        assert case2 not in ("ia", "ib"), ("case (i) again", sorted(occ), x, y, sorted(o))
                        if m >= 2: assert case2 == "iii", ("case (ii) with M >= 2", sorted(occ), sorted(o))
                        for z in o:
                            for w in mv(o, n, z):
                                if w != z and (o | {w}) not in seen:
                                    seen.add(o | {w}); stack.append(o | {w})
    print("reenter n", n, "configurations of case (i), several biggest holes:", nconf,
          "cases met afterwards (min(M,2), case):", sorted(cases_seen), "ok")

def stretch(n, start):
    """Fixed round-robin order (every order, up to exchanging robots that start on the same node):
    the longest number of rounds, from the start, during which the configuration is in T1 with
    the biggest hole of the start's size."""
    pos0 = tuple(x for x in range(n) for _ in range(start[x])); k = len(pos0)
    m0 = info(frozenset(pos0), n)[2]
    best = 0; worst = None; norders = 0
    for perm in itertools.permutations(range(k)):
        # robots on the same start node in increasing index order only
        if any(pos0[perm[i]] == pos0[perm[j]] and perm[i] > perm[j] for i in range(k) for j in range(i + 1, k)):
            continue
        norders += 1
        memo = {}
        def f(conf, ph):
            occ = frozenset(conf)
            t, case, m, big, nb = info(occ, n)
            if t != 1 or m != m0: return 0
            key = (conf, ph)
            if key in memo:
                assert memo[key] is not None, "cycle with the biggest hole constant"
                return memo[key]
            memo[key] = None
            j = perm[ph]; r = 0
            for y in mv(occ, n, conf[j]):
                c2 = list(conf); c2[j] = y
                r = max(r, 1 + f(tuple(c2), (ph + 1) % k))
            memo[key] = r
            return r
        r = f(pos0, 0)
        if r > best: best, worst = r, perm
    print("stretch n", n, "start", "".join(str(c) if c else "." for c in start), "k", k, "orders", norders,
          "longest stay in T1 with the biggest hole constant:", best, "rounds =", round(best / k, 2),
          "epochs; order", worst)

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd in ("pure", "mixed", "unique"):
        run_all(int(sys.argv[2]), int(sys.argv[3]), cmd)
    elif cmd == "steps":
        steps(int(sys.argv[2]), int(sys.argv[3]))
    elif cmd == "rand":
        rand(*map(int, sys.argv[2:8]))
    elif cmd == "example":
        example()
    elif cmd == "rule":
        rule(int(sys.argv[2]))
    elif cmd == "rand2":
        rand2(int(sys.argv[2]), int(sys.argv[3]))
    elif cmd == "claims":
        claims(int(sys.argv[2]), int(sys.argv[3]))
    elif cmd == "reenter":
        reenter(int(sys.argv[2]))
    elif cmd == "stretch":
        stretch(int(sys.argv[2]), tuple(int(c) if c != "." else 0 for c in sys.argv[3]))
