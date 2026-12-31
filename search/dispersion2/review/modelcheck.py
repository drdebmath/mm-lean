"""Referee's exhaustive model check of Fenced-Settle on small rings.

Independent re-implementation (not derived from fence_sim.py).  For a fixed ring C_n
and port labelling, explores ALL states reachable from ALL initial configurations
with k agents, over ALL nondeterministic choices of one phase:
  * the LLE leader at every ownerless node (choice among the distinct local states
    of the participating extras -- extras with equal (entry, arc) are identical),
  * the role of every settled agent (candidate, or helper with any free target port).
Since every such choice has positive probability, "from every reachable state the
all-terminated state is reachable" <=> termination with probability 1 (finite chain).

Decision rules use only the ACTIVE agents co-located at a node (terminated agents are
invisible); the global 'term' vector is used only in assertions.

Checks: (I1)-(I4) at every phase start; no second agent terminates on a node; two
owners never at one node; extras settle by phase k-1 (layered BFS); final state
dispersed; liveness (k = n) or, for k < n, that no reachable state is all-terminated.

usage: python modelcheck.py n_max [k_minus]   (k = n - k_minus)
"""
import itertools
import os
import sys
MUT = os.environ.get("MUT", "")
STATS = {"arc1_on_term": 0, "extra_and_term": 0}


def make_ring(n, lab):
    nbr = []
    for v in range(n):
        cw, ccw = (v + 1) % n, (v - 1) % n
        nbr.append((cw, ccw) if (lab >> v) & 1 == 0 else (ccw, cw))
    return nbr


def phase_successors(n, nbr, state):
    extras, owners, term = state
    port_to = lambda v, w: 0 if nbr[v][0] == w else 1
    # ---- invariant checks at phase start (global knowledge, assertions only)
    for v in range(n):
        assert not (owners[v] is not None and term[v]), "I1"
        if owners[v] is not None:
            for p in (0, 1):
                assert owners[v][p] == term[nbr[v][p]], ("I2", state)
        if term[v]:
            for w in nbr[v]:
                assert term[w] or owners[w] is not None, ("I4", state)
    if extras and any(term):
        STATS['extra_and_term'] += 1
    for (pos, entry, arc) in extras:
        if arc == 1 and term[pos]:
            STATS['arc1_on_term'] += 1
        if arc == 0:
            assert not term[pos], ("I3a", state)
        else:
            assert term[pos] or owners[pos] is not None, ("I3b", state)
    # ---- round 3j: local step at every node
    bynode = [[] for _ in range(n)]
    for e in extras:
        bynode[e[0]].append(e)
    base_extras = []           # extras after flag reading (not yet moved)
    leader_opts = []           # per ownerless node with participants: list of entries
    for v in range(n):
        here = bynode[v]
        if owners[v] is not None:
            for (pos, entry, arc) in here:
                ex = 0 if entry == -1 else 1 - entry
                base_extras.append((pos, entry, owners[v][ex]))
        else:
            part = sorted({entry for (pos, entry, arc) in here if arc == 0 or MUT == 'ignore_arc'})
            base_extras.extend(here)
            if part:
                leader_opts.append((v, part))
    for lchoice in itertools.product(*[opts for (_, opts) in leader_opts]):
        ex_list = list(base_extras)
        own = list(owners)
        for (v, _), ent in zip(leader_opts, lchoice):
            ex_list.remove(next(e for e in ex_list if e[0] == v and e[1] == ent and (e[2] == 0 or MUT == 'ignore_arc')))
            own[v] = (0, 0)
            assert not term[v], "settle on terminated node"
        # extras move
        moved = []
        for (pos, entry, arc) in ex_list:
            ex = 0 if entry == -1 else 1 - entry
            w = nbr[pos][ex]
            moved.append((w, port_to(w, pos), arc))
        owner_nodes = [v for v in range(n) if own[v] is not None]
        role_opts = []
        for v in owner_nodes:
            f = own[v]
            opts = ['C'] + [p for p in (0, 1) if f[p] == 0]
            role_opts.append(opts)
        for rchoice in itertools.product(*role_opts):
            role = dict(zip(owner_nodes, rchoice))
            # round 3j+1: helpers move; record (host, entry port at host, home, tp)
            visits = {}
            for v, r in role.items():
                if r != 'C':
                    h = nbr[v][r]
                    visits.setdefault(h, []).append((port_to(h, v), v, r))
            # round 3j+2: local decision at nodes whose owner is a candidate (at home)
            newown = list(own)
            newterm = list(term)
            commits = []
            commit_nodes = set()
            for h in range(n):
                if own[h] is None or role[h] != 'C':
                    continue
                came = {e for (e, _, _) in visits.get(h, [])}
                if (any if MUT == 'one_side' else all)(own[h][p] == 1 or p in came for p in (0, 1)):
                    commit_nodes.add(h)
                    for (_, home, tp) in visits.get(h, []):
                        commits.append((home, tp))
            for h in commit_nodes:
                assert not newterm[h], "SAFETY: second termination on node"
                newterm[h] = 1
                newown[h] = None
            for (home, tp) in commits:
                f = list(newown[home])
                f[tp] = 1
                newown[home] = tuple(f)
            newextras = tuple(sorted((w, e, 1 if (w in commit_nodes and MUT != 'no_arc_on_commit') else a) for (w, e, a) in moved))
            # two owners never on a node is structural (own is per node); I1 checked next phase
            yield (newextras, tuple(newown), tuple(newterm))


def check(n, k, lab):
    nbr = make_ring(n, lab)
    inits = set()
    for combo in itertools.combinations_with_replacement(range(n), k):
        inits.add((tuple(sorted((p, -1, 0) for p in combo)), (None,) * n, (0,) * n))
    succ = {}
    layer = set(inits)
    seen = set(inits)
    depth = 0
    frontier = list(inits)
    # layered BFS up to depth k to check the settling bound, then plain BFS
    while layer and depth <= k:
        if depth == k:
            for s in layer:
                assert len(s[0]) == 0, ("extra not settled by phase k-1", s)
        nxt = set()
        for s in layer:
            if s not in succ:
                succ[s] = set(phase_successors(n, nbr, s))
            nxt |= succ[s]
        seen |= nxt
        layer = nxt
        depth += 1
    stack = [s for s in seen if s not in succ]
    while stack:
        s = stack.pop()
        if s in succ:
            continue
        succ[s] = set(phase_successors(n, nbr, s))
        for t in succ[s]:
            if t not in succ:
                stack.append(t)
    states = list(succ)
    final = [s for s in states if not s[0] and all(o is None for o in s[1])]
    for s in final:
        assert sum(s[2]) == k
    if k < n:
        assert not final, "k<n terminated?!"
        return len(states), 0
    # liveness: reverse reachability from final states
    pred = {s: [] for s in states}
    for s, ts in succ.items():
        for t in ts:
            pred[t].append(s)
    good = set(final)
    st = list(final)
    while st:
        t = st.pop()
        for s in pred[t]:
            if s not in good:
                good.add(s)
                st.append(s)
    bad = [s for s in states if s not in good]
    assert not bad, ("state from which termination is impossible", bad[0])
    return len(states), len(final)


if __name__ == "__main__":
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    kminus = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    for n in range(3, nmax + 1):
        k = n - kminus
        if k < 1:
            continue
        tot = 0
        for lab in range(2 ** n):
            ns, nf = check(n, k, lab)
            tot += ns
        print(f"n={n} k={k}: all {2**n} labellings OK; total reachable states {tot}; stats {STATS}", flush=True)
