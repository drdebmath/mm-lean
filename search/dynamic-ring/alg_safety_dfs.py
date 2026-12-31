"""Exhaustive safety check of the full algorithm for tiny rings: explores every adversary choice
(missing edge among the attempted ones, contention winner) from every start, up to depth T, with
memoisation of complete states; reports any termination before all nodes are visited."""
import sys, copy, time
sys.path.insert(0, '.')
from alg_sim import Agent, STAY, MOVE

def freeze(o):
    if isinstance(o, dict): return tuple(sorted((k, freeze(v)) for k, v in o.items()))
    if isinstance(o, (list, tuple)): return tuple(freeze(v) for v in o)
    if isinstance(o, set): return tuple(sorted(o))
    return o

def agent_key(a):
    d = dict(a.__dict__); d.pop('name', None)
    return freeze(d)

def run(n, T, cR, DPC, tlimit):
    t0 = time.time()
    seen = set(); bad = []; count = 0
    starts = []
    for pa in range(n):
        for pb in range(n):
            for s in (1, -1):
                starts.append((pa, pb, s))
    for (pa, pb, s) in starts:
        sig = (1, s)
        A = [Agent('a'), Agent('b')]
        for a in A: a.last_dir = 1; a.last_action = STAY
        stack = [(0, A, [pa, pb], [None, None], [None, None], frozenset({pa, pb}), ())]
        while stack:
            if time.time() - t0 > tlimit: return bad, count, 'timeout'
            t, A, node, port, result, visited, path = stack.pop()
            key = (t, sig, tuple(node), tuple(port), tuple(result), visited, agent_key(A[0]), agent_key(A[1]))
            if key in seen: continue
            seen.add(key); count += 1
            if t >= T: continue
            A = copy.deepcopy(A)
            acts = []
            for i in (0, 1):
                if A[i].mode == 'TERM':
                    acts.append((STAY, 0)); continue
                o = 1 - i
                snap = {'at_l': node[i] == 0,
                        'my_port': None if port[i] is None else port[i] * sig[i],
                        'other_here': node[o] == node[i],
                        'other_port': None if (node[o] != node[i] or port[o] is None) else port[o] * sig[i],
                        'result': result[i]}
                act = A[i].step(t, snap, cR, DPC)
                if A[i].mode == 'TERM':
                    if len(visited) < n: bad.append((pa, pb, s, t, i, getattr(A[i],'why',None), path)); 
                    act = (STAY, 0)
                acts.append(act)
            if bad: return bad, count, 'bad'
            if all(a.mode == 'TERM' for a in A): continue
            want = [acts[i][1] * sig[i] if acts[i][0] == MOVE else None for i in (0, 1)]
            losers = [None]
            if node[0] == node[1] and want[0] is not None and want[0] == want[1]:
                if port[0] == want[0]: losers = [1]
                elif port[1] == want[1]: losers = [0]
                else: losers = [0, 1]
            for loser in losers:
                newport = list(want)
                failed = [False, False]
                if loser is not None: newport[loser] = None; failed[loser] = True
                edges = [None if newport[i] is None else (node[i] if newport[i] == 1 else (node[i] - 1) % n) for i in (0, 1)]
                for m in {None, edges[0], edges[1]}:
                    nn, np_, nr, vis = list(node), [None, None], [None, None], set(visited)
                    for i in (0, 1):
                        if newport[i] is None:
                            nr[i] = 'failed' if failed[i] else 'stayed'
                        elif edges[i] == m:
                            np_[i] = newport[i]; nr[i] = 'blocked'
                        else:
                            nn[i] = (node[i] + newport[i]) % n; nr[i] = 'moved'; vis.add(nn[i])
                    stack.append((t + 1, copy.deepcopy(A), nn, np_, nr, frozenset(vis), path + ((m, loser, tuple(nn), tuple(np_)),)))
    return bad, count, 'done'

if __name__ == '__main__':
    n, T, cR, tl = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    print(run(n, T, cR, 24, tl))
