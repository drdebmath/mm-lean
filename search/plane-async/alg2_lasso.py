"""Depth-bounded search for a fair non-gathering lasso of Algorithm 2 (alg2_replay) in our FCOM
model (no termination): DFS up to DEPTH events; a lasso is a successor equal to a state on the
current path such that the loop contains an arrival of each robot and a non-gathered state.
Usage: alg2_lasso.py d0 s0 s1 DEPTH [PROG]"""
import sys
from fractions import Fraction as Fr
import alg2_replay as B

def search(d0, sc, depth):
    s0 = ((Fr(0), d0), ('Test', 'Test'), (('idle',), ('idle',)), (False, False))
    path = [s0]; evs = []; onpath = {s0: 0}; seen = {}
    def dfs(s, k):
        if k >= depth: return None
        if seen.get(s, -1) >= depth - k: return None
        seen[s] = depth - k
        for e, t in B.succ(s, sc):
            if t in onpath:
                i = onpath[t]
                loop = evs[i:] + [e]
                arr = {x[1] for x in loop if x[0] == 'arrive'}
                if arr == {0, 1} and any(p[0][0] != p[0][1] for p in path[i:]):
                    return (path[:i + 1], evs[:i], path[i:], loop)
                continue
            path.append(t); evs.append(e); onpath[t] = len(path) - 1
            r = dfs(t, k + 1)
            path.pop(); evs.pop(); del onpath[t]
            if r: return r
        return None
    return dfs(s0, 0)

if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    d0, a, b, depth = Fr(sys.argv[1]), Fr(sys.argv[2]), Fr(sys.argv[3]), int(sys.argv[4])
    B.PROG = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    B.TERM = False
    r = search(d0, (a, b), depth)
    if not r: print('no lasso within depth', depth); sys.exit()
    pre_states, pre_evs, loop_states, loop_evs = r
    print('prefix:')
    for e, s in zip(pre_evs, pre_states[1:]): print(f'  {str(e):16s} pos=({s[0][0]}, {s[0][1]}) col={s[1]}')
    print('loop (returns to its first state):')
    for e, s in zip(loop_evs, loop_states[1:] + [loop_states[0]]): print(f'  {str(e):16s} pos=({s[0][0]}, {s[0][1]}) col={s[1]}')
