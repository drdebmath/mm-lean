"""Referee's own ASYNC (CORDA, instantaneous Move) safety BFS for Coin-Min.
pending: None = ready to Look; +1/-1 = pending move; 'M' = pending move whose edge is chosen
at Move time (edge='move'), or the scheduler fixes the edge at Look time (edge='look').
A Look with outcome 'stay' returns the robot to ready (its Move is a no-op)."""
import sys, os, itertools
from collections import deque
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from indep import actions

def bfs(n, coin=True, edge='move'):
    starts = [(c, (None,) * 3) for c in itertools.permutations(range(n), 3)]
    par = {s: None for s in starts}; dq = deque(starts)
    while dq:
        s = dq.popleft(); c, p = s
        for i in range(3):
            if p[i] is None:
                outs = set()
                for ch in actions(c, i, n, coin):
                    if ch == (0,): outs.add(None)
                    elif len(ch) == 2: outs |= ({'M'} if edge == 'move' else {1, -1})
                    else: outs.add(ch[0])
                for o in outs:
                    q = list(p); q[i] = o; t = (c, tuple(q))
                    if t not in par: par[t] = (s, 'r%d Looks at %s, decides %s' % (i, c, o)); dq.append(t)
            else:
                for d in ((1, -1) if p[i] == 'M' else (p[i],)):
                    nc = list(c); nc[i] = (c[i] + d) % n
                    if nc[i] in c:
                        path = ['r%d Moves %d -> %d: COLLISION with r%d' % (i, c[i], nc[i], c.index(nc[i]))]
                        u = s
                        while par[u]: path.append(par[u][1]); u = par[u][0]
                        path.append('start %s' % (u[0],))
                        return list(reversed(path))
                    q = list(p); q[i] = None; t = (tuple(nc), tuple(q))
                    if t not in par: par[t] = (s, 'r%d Moves %d -> %d' % (i, c[i], nc[i])); dq.append(t)
    return None

if __name__ == '__main__':
    for n in map(int, sys.argv[1:]):
        for edge in ('move', 'look'):
            r = bfs(n, True, edge)
            print('n=%d edge-at-%s:' % (n, edge), 'no collision' if r is None else '\n  ' + '\n  '.join(r), flush=True)
