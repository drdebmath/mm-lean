"""Shortest ASYNC execution of Coin-Min (n given) reaching a collision; prints it."""
import itertools, sys
from collections import deque
from mdp import view
from coinmin import make_rule
n = int(sys.argv[1]); k = 3; rule = make_rule(n)
def look(c, i):
    key, sym, sign = view(c, i, n); out = []
    for a in rule(key, sym):
        out.append({'S': 0, 'M': 2, '+': sign, '-': -sign}[a])
    return out
P = [(c, (0,0,0)) for c in itertools.permutations(range(n), k)]
par = {s: None for s in P}; dq = deque(P)
while dq:
    s = dq.popleft(); c, p = s
    for i in range(k):
        if p[i] == 0:
            for o in look(c, i):
                q = list(p); q[i] = o; t = (c, tuple(q))
                if t not in par: par[t] = (s, 'Look r%d -> %s' % (i, o)); dq.append(t)
        else:
            for d in ((1, -1) if p[i] == 2 else (p[i],)):
                nc = list(c); nc[i] = (c[i] + d) % n
                if nc[i] in c:
                    path = ['Move r%d by %+d onto r%d: COLLISION' % (i, d, c.index(nc[i]))]
                    u = s
                    while par[u]: path.append('%s   state %s' % (par[u][1], u)); u = par[u][0]
                    path.append('start %s' % (u,))
                    print('\n'.join(reversed(path))); sys.exit()
                q = list(p); q[i] = 0; t = (tuple(nc), tuple(q))
                if t not in par: par[t] = (s, 'Move r%d by %+d' % (i, d)); dq.append(t)
print('no collision')
