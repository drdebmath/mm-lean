"""Referee's own exploration of the 4678 meeting configurations (line, every crash schedule within
the remaining budget), with the referee's stepper.  Outcomes per configuration:
  ok      every run stops (no correct robot enabled) with the far gap visited, inside the window
  escape  some run has a correct robot leaving the window [-WIN, DE+WIN]
  bad     a cycle or an unvisited gap
For escapes we record the configuration at the moment of escape."""
import ast, itertools, collections
from refline import actions, show
WIN = 4
def explore(pos, col, alive, budget, DE, need_gap=True):
    k = len(pos); gap = frozenset(range(1, DE)) if need_gap else frozenset()
    good = set(); escapes = []; bad = []
    def rec(pos, col, alive, budget, vis, path):
        st = (pos, col, alive, budget, vis)
        if st in good: return
        acts = actions(pos, col)
        en = [i for i in range(k) if alive[i] and acts[i]]
        if not en:
            if not gap <= vis: bad.append(('unvisited', st))
            good.add(st); return
        if st in path: bad.append(('cycle', st)); return
        if any(alive[i] and (pos[i] < -WIN or pos[i] > DE + WIN) for i in range(k)):
            escapes.append((pos, col, alive, budget, vis)); good.add(st); return
        assert all(len(a) <= 1 for a in acts)
        path.add(st)
        alv = [i for i in range(k) if alive[i]]
        for m in range(budget + 1):
            for Sx in itertools.combinations(alv, m):
                for ph in itertools.product('ab', repeat=m):
                    ch = dict(zip(Sx, ph)); np_, nc_, na = list(pos), list(col), list(alive)
                    for i in alv:
                        if i in ch: na[i] = False
                        if not acts[i] or ch.get(i) == 'a': continue
                        c, dl = next(iter(acts[i])); nc_[i] = c
                        if ch.get(i) != 'b': np_[i] += dl
                    rec(tuple(np_), tuple(nc_), tuple(na), budget - m, vis | (frozenset(np_) & gap), path)
        path.discard(st); good.add(st)
    rec(tuple(pos), tuple(col), tuple(alive), budget, frozenset(pos) & gap, set())
    return escapes, bad

if __name__ == '__main__':
    stats = collections.Counter(); esc_all = []
    for line in open('meetings.txt'):
        pos, col, alive, budget, DE, nB = ast.literal_eval(line)
        esc, bad = explore(pos, col, alive, budget, DE)
        if bad: stats['bad'] += 1; print('BAD', pos, col, alive, budget, bad[0][0])
        elif esc: stats['escape'] += 1; esc_all.append(((pos, col, alive, budget, DE, nB), esc))
        else: stats['ok'] += 1
    print(stats)
    # classify escapes
    kinds = collections.Counter()
    with open('escapes.txt', 'w') as f:
        for cfg, esc in esc_all:
            for (p, c, a, b, v) in esc:
                DE = cfg[4]; k = len(p)
                movers = [i for i in range(k) if a[i] and (p[i] < -WIN + 2 or p[i] > DE + WIN - 2)]
                side = '+' if any(p[i] > DE for i in movers) else '-'
                unit = tuple(sorted((p[i] - min(p[j] for j in movers), c[i]) for i in movers))
                inside_live = [i for i in range(k) if a[i] and i not in movers]
                kinds[(side, unit, b, len(inside_live), k, len(v) == DE - 1)] += 1
                f.write(repr((cfg, (p, c, a, b))) + '\n')
    for kk, v in sorted(kinds.items()): print(kk, v)
