"""Hand-design helper: run team B (caterpillar) alone on the line with one crash (every robot,
time, phase); print the first view that has no rule, with the configuration."""
import sys
from team_search import view, Need
from rules import TABLE, B_INIT, NAMES
IMPLICIT = {}

def show(pos, col, alive):
    m = min(pos)
    cells = {}
    for i, (p, c, a) in enumerate(zip(pos, col, alive)):
        cells.setdefault(p, []).append('bmf'[i] + str(c) + ('' if a else '*'))
    return ' '.join('[%d:%s]' % (p - m, ','.join(cells[p])) if p in cells else '[%d:.]' % (p - m)
                    for p in range(m, max(pos) + 1))

def run(crash, maxr=30, verbose=False, crash2=None):
    pos, col = list(B_INIT[0]), list(B_INIT[1]); alive = [True] * 3
    for t in range(maxr):
        cbs = []
        for cr in (crash, crash2):
            if cr is None: continue
            r, tc, ph = cr
            if t == tc and ph == 'a': alive[r] = False
            if t == tc and ph == 'b': cbs.append(r)
        if verbose: print(t, show(pos, col, alive))
        newpos = list(pos); newcol = list(col)
        for i in range(3):
            if not alive[i]: continue
            key, o = view(pos, col, i)
            if key not in TABLE:
                if key not in NAMES:
                    IMPLICIT.setdefault(key, (crash, t, show(pos, col, alive), 'bmf'[i]))
                continue
            nc, mv = TABLE[key]
            if key[2] == key[3] and mv != 0: return ('SYMMOVE', key, t)
            newcol[i] = nc
            if i in cbs: continue
            newpos[i] = pos[i] + (0 if mv == 0 else (-o if mv == 'A' else o))
        pos, col = newpos, newcol
        for r in cbs: alive[r] = False
    return ('END', show(pos, col, alive))

if __name__ == '__main__':
    if len(sys.argv) > 1:
        r, tc, ph = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
        print(run((r, tc, ph), int(sys.argv[4]) if len(sys.argv) > 4 else 20, True))
    else:
        print('fault-free', run((0, 999, 'a'), 9))
        for tc in range(3):
            for r in range(3):
                for ph in 'ab':
                    res = run((r, tc, ph))
                    print((r, tc, ph), res if res[0] != 'END' else res[1][:90])
        print('implicit no-op views (no rule):')
        for k, v in IMPLICIT.items(): print('  ', k, v)
