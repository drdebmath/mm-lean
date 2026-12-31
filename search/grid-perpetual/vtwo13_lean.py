"""Generates the Lean tables of V^two_13 (the pictures, in the order of the offsets) and checks
that the paper's pictures never conflict on a view that three robots without towers can
produce (at most two other robots, any wall pattern of a grid)."""
import itertools
import vtwo13 as V

OFFS = V.OFFS
CN = {'R': '.R', 'E': '.E', 'W': '.W', 'A': '.A', '*': '.X'}


def lean_pics():
    out = []
    for r in V.RULES:
        cells = ', '.join(CN[r['cells'][o]] for o in OFFS)
        out.append('  -- %s\n  ⟨[%s], .step %d⟩' % (r['name'], cells, r['move']))
    return 'def pics : List Pic := [\n' + ',\n'.join(out) + ']'


def inb(b, o):
    up, down, left, right = b
    return -up <= o[0] <= down and -left <= o[1] <= right


def views():
    for b in itertools.product(range(3), repeat=4):
        for k in range(3):
            for rob in itertools.combinations(range(12), k):
                v = {}
                for i, o in enumerate(OFFS):
                    v[o] = 'R' if i in rob else ('E' if inb(b, o) else 'W')
                yield b, rob, v


if __name__ == '__main__':
    print(lean_pics())
    bad = 0
    nv = 0
    for b, rob, v in views():
        nv += 1
        res = set()
        for r in V.RULES:
            for k in range(4):
                if V.matches(r, v, k):
                    res.add((r['move'] + k) % 4)
        if len(res) > 1:
            bad += 1
    print('-- views', nv, 'conflicts', bad)
