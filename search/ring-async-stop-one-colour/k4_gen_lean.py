"""Emit the decision trees of k4_lasso.py as Lean data for OneColourFour.lean.

Part A: C_5, the isolated robot moves (0(1)0 = E).   Part B: C_6, it does not (0(1)0 = N).
Usage: BD=2 python k4_gen_lean.py out.lean out.md   (about 4 CPU-seconds)
The markdown file lists the same trees, for the appendix of proof/ring-async-stop-k4-proof.md.
"""
import sys
import k4_lasso as K

def lean_step(st):
    return '[' + ', '.join('(%d, %d)' % p for p in st) + ']'

def lean_leaf(c, n):
    if c[0] == 'stop':
        _, s, path, end = c
        sts = [st for _, st in path] + [tuple((0, 0) for _ in range(n))]
        a = len(path)
    else:
        _, s, pre, walk = c
        sts = [st for _, st in pre] + [st for _, st in walk]
        a = len(pre)
    return '.leaf %d [%s]' % (a, ', '.join(lean_step(st) for st in sts))

def lean_tree(t, n, ind):
    pad = ' ' * ind
    if t[0] == 'leaf': return pad + '(' + lean_leaf(t[1], n) + ')'
    if t[0] == 'win': raise SystemExit('a winning leaf: %r' % (t[1],))
    _, v, sub = t
    l, o, r = v
    if l == r:
        return pad + '(.sym %d %d %d\n%s\n%s)' % (l, o, r, lean_tree(sub['N'], n, ind + 1), lean_tree(sub['E'], n, ind + 1))
    return pad + '(.asym %d %d %d\n%s\n%s\n%s)' % (l, o, r, lean_tree(sub['N'], n, ind + 1),
                                                lean_tree(sub['S'], n, ind + 1), lean_tree(sub['B'], n, ind + 1))

def count_leaves(t):
    if t[0] == 'leaf': return 1
    return sum(count_leaves(s) for s in t[2].values())

def unvisited(c, n):
    """nodes never occupied along a 'stop' leaf"""
    _, s, path, end = c
    seen = set(x for x in range(n) if s[x])
    for p, st in path:
        d = K.apply(p, st); seen |= set(x for x in range(n) if d[x])
    return sorted(set(range(n)) - seen)

def md_leaf(c, n):
    if c[0] == 'stop':
        _, s, path, end = c
        seq = [K.cs(s)] + ['[%s] %s' % (K.stepstr(st), K.cs(K.apply(p, st))) for p, st in path]
        return 'stop: %s (frozen; node%s %s never occupied)' % (' '.join(seq),
            's' if len(unvisited(c, n)) > 1 else '', ', '.join(map(str, unvisited(c, n))))
    _, s, pre, walk = c
    a = ' '.join([K.cs(s)] + ['[%s] %s' % (K.stepstr(st), K.cs(K.apply(p, st))) for p, st in pre])
    b = ' '.join(['[%s] %s' % (K.stepstr(st), K.cs(K.apply(p, st))) for p, st in walk])
    return 'loop: %s, then for ever %s' % (a, b)

def md_tree(t, n, ind, out):
    pad = '  ' * ind
    if t[0] == 'leaf': out.append(pad + '- ' + md_leaf(t[1], n)); return
    _, v, sub = t
    for val, st in sub.items():
        if st[0] == 'leaf':
            out.append(pad + '- `%d(%d)%d = %s`: ' % (v + (val,)) + md_leaf(st[1], n))
        else:
            out.append(pad + '- `%d(%d)%d = %s`:' % (v + (val,)))
            md_tree(st, n, ind + 1, out)

def part(n, P0, name, lean, md):
    shapes = sorted(set(K.shape(c) for c in K.configs(n)))
    out = []; tot = 0
    for s in shapes:
        sz, t = K.tree(dict(P0), s, n)
        k = count_leaves(t); tot += k
        out.append('  ([%s],\n%s)' % (', '.join(map(str, s)), lean_tree(t, n, 3)))
        md.append('\n**Start `%s`** (%d leaves)\n' % (K.cs(s), k))
        if t[0] == 'leaf': md.append('- ' + md_leaf(t[1], n))
        else: md_tree(t, n, 0, md)
    lean.append('/-- %d leaves -/' % tot)
    lean.append('def %s : List (Cnt × DTree) := [\n%s]\n' % (name, ',\n'.join(out)))
    return tot

if __name__ == '__main__':
    lean = []; md = []
    md.append('### Part A: `C_5`, `0(1)0 = E`'); a = part(5, {(0, 1, 0): 'E'}, 'shapes5', lean, md)
    md.append('\n### Part B: `C_6`, `0(1)0 = N`'); b = part(6, {(0, 1, 0): 'N'}, 'shapes6', lean, md)
    open(sys.argv[1], 'w').write('\n'.join(lean) + '\n')
    open(sys.argv[2], 'w').write('\n'.join(md) + '\n')
    print('leaves', a, b)
