"""Print the crash-free joint line run of one meeting configuration (debug helper)."""
import sys, ast
from allsizes import step_views, apply
def run(robB, robA, d, rounds=12):
    fB = max(r for r, c, a in robB); fA = max(r for r, c, a in robA)
    DE = d + fB + fA
    pos = tuple([r for r, c, a in robB] + [DE - r for r, c, a in robA])
    col = tuple([c for r, c, a in robB] + [c for r, c, a in robA])
    alive = tuple([a for r, c, a in robB] + [a for r, c, a in robA])
    lab = 'B' * len(robB) + 'A' * len(robA)
    for t in range(rounds):
        lo, hi = -3, DE + 8
        cells = {p: [] for p in range(lo, hi)}
        for i, (p, c, a) in enumerate(zip(pos, col, alive)):
            cells.setdefault(p, []).append(lab[i] + str(c) + ('' if a else '*'))
        print(t, ' '.join(','.join(cells[p]) or '.' for p in sorted(cells)))
        acts = step_views(pos, col)
        pos, col, alive = apply(pos, col, alive, acts, ())
if __name__ == '__main__':
    run(ast.literal_eval(sys.argv[1]), ast.literal_eval(sys.argv[2]), int(sys.argv[3]))
