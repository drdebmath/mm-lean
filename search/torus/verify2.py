"""Check a rule table on all C x R tori, lo <= C,R <= hi, from a shape and from
its 90-degree rotation (the initial configuration may depend on the torus).
Prints a table: V = works from the shape, H = works from the rotated shape,
B = both, . = neither.  Usage: verify2.py 'shape' 'rules' lo hi"""
import sys, ast
from search import *
sh = ast.literal_eval(sys.argv[1]); rules = ast.literal_eval(sys.argv[2])
lo, hi = int(sys.argv[3]), int(sys.argv[4])
rot = [(-y, x, c) for x, y, c in sh]
print('    ' + ''.join('%3d' % R for R in range(lo, hi + 1)))
for C in range(lo, hi + 1):
    row = []
    for R in range(lo, hi + 1):
        T = Torus(C, R)
        a = check_explore(T, place(T, sh), rules)[0]
        b = check_explore(T, place(T, rot), rules)[0]
        row.append('B' if a and b else 'V' if a else 'H' if b else '.')
    print('%3d ' % C + ''.join('%3s' % x for x in row))
