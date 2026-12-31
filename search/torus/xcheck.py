"""Cross-check tsearch output with the Python engine: for every INIT line
followed by SOL lines, re-check each SOL rule table with search.check_explore
on the given tori.  Usage: xcheck.py LOG 'C,R' ['C,R' ...]  (env NCOL etc. as in the run)"""
import sys, ast
from search import *
log = open(sys.argv[1]).read().splitlines()
tori = [Torus(*map(int, a.split(','))) for a in sys.argv[2:]]
pending = []
nok = nbad = 0
for line in log:
    if line.startswith('SOL '):
        pending.append(ast.literal_eval(line[4:]))
    elif line.startswith('INIT '):
        nums = list(map(int, line[5:].split('|')[0].split()))
        sh = [tuple(nums[i:i + 3]) for i in (0, 3, 6)]
        for rules in pending:
            for T in tori:
                ok, why = check_explore(T, place(T, sh), rules)
                if ok: nok += 1
                else:
                    nbad += 1; print('MISMATCH', sh, T.C, T.R, why, rules)
        pending = []
print('python check: ok', nok, 'bad', nbad)
