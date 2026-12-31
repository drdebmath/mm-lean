"""Tabulate tsearch logs in a directory: per torus, #init classes, #classes with
a solution, #classes with cap hits (a class with cap hits and no solution is
undecided).  Usage: table.py DIR"""
import sys, glob, re, os
rows = []
for f in sorted(glob.glob(os.path.join(sys.argv[1], 'pair_*.log'))):
    m = re.search(r'pair_(\d+)x(\d+)', f); C, R = int(m.group(1)), int(m.group(2))
    n = sol = und = 0; nodes = 0; done = False
    for line in open(f):
        if line.startswith('INIT'):
            n += 1
            s = int(re.search(r'sols (\d+)', line).group(1)); c = int(re.search(r'caphits (\d+)', line).group(1))
            nodes += int(re.search(r'nodes (\d+)', line).group(1))
            sol += s > 0; und += (s == 0 and c > 0)
        if line.startswith('# done'): done = True
    rows.append((C, R, n, sol, und, nodes, done))
print('torus   classes  with_sol  undecided  nodes        complete')
for C, R, n, sol, und, nodes, done in sorted(rows):
    print('%2dx%-2d   %5d   %5d     %5d     %11d   %s' % (C, R, n, sol, und, nodes, done))
