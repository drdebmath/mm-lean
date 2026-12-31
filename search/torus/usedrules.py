"""List which rules of a table are used in the reachable graph from a shape on a torus."""
import sys, ast
from search import *
sh = ast.literal_eval(sys.argv[1]); rules = ast.literal_eval(sys.argv[2]); C, R = int(sys.argv[3]), int(sys.argv[4])
T = Torus(C, R); s0 = place(T, sh)
seen = {s0}; st = [s0]; used = {}
while st:
    s = st.pop()
    for v in T.views(s):
        used[CANON[v][0]] = used.get(CANON[v][0], 0) + 1
    for t in T.succ(s, rules):
        if t not in seen: seen.add(t); st.append(t)
print(len(seen), 'states')
for r in sorted(rules): print(r, rules[r], 'used' if r in used else 'UNUSED')
