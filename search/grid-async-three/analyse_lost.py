"""Classify the phase-1 lost states: the gap between the robot groups (Manhattan distance between
the two closest groups when the robots are split into a pair/single by the largest gap)."""
import pickle, sys
from collections import Counter
f = sys.argv[1]
d = pickle.load(open(f, 'rb'))
def md(p, q): return abs(p[0]-q[0]) + abs(p[1]-q[1])
def sep(ps):
    # best split of {0,1,2} into a group and the rest, maximizing min cross distance
    best = 0
    for i in range(3):
        rest = [j for j in range(3) if j != i]
        best = max(best, min(md(ps[i], ps[j]) for j in rest))
    return best
c = Counter(); c2 = Counter()
for s in d['lose']:
    c[sep(s[0])] += 1
allst = [s for s in d['ST'] if s[1] == 'F' and s[2] == 'F'] if not d['plane'] else d['ST']
for s in d['ST']:
    if s not in d['lose']: c2[sep(s[0])] += 1
print('lost states by separation of the most isolated robot:', sorted(c.items()))
print('safe states by separation:', sorted(c2.items()))
