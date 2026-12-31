"""Collect the 4678 meeting configurations enumerated by allsizes.py (authors' enumeration),
saving them to meetings.txt for the referee's own stepper."""
import sys; sys.path.insert(0, '..')
import allsizes as S
cfgs = []
def grab(sB, sA, d, budget):
    robB, _ = sB; robA, _ = sA
    fB = max(r for r, c, a in robB); fA = max(r for r, c, a in robA)
    DE = d + fB + fA
    pos = [r for r, c, a in robB] + [DE - r for r, c, a in robA]
    col = [c for r, c, a in robB] + [c for r, c, a in robA]
    alive = [a for r, c, a in robB] + [a for r, c, a in robA]
    cfgs.append((tuple(pos), tuple(col), tuple(alive), budget, DE, len(robB)))
S.meeting = grab
S.main()
with open('meetings.txt', 'w') as f:
    for c in cfgs: f.write(repr(c) + '\n')
print(len(cfgs))
