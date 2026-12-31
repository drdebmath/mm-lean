import sys, os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from vev import evaluate, lane_len
import numpy as np
K=5
D=0.05
l1 = [(0.0, 0), (1.0, 0), (0.0, 0), (D, 0)]
l2 = [(1.0, 0), (0.0, 0), (1.0, 0), (1-D, 0)]
r, ab, bs, out = evaluate(l1, l2, 0.0, K, nb=400, per_b=True)
print(r, ab)
for b, v in zip(bs, out):
    if b < 0.15 or abs(b-0.5) < 0.02 or b > 0.85:
        print(round(b, 6), round(v, 6))
