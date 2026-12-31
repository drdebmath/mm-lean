import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from rev import Sched
alt = [(0.0, 0), (1.0, 0)]
for K in (5, 7):
    vals = [(round(p, 3), round(Sched(alt, alt, p).mu(K, 400), 4)) for p in np.linspace(0, 2, 21)]
    print('K', K, vals)
