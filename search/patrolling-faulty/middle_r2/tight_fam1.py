import sys; sys.path.insert(0,"search/patrolling-faulty/middle_r2")
import numpy as np
from ev2 import evaluate
best=(9,None)
for h in [0.05,0.1,0.2,0.3,0.4,0.5,0.6]:
    P=2+4*h
    lane=[(0,0.0),(1,1.0),(h,1-h),(h,1.0),(1,0.0),(h,h),(h,0.0)]
    row=[]
    for mir in (True,False):
        for phi in np.linspace(0,P,9)[:-1]:
            m,b=evaluate(lane,lane,phi,mir,P,nb=301)
            row.append(round(m,3))
            if m<best[0]: best=(m,(h,mir,phi,b))
    print(h,row)
print(best)
