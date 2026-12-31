import sys; sys.path.insert(0,"search/patrolling-faulty/middle_r2")
import numpy as np
from ev2 import evaluate
for h,g in [(0.5,0.5),(0.6,0.4),(0.7,0.3),(0.6,0.5),(0.55,0.45)]:
    P=2+2*h+2*g
    lane=[(0,0.0),(1,1.0),(h,1-h),(h,1.0),(1,0.0),(g,g),(g,0.0)]
    res=[]
    for mir in (True,False):
        for phi in np.linspace(0,P,13)[:-1]:
            m,b=evaluate(lane,lane,phi,mir,P,nb=201)
            res.append((round(m,3),mir,round(phi,3),round(b,3)))
    res.sort()
    print(h,g,res[:3])
