import time
from common import *
def lane(h, g): return [(0.0,0),(1.0,0),(1-h,0),(1.0,0),(0.0,0),(g,0),(0.0,0),(1.0,0)]
t0=time.process_time()
for h in (0.25,0.7):
    l = lane(h,1-h); P = lane_len(l)
    r, ab = evaluate(l, l, P/2, 5, nb=400)
    print(h, P, r, ab)
alt=[(0.0,0.0),(1.0,0.0)]; mir=[(1.0,0.0),(0.0,0.0)]
print(evaluate(alt,mir,0.0,5,nb=400))
print('cpu', time.process_time()-t0)
