import numpy as np, sys
# lane = list of (dt, x) waypoints relative: path starts at x0 at time 0; each step moves to x in time dt (dt>=|dx|)
def expand(lane, shift, mirror, P, reps):
    pts=[]; t=0.0; x=lane[0][1]
    pts.append((0.0,x))
    for dt,xn in lane[1:]:
        t+=dt; pts.append((t,xn))
    assert abs(t-P)<1e-9, (t,P)
    out=[]
    for r in range(-2,reps):
        for (tt,xx) in pts[:-1] if r<reps-1 else pts:
            out.append((tt+r*P+shift, 1-xx if mirror else xx))
    return out
def segs_visits(path,b,lane_id):
    # returns list of (time, segid)
    res=[]; sid=0
    for i in range(len(path)-1):
        (t0,x0),(t1,x1)=path[i],path[i+1]
        if x0 in (0.0,1.0) and i>0: sid+=1
        if x0!=x1:
            if min(x0,x1)<=b<=max(x0,x1):
                res.append((t0+(b-x0)/(x1-x0)*(t1-t0),(lane_id,sid)))
        elif x0==b:
            res.append((t0,(lane_id,sid))); res.append((t1,(lane_id,sid)))
    return res
def mu_b(paths,b,K,P,tlo,thi):
    vis=[]
    for li,p in enumerate(paths): vis+=segs_visits(p,b,li)
    vis.sort()
    times=np.array([v[0] for v in vis])
    worst=0
    for (v,s) in vis:
        if not (tlo<=v<thi): continue
        seen=set(); 
        k=np.searchsorted(times, v+1e-12)
        while k<len(vis) and len(seen)<K:
            seen.add(vis[k][1]); k+=1
        if len(seen)<K: return 1e9
        worst=max(worst, vis[k-1][0]-v)
    return worst
def evaluate(l1,l2,shift,mirror2,P,K=3,nb=2001):
    reps=8
    p1=expand(l1,0.0,False,P,reps); p2=expand(l2,shift,mirror2,P,reps)
    bs=np.linspace(0,1,nb)[1:-1]
    best=0;arg=None
    for b in bs:
        m=mu_b([p1,p2],b,K,P,2*P,3*P)
        if m>best: best,arg=m,b
    return best,arg
if __name__=="__main__":
    h=float(sys.argv[1]); phi=float(sys.argv[2])
    P=2+4*h
    lane=[(0,0.0),(1,1.0),(h,1-h),(h,1.0),(1,0.0),(h,h),(h,0.0)]
    print(evaluate(lane,lane,phi,True,P))
