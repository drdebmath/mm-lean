# Search crawl cycles for 5 robots: 5 single forward moves, each robot once; shapes as chain gap vectors h.
import itertools
def h_of(p): return tuple(p[i+1]-p[i]-1 for i in range(4))
def cls(h): return min(h, h[::-1])
def completion(h):
    c=cls(h)
    if c==(0,0,0,1): return True
    a=c[3]
    return a>=1 and c==(a-1,1,0,a)
want={(0,0,1,0),(0,0,1,1),(0,0,2,0)}
res=[]
for H in range(1,4):
  for h in itertools.product(range(4),repeat=4):
    if sum(h)!=H: continue
    p=[0]; 
    for x in h: p.append(p[-1]+x+1)
    for order in itertools.permutations(range(5)):
        q=list(p); shapes=[]; ok=True
        for i in order:
            shapes.append(h_of(q))
            if i<4 and q[i]+1==q[i+1]: ok=False;break
            q[i]+=1
        if not ok or h_of(q)!=h: continue
        cs=[cls(s) for s in shapes]
        if any(s==s[::-1] for s in shapes) or len(set(cs))<5: continue
        if any(completion(s) for s in shapes): continue
        if max(sum(s) for s in shapes)>3: continue
        res.append((shapes,order,bool(set(cs)&want)))
for r in res: print(r)
