"""Core model: FSYNC, phi=1, no chirality, luminous robots on a grid (Nagahama-Ooshita-Inoue model).
A configuration is a sorted tuple of (r, c, colour). View of a robot = (own colour, M(self), M(N), M(E), M(S), M(W))
with M = sorted tuple of colours, or None if node outside the grid. The robot gets the view up to the 8
symmetries of the square; the adversary picks the frame when the view is symmetric."""
OFF = [(0,0),(-1,0),(0,1),(1,0),(0,-1)]  # self, N, E, S, W (dir index 0 = stay)
def _transforms():
    res=[]
    for rot in range(4):
        for refl in (False,True):
            def g(d,rot=rot,refl=refl):
                r,c=d
                if refl: c=-c
                for _ in range(rot): r,c=c,-r
                return (r,c)
            res.append(g)
    return res
G = _transforms()
INF = None  # unbounded grid

def occ(conf):
    m={}
    for r,c,k in conf: m.setdefault((r,c),[]).append(k)
    return {p:tuple(sorted(v)) for p,v in m.items()}

def raw_view(M, p, own, g, dims):
    out=[own]
    for d in OFF:
        e=g(d); q=(p[0]+e[0],p[1]+e[1])
        if dims is not None and not (0<=q[0]<dims[0] and 0<=q[1]<dims[1]): out.append(None)
        else: out.append(M.get(q,()))
    return tuple(out)

def key(v):  # total order with None
    return tuple(('~',) if x is None else (x if isinstance(x,tuple) else (x,)) for x in v)

def canon(M,p,own,dims):
    vs=[(key(raw_view(M,p,own,g,dims)),i) for i,g in enumerate(G)]
    best=min(v for v,_ in vs)
    frames=[G[i] for v,i in vs if v==best]
    return best, frames

def allowed_dirs(frames):
    """canonical dir indices whose real move is the same in every minimizing frame"""
    ok=[]
    for di,d in enumerate(OFF):
        if len({f(d) for f in frames})==1: ok.append(di)
    return ok
