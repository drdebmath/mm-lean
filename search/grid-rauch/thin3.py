"""THIN2: one rule set for every grid with min(a,b) <= 2: a leader L and a tower of two F's
(cell code 'TLL').  Centre codes: own colour if alone, 'TLL' for the tower {F,F} (the robot
reads only the multiset, not its own colour), 'M' for any other tower.
Rules (centre; up, left, down, right) -> move, colour:
  R1b L; W,TFF,.,.  -> right, L      R1c L; W,TFF,W,.  -> right, L
  R2  L; W,TFF,.,W  -> down, L       R3  L; W,TFF,W,W  -> left, L
  R4  TFF; s1,L,s2,s3 (s in {W,.}) -> left, F
No rule: stay; colour = own if alone, F for TFF, L for M."""
import sys, itertools, collections
sys.path.insert(0, 'search/grid-rauch')
import vone33 as V
UP, LEFT, DOWN, RIGHT = V.UP, V.LEFT, V.DOWN, V.RIGHT
DIRS = V.DIRS
def mk(name, centre, cells, moves, col):
    r = V.Rule.__new__(V.Rule); r.name=name; r.fig=''; r.colour=col; r.centre=centre
    r.cells=dict(zip(DIRS, cells)); r.moves=[V.CODE[c] for c in moves]; return r
rules = [mk('R1b','F',('W','TLL','.','.'),[4],'F'), mk('R1c','F',('W','TLL','W','.'),[4],'F'),
         mk('R2','F',('W','TLL','.','W'),[3],'F'), mk('R3','F',('W','TLL','W','W'),[2],'F')]
for s1,s2,s3 in itertools.product('W.', repeat=3):
    rules.append(mk('R4','TLL',(s1,'F',s2,s3),[2],'L'))
table, conf = V.build_table(rules)
assert not conf, conf
def cell(a,b,occ,p):
    if not (0<=p[0]<a and 0<=p[1]<b): return 'W'
    cs = occ.get(p)
    if not cs: return '.'
    if len(cs)==1: return cs[0]
    return 'TLL' if sorted(cs)==['L','L'] else 'M'
def succ(a,b,state):
    occ=collections.defaultdict(list)
    for (x,y,c) in state: occ[(x,y)].append(c)
    opts=[]
    for (x,y,c) in state:
        cen = cell(a,b,occ,(x,y))
        key = tuple(cell(a,b,occ,(x+d[0],y+d[1])) for d in DIRS)
        ent = table.get((cen,key))
        if ent is None:
            keep = cen if cen in 'LFX' else 'L'
            opts.append([(x,y,keep)]); continue
        mv, nc, _ = ent
        o=[]
        for m in mv:
            q=(x+m[0],y+m[1]); assert 0<=q[0]<a and 0<=q[1]<b, ('wall move',a,b,state)
            o.append((q[0],q[1],nc))
        opts.append(o)
    return {tuple(sorted(c)) for c in itertools.product(*opts)}
def start(a,b):
    if a==1 and b==1: s=[(0,0,'L'),(0,0,'L'),(0,0,'F')]
    elif b>=2: s=[(0,0,'L'),(0,0,'L'),(0,1,'F')]
    else: s=[(0,0,'L'),(0,0,'L'),(1,0,'F')]
    return tuple(sorted(s))
bad=0
for small in (1,2):
    for n in range(1,65):
        for (a,b) in ((small,n),(n,small)):
            g={}; todo=[start(a,b)]
            while todo:
                s=todo.pop()
                if s in g: continue
                g[s]=succ(a,b,s); todo.extend(g[s])
            fails,rec=V.perpetual_check(a,b,g)
            branch=max(len(v) for v in g.values())
            if fails: bad+=1; print('FAIL',a,b,fails[:3])
            if n<=4 or n==64: print(a,b,'states',len(g),'rec',len(rec),'maxbranch',branch,'OK' if not fails else 'FAIL')
print('bad',bad)
