import sys, itertools, time
sys.path.insert(0, 'search/grid2')
g={}; exec(open('search/grid3/extend_strips.py').read().split('# 3 x 3:')[0], g)
simulate=g['simulate']; frozen=dict(g['frozen']); table=g['found'][1]; strip=g['found'][0]
used=set()
for m in range(3,31):
    st,info,u=simulate(strip, table, m, 2, 2); assert st=='OK'; used|=u
for v in used: frozen.setdefault(v, table[v])
print('frozen', len(frozen), '(37 big + strip-used)')
g['frozen'].clear(); g['frozen'].update(frozen)
cells=[(a,b) for a in range(3) for b in range(3)]
t0=time.time(); found=None; done_starts=[]
for pos in itertools.combinations_with_replacement(cells,3):
    for cols in itertools.product([0,1],repeat=3):
        init=[(p[0],p[1],c) for p,c in zip(pos,cols)]
        r=g["search"](init,[(3,3)],maxit=1500)
        if r[0]=='MAXIT' and time.time()-t0<480:
            r=g["search"](init,[(3,3)],maxit=12000)
        done_starts.append(r[0])
        if r[0]=='FOUND': found=(init,r[1]); break
    if found or time.time()-t0>560: break
print('3x3 two colours:', found[0] if found else None, f'{time.time()-t0:.0f}s')
if found:
    full=dict(frozen); full.update(found[1])
    BIG=[(0,0,1),(2,0,0),(3,0,1)]
    print('big', all(simulate(BIG, full, m, n, 2)[0]=='OK' for m in range(4,16) for n in range(3,16)),
          '| strips', all(simulate(strip, full, m, 2, 2)[0]=='OK' for m in range(3,31)), '| 3x3', simulate(found[0], full, 3, 3, 2)[0])
    print('new 3x3 views:', {v:a for v,a in found[1].items() if v not in frozen})
from collections import Counter; print('outcomes', Counter(done_starts))
