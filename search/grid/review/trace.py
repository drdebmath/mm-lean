import sys
sys.path.insert(0,'.')
from indep_sim import *
def trace(table, init, m, n, T=200):
    conf=tuple(sorted(init))
    for t in range(T):
        M=multisets(conf)
        g=[['.']*n for _ in range(m)]
        for p,ms in M.items(): g[p[0]][p[1]]=''.join(ms)
        print(t, ' | '.join(' '.join(f'{x:>3}' for x in row) for row in g))
        new=[]; en=False
        for (r,c,col) in conf:
            o,rep=outcomes(M,(r,c),col,m,n,table)
            assert len(o)==1, o
            nc,e=o.pop(); new.append((r+e[0],c+e[1],nc))
            if (nc,e)!=(col,(0,0)): en=True
        if not en: print('terminal'); return
        conf=tuple(sorted(new))
trace(text_rule,[(0,0,'M'),(1,0,'A'),(2,0,'B')],int(sys.argv[1]),int(sys.argv[2]))
