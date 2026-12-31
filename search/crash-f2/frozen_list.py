import allsizes as S
starts = S.start_phase()
fz = {}
for pos, col, alive, used in starts:
    A=[0,1];B=[2,3,4]
    posA=[pos[i] for i in A]; posB=[pos[i] for i in B]
    backB=max(min(posB),max(posA)+2); backAj=min(max(posA),min(posB)-2)
    EB=max(max(posB),2); EA=min(min(posA),-2)
    sB=S.normalise(posB,[col[i] for i in B],[alive[i] for i in B],EB,backB)
    sA=S.normalise([-p for p in posA],[col[i] for i in A],[alive[i] for i in A],-EA,-backAj)
    for nm,s0 in (('B',sB),('A',sA)):
        R,fate=S.explore_team(s0,2-used)
        for st,u in R:
            if fate[st]!='moving':
                fz.setdefault((nm,fate[st]),set()).add(st[0])
for k,v in fz.items():
    print(k,len(v))
    for x in sorted(v)[:40]: print('   ',x)
