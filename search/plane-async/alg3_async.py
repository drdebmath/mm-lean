# Event-level ASYNC run of Flocchini et al.'s Algorithm 3 (FCOM, class L), rigid moves, identity frames.
from fractions import Fraction as Fr
A,B,C=0,1,2
def nxt(c): return {A:B,B:C,C:A}[c]
def dest(own,oth,c): return (own+oth)/2 if c==A else (own if c==B else oth)
pos=[Fr(0),Fr(1)]; col=[A,A]; ph=[('idle',),('idle',)]
def ev(e,i):
    j=1-i
    if e=='look' and ph[i][0]=='idle': ph[i]=('looked',pos[i],pos[j],col[j])   # FCOM: sees the other's colour only
    elif e=='compute' and ph[i][0]=='looked':
        _,own,oth,c=ph[i]; col[i]=nxt(c); ph[i]=('moving',dest(own,oth,c))
    elif e=='arrive' and ph[i][0]=='moving': pos[i]=ph[i][1]; ph[i]=('idle',)
    else: raise Exception('event not enabled')
period=[('look',0),('look',1),('compute',0),('arrive',0),('look',0),('compute',0),('arrive',0),('compute',1),('arrive',1),
        ('look',0),('look',1),('compute',0),('arrive',0),('compute',1),('arrive',1),
        ('look',0),('look',1),('compute',0),('compute',1),('arrive',0),('arrive',1)]
for m in range(6):
    for e,i in period: ev(e,i)
    print(m, [str(p) for p in pos], col, pos[1]-pos[0])
