"""Referee side check: the LITERAL reading of line 19 ('r is closer to b than u', Euclidean)
breaks Shrink already in RIGID SSYNC when the triangle (p, a, b) is obtuse at b.
One activation of p, rigid move, makes p land exactly on another robot.
With the intended reading (closest to v = gamma*b along the level-gamma line) it does not."""
from fractions import Fraction as F
from replay import shrink, add, mul, sub, mid, d2

p,a,b=(F(0),F(0)),(F(10),F(0)),(F(4),F(4))
g=F(1,4); ga,gb=mul(g,a),mul(g,b)          # level-1/4 segment from (5/2,0) to (1,1)
pt=lambda t: add(gb,mul(t,sub(ga,gb)))
u1=pt(F(6,13))                               # foot of the perpendicular from b: closest to b
w=mid(u1,gb)                                 # exactly where p will go
pos=[p,a,b,u1,w]; light=['O']*5
for tie in ('euclid','alongv'):
    for m in (False,True):
        act,d,_=shrink(pos,light,0,m,0,tie)
        print(tie,'mirror',m,'p ->',d,' lands on w:',d==w, ' lands on u1:', d==u1)
print('|u1-b|^2',d2(u1,b),' |w-b|^2',d2(w,b))
