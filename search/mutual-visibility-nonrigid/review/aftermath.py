"""Referee: what happens after the collision of Section 4.1 (exact arithmetic).
After round 1, C and Q share the point X=(297/80,261/80); lights C=Vertex, Q=Off, A=B=Vertex.
Round 2: activate Q only.  Round 3: activate C, A, B.
Co-located robots: we try both semantics (a robot at my own point is / is not in my view);
the hull H is computed from the SET of visible positions, as in line 3 of Algorithm 1."""
from fractions import Fraction as F
import replay as R

X=(F(297,80),F(261,80)); A1=(F(23,4),F(9,4)); B1=(F(4),F(9,2))
pos=[X,A1,B1,X]; light=['V','V','V','O']   # C, A, B, Q

for sees_colocated in (True,False):
    def visible(pos,i):
        out=[i]
        for j in range(len(pos)):
            if j==i: continue
            if pos[j]==pos[i]:
                if sees_colocated: out.append(j)
                continue
            if not any(R.on_seg(pos[k],pos[i],pos[j]) and pos[k]!=pos[j] and pos[k]!=pos[i] for k in range(len(pos)) if k not in (i,j)):
                out.append(j)
        return out
    R.visible=visible
    lt=list(light)
    act,d,l=R.shrink(pos,lt,3,False,0); print('sees co-located =',sees_colocated,'| round 2, Q:',act,d,l); lt[3]=l
    for i,nm in ((0,'C'),(1,'A'),(2,'B')):
        act,d,l=R.shrink(pos,lt,i,False,0); print('   round 3,',nm,':',act,d,l)
