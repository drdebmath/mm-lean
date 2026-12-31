"""Explicit full-ASYNC execution of FSVY16 Algorithm 5 (delta = 1, rigid) that never reaches
rendezvous when 'terminate' cannot be a permanent halt (FCOM robots cannot remember it).
Replayed with exact arithmetic; independent of the authors' code."""
from fractions import Fraction as F
from alg5_check import alg5
pos = {'r': F(0), 's': F(3, 2)}; col = {'r': 'Start', 's': 'Start'}
pend = {}
def look(x):
    y = 's' if x == 'r' else 'r'; rel = pos[y] - pos[x]; d = abs(rel)
    c, lam = alg5(col[y], d); pend[x] = (c, pos[x] + lam * rel)
    print(f'LOOK  {x}: sees {col[y]:5s} at d={d}  -> light {c}, dest {pend[x][1]}')
def write(x):
    col[x] = pend[x][0]; print(f'WRITE {x}: light {col[x]}')
def move(x):
    pos[x] = pend[x][1]; del pend[x]; print(f'MOVE  {x}: now at {pos[x]}')
def show(): print('   state:', pos, col)
look('r'); write('r'); move('r'); show()            # r: Start seen at 3/2 in (1,2] -> Ready, stay
look('s'); write('s'); show()                       # s: Ready seen at 3/2 -> Come, dest midpoint 3/4; move delayed
look('r'); write('r'); move('r'); show()            # r: Come seen at 3/2 -> Ready, dest s's position 3/2
look('r')                                           # r: Come seen at d=0 -> Come ("terminate" = stay)
move('s'); write('r'); move('r'); show()            # s finishes its delayed move to 3/4
start = (dict(pos), dict(col))
for rnd in range(3):                                # FSYNC suffix: both activated together
    look('r'); look('s'); write('r'); write('s'); move('r'); move('s'); show()
    look('r'); look('s'); write('r'); write('s'); move('r'); move('s'); show()
print('back to', start, '(up to swapping the robots): fair, never meets')
