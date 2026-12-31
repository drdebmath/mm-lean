"""Print an execution of PAIRS (or PAIRS+ with --r4): python trace.py n robot t [--r4]"""
import sys
import sim
if '--r4' in sys.argv:
    sim.RULES[(('W',), 'G', ('G',), ('G', 'W'))] = ('G', -1)
args = [a for a in sys.argv[1:] if not a.startswith('--')]
n = int(args[0]); crash = None
if len(args) >= 3 and args[1] != '-':
    crash = (int(args[1]), int(args[2]))
pos = [0, 1, 2, 3]; col = ['G', 'W', 'W', 'G']; crashed = [False]*4; t = 0; vis = set(pos)
def show():
    s = []
    for i in range(n):
        here = [col[j] + ('*' if crashed[j] else '') for j in range(4) if pos[j] == i]
        s.append(''.join(sorted(here)) if here else ('.' if i in vis else ' '))
    print('%3d |%s|' % (t, ''.join('%-4s' % x for x in s)))
while True:
    if crash and crash[1] == t:
        crashed[crash[0]] = True
    occ = {}
    for j in range(4):
        occ.setdefault(pos[j], []).append(col[j])
    dec = [sim.decide(n, pos, col, occ, j) for j in range(4)]
    show()
    if not any(d[0] and not crashed[j] for j, d in enumerate(dec)) and (not crash or t >= crash[1]):
        print('frozen; enabled crashed robots:', [j for j, d in enumerate(dec) if d[0]], 'unvisited:', n - len(vis)); break
    for j in range(4):
        if not crashed[j]:
            pos[j] = (pos[j] + dec[j][2]) % n; vis.add(pos[j])
    t += 1
