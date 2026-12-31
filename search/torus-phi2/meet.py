"""For each rigidly travelling triple (triples.py) and each row offset of a
frozen landmark, preset the travel rules and the empty view (Idle) and let t4
synthesise the meeting rules on several tori jointly."""
from common import *
from triples import shapes
import subprocess, sys, os
tori = sys.argv[1] if len(sys.argv) > 1 else "9 9,10 10,11 13"
cpu = int(sys.argv[2]) if len(sys.argv) > 2 else 20
args = []
for t in tori.split(','):
    args += ['-t'] + t.split()
for S in shapes(3):
    pre = open('pre.txt', 'w')
    for p in S:
        pre.write('%d E\n' % view(set(S), p))
    pre.close()
    for dy in range(-3, 6):
        L = (-4, dy)
        line = ' '.join('%d %d' % p for p in list(S) + [L])
        cmd = 'ulimit -t %d; ./t4 -idle0 -cap 30000 -preset pre.txt %s' % (cpu, ' '.join(args))
        r = subprocess.run(['bash', '-c', cmd], input=line + '\n', capture_output=True, text=True)
        res = [l for l in r.stdout.splitlines() if l.startswith('INIT') or 'PRESET' in l]
        print(S, L, res[0] if res else 'TIMEOUT', flush=True)
        if 'sols 1' in r.stdout:
            open('sol_%s_%d.txt' % ('_'.join('%d%d' % p for p in S), dy), 'w').write(r.stdout)
