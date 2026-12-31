"""Stage 2 validation (part 1): the C oracle (dpll eval) against oracle.classify, per start,
on random full tables (and on tables with a winning start on C_{k+1}), k = 4, 5.
usage: python validate_c.py SEED NTAB"""
import random, subprocess, sys, os
from oracle import views, classify
HERE = os.path.dirname(os.path.abspath(__file__))
seed, ntab = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed)
tot = mism = wins = 0
for k, ns in ((4, (3, 4, 5, 6, 7, 8)), (5, (3, 4, 6, 7))):
    vs = views(k); tabs = []; scan = 0
    while len(tabs) < ntab:
        T = ''.join(rng.choice('NE' if v[0] == v[2] else 'NSB') for v in vs)
        scan += 1
        if len(tabs) < ntab // 2 or any(not a and not b for a, b in classify(dict(zip(vs, T)), k + 1, k).values()):
            tabs.append(T)
    for T in tabs:
        Td = dict(zip(vs, T))
        for n in ns:
            cl = classify(Td, n, k)
            out = subprocess.run([os.path.join(HERE, 'dpll'), 'eval', str(k), str(n), T], capture_output=True, text=True).stdout
            for line in out.strip().split('\n'):
                c, a, b = line.split(); c = tuple(int(ch) for ch in c); tot += 1
                if cl[c] != (a == '1', b == '1'):
                    mism += 1
                    if mism < 5: print('MISMATCH', k, n, T, c, cl[c], a, b)
                if cl[c] == (False, False): wins += 1
    print('k=%d tables=%d (scanned %d)' % (k, len(tabs), scan))
print('starts compared %d, mismatches %d, winning starts among them %d' % (tot, mism, wins))
