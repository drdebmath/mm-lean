"""Stage 0: cross-check the count-level oracle (oracle.py) against labelled checkers.

1. per start, SSYNC: oracle.classify vs mcstart (labelled, derived from ring-odd-async/mc.c);
   both flags (a) livelock and (b) early stop must agree on every start;
2. per table, towerless starts: mcstart vs the original mc.c (SSYNC and ASYNC);
3. ASYNC winning starts (mcstart) are a subset of the SSYNC ones;
4. W1/W2: replacing 'Y' (stay) by 'N' and asymmetric 'X' (either) by 'S' never loses a
   winning start (oracle); and 'X' tables agree with mcstart too (decision 3 on an asymmetric
   view).
usage: python stage0.py SEED NTAB
"""
import random, subprocess, sys, os, time, tempfile
from oracle import views, classify, node_rule, configs
HERE = os.path.dirname(os.path.abspath(__file__))
MC = os.path.join(HERE, '..', 'ring-odd-async', 'mc')
MCS = os.path.join(HERE, 'mcstart')
K = 4

def write_mc_table(T, n, path):
    with open(path, 'w') as f:
        f.write('%d\n' % n)
        for a in range(n):
            for b in range(a, n):
                for c in range(b, n):
                    for e in range(c, n):
                        cnt = [0] * n
                        for p in (a, b, c, e): cnt[p] += 1
                        ds = []
                        for p in (a, b, c, e):
                            r = node_rule(T, tuple(cnt), p, n)
                            if r is None: ds.append(0)
                            elif r[0] == 'either': ds.append(3)
                            elif r[0] == 'stay': raise ValueError('stay not encodable')
                            else: ds.append(1 if r[1] == (p + 1) % n else 2)
                        f.write('%d %d %d %d %d %d %d %d\n' % (a, b, c, e, *ds))

def run_mcstart(path, mode):
    out = subprocess.run([MCS, path, mode], capture_output=True, text=True)
    if out.returncode != 0: raise RuntimeError('mcstart: ' + out.stderr)
    res = {}
    for line in out.stdout.split('\n'):
        if not line: continue
        a, b, c, e, fa, fb = map(int, line.split())
        res[(a, b, c, e)] = (fa == 1, fb == 1)
    return res

def run_mc(path, mode):
    out = subprocess.run([MC, path, mode], capture_output=True, text=True).stdout
    live = 'liveness=ok' in out; expl = 'exploration=ok' in out
    return live, expl

def counts(pos, n):
    c = [0] * n
    for p in pos: c[p] += 1
    return tuple(c)

def rand_table(rng, vs, extra=False):
    T = {}
    for v in vs:
        if v[0] == v[2]: T[v] = rng.choice('NEY' if extra else 'NE')
        else: T[v] = rng.choice('NSBXY' if extra else 'NSB')
    return T

def main():
    seed = int(sys.argv[1]); ntab = int(sys.argv[2])
    rng = random.Random(seed); vs = views(K)
    tmp = tempfile.mkdtemp(prefix='stage0-', dir=os.environ.get('TMPDIR'))
    path = os.path.join(tmp, 't.txt')
    # tables: random, plus random tables that have a winning start on C_5 (found by scanning)
    tabs = [rand_table(rng, vs) for _ in range(ntab)]
    scan = 0; t0 = time.time()
    while sum(1 for _ in tabs) < ntab + 20 and scan < 6000:
        T = rand_table(rng, vs); scan += 1
        cl = classify(T, 5, K)
        if any(not a and not b for a, b in cl.values()): tabs.append(T)
    print('tables: %d random + %d with a C_5 winner (scanned %d)' % (ntab, len(tabs) - ntab, scan))
    stats = dict(starts=0, mism=0, mc_mism=0, async_not_subset=0, ssync_win=0, async_win=0,
                 a_only=0, b_only=0, both=0)
    for ti, T in enumerate(tabs):
        for n in (5, 6, 7, 8):
            cl = classify(T, n, K)
            write_mc_table(T, n, path)
            ms = run_mcstart(path, 'ssync')
            for pos, fl in ms.items():
                stats['starts'] += 1
                o = cl[counts(pos, n)]
                if o != fl:
                    stats['mism'] += 1
                    if stats['mism'] < 5: print('MISMATCH', T, n, pos, 'oracle', o, 'mcstart', fl)
                if not o[0] and not o[1]: stats['ssync_win'] += 1
                elif o[0] and o[1]: stats['both'] += 1
                elif o[0]: stats['a_only'] += 1
                else: stats['b_only'] += 1
            # towerless starts vs the original mc.c
            tl = [fl for pos, fl in ms.items() if len(set(pos)) == 4]
            live, expl = run_mc(path, 'ssync')
            if live != (not any(a for a, b in tl)) or expl != (not any(b for a, b in tl)):
                stats['mc_mism'] += 1; print('MC MISMATCH ssync', T, n, live, expl)
            if n <= 7 and (ti < 60 or ti >= ntab):
                ma = run_mcstart(path, 'async')
                tla = [fl for pos, fl in ma.items() if len(set(pos)) == 4]
                live, expl = run_mc(path, 'async')
                if live != (not any(a for a, b in tla)) or expl != (not any(b for a, b in tla)):
                    stats['mc_mism'] += 1; print('MC MISMATCH async', T, n, live, expl)
                for pos, fl in ma.items():
                    if fl == (False, False):
                        stats['async_win'] += 1
                        if ms[pos] != (False, False): stats['async_not_subset'] += 1
    print('per-start SSYNC comparison:', stats)
    # W1/W2 unit tests
    w = dict(tables=0, starts=0, lost=0, x_mism=0, x_tables=0)
    for _ in range(150):
        T = rand_table(rng, vs, extra=True)
        R = {v: ('N' if a == 'Y' else 'S' if a == 'X' else a) for v, a in T.items()}
        w['tables'] += 1
        for n in (5, 6, 7):
            c0 = classify(T, n, K); c1 = classify(R, n, K)
            for c in c0:
                w['starts'] += 1
                if c0[c] == (False, False) and c1[c] != (False, False): w['lost'] += 1
        T = {v: (rng.choice('NE') if v[0] == v[2] else rng.choice('NSBX')) for v in vs}
        if True:
            w['x_tables'] += 1
            for n in (5, 6):
                cl = classify(T, n, K); write_mc_table(T, n, path); ms = run_mcstart(path, 'ssync')
                for pos, fl in ms.items():
                    if cl[counts(pos, n)] != fl: w['x_mism'] += 1
    print('W1/W2 tests:', w)
    print('elapsed %.1fs' % (time.time() - t0))

if __name__ == '__main__':
    main()
