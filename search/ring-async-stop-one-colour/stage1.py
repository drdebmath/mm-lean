"""Stage 1 (adv = ssync) and Stage 4 (adv = central | pernode): enumerate every stay-free table
for k = 4 and run the ring cascade n = 5..12, then 3, 4.  For each table record the first ring
with no winning start and the kind of failure on that ring:
  'b'  every start fails by an early stop,
  'a'  every start fails by a livelock,
  'ab' otherwise (each start fails by at least one; both kinds occur).
usage: python stage1.py ADV OUT.tsv [k]
Output lines: table-index  table-string  kill-ring  kind  #a-only  #b-only  #both
(table-string: one letter per canonical view, in the order of oracle.views(k)).
A survivor (no ring kills it) gets kill-ring 0.
"""
import sys, time, itertools
from oracle import views, classify

def main():
    adv = sys.argv[1]; out = sys.argv[2]; k = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    vs = views(k); doms = ['NE' if v[0] == v[2] else 'NSB' for v in vs]
    rings = list(range(k + 1, k + 9)) + list(range(3, k + 1))
    t0 = time.process_time(); hist = {}; surv = []
    with open(out, 'w') as f:
        f.write('# k=%d adv=%s views=%s rings=%s\n' % (k, adv, ' '.join('%d%d%d' % v for v in vs), rings))
        for i, vals in enumerate(itertools.product(*doms)):
            T = dict(zip(vs, vals)); kill = 0; kind = ''; na = nb = nab = 0
            for n in rings:
                cl = classify(T, n, k, adv)
                if all(a or b for a, b in cl.values()):
                    kill = n
                    na = sum(1 for a, b in cl.values() if a and not b)
                    nb = sum(1 for a, b in cl.values() if b and not a)
                    nab = sum(1 for a, b in cl.values() if a and b)
                    kind = 'b' if na == 0 else 'a' if nb == 0 else 'ab'
                    break
            if kill == 0: surv.append(''.join(vals)); kind = '-'
            hist[(kill, kind)] = hist.get((kill, kind), 0) + 1
            f.write('%d\t%s\t%d\t%s\t%d\t%d\t%d\n' % (i, ''.join(vals), kill, kind, na, nb, nab))
    dt = time.process_time() - t0
    print('k=%d adv=%s tables=%d cpu=%.1fs' % (k, adv, i + 1, dt))
    for key in sorted(hist): print('  kill-ring %2d kind %-2s : %d' % (key[0], key[1], hist[key]))
    print('survivors:', len(surv))
    for s in surv[:50]: print('  ', s)

if __name__ == '__main__':
    main()
