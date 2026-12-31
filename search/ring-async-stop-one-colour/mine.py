"""Stage 4 mining (cheap): the k = 4 tables that survive C_5 under SSYNC. Which views are forced,
and what do their winning starts on C_5 look like (up to rotation and reflection)?"""
from collections import Counter
from oracle import views, winning_starts
vs = views(4)
S = [l.split('\t')[1] for l in open('logs/stage1_k4_ssync.tsv') if not l.startswith('#') and l.split('\t')[2] == '6']
print('C_5 survivors:', len(S))
for i, v in enumerate(vs):
    c = Counter(t[i] for t in S); print('  view %s: %s' % (v, dict(c)))
def canon(c):
    n = len(c); forms = []
    for r in range(n):
        d = c[r:] + c[:r]; forms += [d, d[::-1]]
    return min(forms)
shapes = Counter()
for t in S:
    W = winning_starts(dict(zip(vs, t)), 5, 4)
    shapes[tuple(sorted(set(canon(w) for w in W)))] += 1
for sh, m in shapes.most_common(12): print('  %4d tables, winning C_5 starts (up to symmetry): %s' % (m, sh))
for adv in ('central', 'pernode'):
    T = set(l.split('\t')[1] for l in open('logs/stage4_k4_%s.tsv' % adv) if not l.startswith('#') and l.split('\t')[2] == '6')
    print('%s: %d survive C_5; overlap with SSYNC C_5 survivors: %d' % (adv, len(T), len(T & set(S))))
