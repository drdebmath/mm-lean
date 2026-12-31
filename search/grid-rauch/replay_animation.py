"""Cross-validation: replay the authors' recorded runs (the `var data` object of the Zenodo
animation range-1_3-robots_3-colors.html, extracted to JSON) and check that every recorded
round-to-round transition is one of the successors our simulator allows.

Usage: python -I replay_animation.py range-1_3-robots_3-colors.html   (or an extracted DATA.json)
(download: https://zenodo.org/api/records/4640463/files/range-1_3-robots_3-colors.html/content)
"""
import sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vone33 as V

def js_object(text, var):
    i = text.index('var %s = ' % var)
    j = text.index('\n', i)
    return json.loads(text[i + len('var %s = ' % var):j].rstrip().rstrip(';'))


src = sys.argv[1]
if src.endswith('.html'):
    text = open(src).read()
    data = js_object(text, 'data')
    alg = js_object(text, 'algorithm')
    ours = [[list(v), [d, c]] for (_, _, v, d, c) in V.RULES_RAW]
    print('rules in the animation:', len(alg['rules']), '; identical to vone33.RULES_RAW (same order):',
          alg['rules'] == ours, '; visibility', alg['visibility_range'], 'chirality', alg['chirality'])
else:
    data = json.load(open(src))
table, conflicts = V.build_table(V.rules_from_raw(V.RULES_RAW))
assert not conflicts, conflicts
total = bad = 0
for name, run in data.items():
    rounds = run['rounds']
    g0 = rounds[0]
    walls = [(i, j) for i, row in enumerate(g0) for j, c in enumerate(row) if c == 'W']
    i0 = min(i for i, _ in walls); i1 = max(i for i, _ in walls)
    j0 = min(j for _, j in walls); j1 = max(j for _, j in walls)
    a, b = i1 - i0 - 1, j1 - j0 - 1

    def state(g):
        return tuple(sorted((i - i0 - 1, j - j0 - 1, c) for i, row in enumerate(g)
                            for j, c in enumerate(row) if c in 'LFX'))
    sts = [state(g) for g in rounds]
    nb = 0
    for t in range(len(sts) - 1):
        stats = V.new_stats()
        succ = V.successors(a, b, sts[t], table, stats)
        total += 1
        if sts[t + 1] not in succ:
            nb += 1; bad += 1
            if nb <= 3:
                print('  %s round %d: recorded %s not among %d successors of %s'
                      % (name, t, V.fmt_state(sts[t + 1]), len(succ), V.fmt_state(sts[t])))
    print('%-12s grid %dx%d rounds %d start %s mismatches %d' % (name, a, b, len(sts) - 1,
                                                                 V.fmt_state(sts[0]), nb))
print('transitions checked:', total, 'mismatches:', bad)
