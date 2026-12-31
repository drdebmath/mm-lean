"""Check that the rule sequence of the referee's implementation has the column-by-column form claimed in the
report's induction, for all 3 <= m, n <= H:
  column 0 : B1 (C1 A1 B1)^(m-3) R1 R2 B1 (C1 A1 B1)^(m-3)            (down from row 1, up to row 1, below the marker)
  0 -> 1   : H1 ... H8
  column x : (C1 A1 B1)^(m-2) R1 R2 B1 (C1 A1 B1)^(m-2)              (x = 1..n-1, full column)
  x -> x+1 : G1 ... G9                                                 (x = 1..n-2)
and that the run then stops.  Also runs a few large grids.  usage: python pattern.py H"""
import sys, indep4 as I
def rules(m, n):
    conf = I.INIT; seq = []
    while True:
        occ = I.occupancy(conf)
        en = [(i, o) for i in range(4) for o in [I.options(conf, i, m, n, occ)] if o]
        if not en: return seq, conf
        assert len(en) == 1 and len({(a, b) for _, a, b in en[0][1]}) == 1
        i, o = en[0]; name, nc, wm = next(iter(o)); seq.append(name); conf = I.step(conf, i, nc, wm)
def expected(m, n):
    cyc = lambda k: ['C1', 'A1', 'B1'] * k
    s = ['B1'] + cyc(m - 3) + ['R1', 'R2', 'B1'] + cyc(m - 3) + ['H%d' % j for j in range(1, 9)]
    for x in range(1, n):
        s += cyc(m - 2) + ['R1', 'R2', 'B1'] + cyc(m - 2)
        if x < n - 1: s += ['G%d' % j for j in range(1, 10)]
    return s
H = int(sys.argv[1]); bad = 0
for m in range(3, H + 1):
    for n in range(3, H + 1):
        s, _ = rules(m, n)
        if s != expected(m, n): bad += 1; print('mismatch', m, n)
print('pattern check grids', (H - 2) ** 2, 'mismatches', bad)
for m, n in [(3, 60), (60, 3), (31, 47)]:
    st = I.seq(m, n); print(m, n, st[0], st[1])
