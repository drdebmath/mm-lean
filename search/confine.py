"""On the infinite line Z: for each algorithm and each initial configuration (gaps up to 2C+2),
is there a fair SSYNC execution in which every robot stays within distance C of its start?"""
import itertools, sys
from ring3 import ALGOS, sccs

def view_moves(alg, pos, r):
    x = pos[r]; cnt = lambda y: sum(1 for p in pos if p == y)
    o, l, rt = cnt(x), cnt(x-1), cnt(x+1)
    a, b = min(l, rt), max(l, rt); d = alg[(o, a, b)]
    if d == 'S': return [x]
    if l == rt: return [x-1, x+1]
    if d == 'A': return [x-1] if l == a else [x+1]
    return [x-1] if l == b else [x+1]

def confined(alg, init, C, seq):
    ok = lambda s: all(abs(s[i]-init[i]) <= C for i in range(3))
    seen = {init}; st = [init]; G = {}; EN = {}
    while st:
        s = st.pop(); opts = [view_moves(alg, s, r) for r in range(3)]
        en = [r for r in range(3) if opts[r] != [s[r]]]; EN[s] = en; out = []
        sets = [(r,) for r in en] if seq else [S for m in range(1, len(en)+1) for S in itertools.combinations(en, m)]
        for S in sets:
            for ds in itertools.product(*[opts[r] for r in S]):
                t = list(s)
                for r, d in zip(S, ds): t[r] = d
                t = tuple(t)
                if ok(t):
                    out.append((frozenset(S), t))
                    if t not in seen: seen.add(t); st.append(t)
        G[s] = out
    for comp in sccs(list(seen), lambda s: [t for _, t in G[s]]):
        cs = set(comp); okr = set()
        for s in comp:
            okr |= {r for r in range(3) if r not in EN[s]}
            for S, t in G[s]:
                if t in cs: okr |= S
        if okr == {0, 1, 2}: return True
    return False

if __name__ == '__main__':
  C = int(sys.argv[1]); seq = len(sys.argv) > 2
  G = 2*C + 2
  inits = [(0, g1, g1+g2) for g1 in range(G+1) for g2 in range(G+1)]
  bad = []
  for i, alg in enumerate(ALGOS):
      for init in inits:
          if not confined(alg, init, C, seq): bad.append((i, init))
  print('C', C, 'seq' if seq else 'ssync', 'algorithms x starts not confined:', len(bad), 'distinct algs', len({b[0] for b in bad}))
  for b in bad[:10]: print(b, {''.join(map(str,k)):v for k,v in ALGOS[b[0]].items()})
