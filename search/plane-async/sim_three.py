# Event-level replay of SIM-for-Unfair (Nakai, Sudo, Wada 2021, Algorithm 1) wrapped around the
# library's three-colour rule (ThreeColourPhases.globalRule: colour supports include the robot
# itself), for three robots: 3 x 3 = 9 colours, a colour being (phase, a) with phase in S, M, E.
# Engine and schedulers: nakai_replay.py (looks see robots half-way; non-rigid cuts).
# Usage: python3 sim_three.py runs seed      (random schedulers)
#        python3 sim_three.py dfs depth       (bounded exhaustive search)
import sys, random
from collections import Counter
import nakai_replay as N
from nakai_replay import S, M, E
A, B, C = 0, 1, 2

def centre(pts):
    pts = list(pts); n = len(pts)
    return (sum(p[0] for p in pts)/n, sum(p[1] for p in pts)/n)

def grule(own, oc, allp):
    pts = lambda c: {p for p, cc in allp if cc == c}
    a, b, c = pts(A), pts(B), pts(C)
    if c: return (C, own) if oc == C else (oc, centre(c))
    if not b: return (B, own)
    if not a: return (A, centre(a | b | c))
    if oc == B: return (B, own)
    if oc == A: return (C, own) if own == centre(b) else (A, centre(b))
    return (oc, own)

def sim(own, oc, snap, tie=True):
    ph, a = oc
    phs = {c[0] for _, c in snap}
    if phs == {S}:
        na, d = grule(own, a, [(p, c[1]) for p, c in snap])
        return ((M, na), d) if (na, d) != (a, own) else (oc, own)
    if phs == {S, M}: return ((M, a), own)
    if phs in ({M}, {M, E}): return ((E, a), own)
    if phs in ({E}, {S, E}): return ((S, a), own)
    N.UNDEF['S,M,E'] += 1
    return (oc, own)

N.alg = sim   # the engine calls N.alg

def runs(R, seed):
    rng = random.Random(seed); res = Counter(); bad = []
    for st in N.starts(3, rng, R):
        for name, sc in N.SCHED.items():
            s = N.St(st, [(S, A)]*3); trace = []
            out = 'LONG'
            for t in range(20000):
                if N.quiescent(s): out = 'gathered' if N.gathered(s) else 'STUCK'; break
                if N.gathered(s) and all(ph[0] != 'moving' or ph[1] == s.pos[0] for ph in s.ph) and \
                        all(ph[0] != 'looked' or sim(ph[1], ph[2], ph[3])[1] == s.pos[0] for ph in s.ph):
                    out = 'gathered'; break
                ev = N.events(s)
                e = rng.choice(ev) if not sc else sc(s, ev, rng)
                N.apply(s, e, rng); trace.append(e)
            res[(name, out)] += 1
            if out != 'gathered' and len(bad) < 3: bad.append((st, out, s.pos, s.col, trace[-30:]))
    print(dict(res)); print('undefined', dict(N.UNDEF))
    for b in bad: print(b)

if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'dfs':
        import nakai_dfs as D
        D.alg = sim
        D.S = (S, A)
        depth = int(sys.argv[2])
        for st in D.STARTS3:
            st0 = (tuple(st), ((S, A),)*3, (('idle',),)*3)
            # reuse nakai_dfs.search with the SIM initial colour
            seen = {}; stack = [(st0, 0)]; found = None
            while stack and not found:
                x, dep = stack.pop()
                if seen.get(x, -1) >= depth - dep: continue
                seen[x] = depth - dep
                q = D.Q(x)
                if N.quiescent(q):
                    if not N.gathered(q): found = x
                    continue
                if dep == depth: continue
                for e, x2 in D.succ(x): stack.append((x2, dep + 1))
            print([tuple(map(str, p)) for p in st], 'states', len(seen), 'STUCK' if found else 'ok')
    else:
        runs(int(sys.argv[1]) if len(sys.argv) > 1 else 50, int(sys.argv[2]) if len(sys.argv) > 2 else 1)
