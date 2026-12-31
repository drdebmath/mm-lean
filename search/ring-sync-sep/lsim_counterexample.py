"""Check the counterexample to the local version of Das et al.'s synchronizer Sim.

Ring of N nodes, visibility phi = 1.  Simulated SSYNC algorithm P (colours A, A2, B, C):
  B alone on its node, a neighbouring node holds exactly {C}  -> move toward that node
  C alone on its node, a neighbouring node holds exactly {B}  -> move toward that node
  A alone on its node, both neighbouring nodes empty          -> become A2, stay
  otherwise: null.
Start: A at 0, B at 1, C at 2.

Part 1: exhaustive SSYNC reachability (every non-empty subset of robots per round;
        null activations change nothing, so only enabled robots matter).
Part 2: an explicit ASYNC execution of LSim(P), the local version of Sim, which
        reaches the simulated configuration A2@0, C@1, B@2.
"""
import itertools

N = 9

def nodes_of(conf):
    occ = {}
    for i, (p, c) in enumerate(conf):
        occ.setdefault(p, []).append(i)
    return occ

def P(conf, i):
    """Return (new colour, new position) of robot i under P, or None if disabled."""
    occ = nodes_of(conf)
    p, c = conf[i]
    if len(occ[p]) != 1:
        return None
    def content(q):
        return sorted(conf[j][1] for j in occ.get(q % N, []))
    L, R = content(p - 1), content(p + 1)
    if c in ('B', 'C'):
        want = ['C'] if c == 'B' else ['B']
        targets = [d for d, side in ((-1, L), (+1, R)) if side == want]
        if len(targets) == 1:
            return (c, (p + targets[0]) % N)
        if len(targets) == 2:
            raise ValueError('symmetric view not expected')
        return None
    if c == 'A' and L == [] and R == []:
        return ('A2', p)
    return None

def canon(conf):
    return tuple(conf)

def ssync_reachable(start):
    seen = {canon(start)}
    stack = [start]
    while stack:
        conf = stack.pop()
        enabled = [i for i in range(len(conf)) if P(conf, i) is not None]
        for r in range(1, len(enabled) + 1):
            for S in itertools.combinations(enabled, r):
                new = list(conf)
                for i in S:
                    col, pos = P(conf, i)
                    new[i] = (pos, col)
                new = tuple(new)
                if new not in seen:
                    seen.add(new)
                    stack.append(new)
    return seen

start = ((0, 'A'), (1, 'B'), (2, 'C'))
reach = ssync_reachable(start)
def as_multiset(conf):
    return tuple(sorted((p, c) for p, c in conf))
reach_ms = {as_multiset(c) for c in reach}
target = as_multiset(((0, 'A2'), (2, 'B'), (1, 'C')))
print('SSYNC-reachable simulated configurations:')
for c in sorted(reach_ms):
    print('  ', c)
print('target', target, 'reachable in SSYNC?', target in reach_ms)

# ---------------- Part 2: LSim in ASYNC -----------------
# real state of robot: [pos, sigma, status]; pending: robot -> decision taken at Look
robots = {'e': [0, 'A', 'T'], 'f': [1, 'B', 'T'], 'g': [2, 'C', 'T']}
order = ['e', 'f', 'g']

def sim_conf():
    return tuple((robots[x][0], robots[x][1]) for x in order)

def visible(x):
    p = robots[x][0]
    return [y for y in order if y != x and min((robots[y][0] - p) % N, (p - robots[y][0]) % N) <= 1]

def lsim_look(x):
    """Look + Compute of LSim: returns (new sigma, new status, new pos)."""
    pos, sig, st = robots[x]
    vis = [robots[y][2] for y in visible(x)]
    if st == 'T':
        if all(s in ('T', 'S') for s in vis):
            d = P(sim_conf(), order.index(x))
            if d is None:
                return (sig, 'M', pos)
            return (d[0], 'M', d[1])
        if any(s == 'M' for s in vis):
            return (sig, 'W', pos)
        return (sig, st, pos)
    if st == 'M':
        return (sig, 'S', pos) if 'T' not in vis else (sig, st, pos)
    if st == 'S':
        return (sig, 'F', pos) if all(s in ('S', 'F') for s in vis) else (sig, st, pos)
    if st == 'F':
        return (sig, 'T', pos) if all(s in ('F', 'T') for s in vis) else (sig, st, pos)
    if st == 'W':
        return (sig, 'T', pos) if 'M' not in vis else (sig, st, pos)

def finish(x, dec):
    sig, st, pos = dec
    robots[x][1], robots[x][2] = sig, st   # end of Compute: light changes
    robots[x][0] = pos                     # Move

log = []
dec_g = lsim_look('g'); log.append(('g Look (stale from here on)', dec_g))
dec_f = lsim_look('f'); finish('f', dec_f); log.append(('f full cycle', dec_f))
dec_e = lsim_look('e'); finish('e', dec_e); log.append(('e full cycle', dec_e))
finish('g', dec_g); log.append(('g Compute end + Move', dec_g))
for l in log:
    print(l)
final = as_multiset(sim_conf())
print('simulated configuration after the ASYNC prefix:', final)
print('equals target:', final == target, '; SSYNC-reachable:', final in reach_ms)
