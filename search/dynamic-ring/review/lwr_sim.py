"""Referee's independent simulator of algorithm LWR, written from the pseudocode of Section 4.2 of
proof/dynamic-ring-landmark.md (not from alg_sim.py).

Model (paper Sec. 2.1, FSYNC): ring Z_n, landmark = node 0, two agents with private orientations
sigma (local direction +1 is physical sigma), at most one missing edge per round chosen adaptively,
port mutual exclusion (holder of the port wins, otherwise the adversary picks), an agent on a port that
does not attempt steps back into the node, crossings on an edge are never detected.
Checks: no agent terminates before every node is visited; both terminate; time.
"""
import random

STAY = None


def phase(t):
    j, S = 0, 0
    while True:
        G = 1 << j
        L = 4 * G + 128 * G
        if t < S + L:
            return j, G, S
        S += L
        j += 1


class Agent:
    def __init__(self):
        self.x = 0
        self.sight = set()
        self.n = None
        self.mode = 'BASE'
        self.d = 1
        self.prev_co = False
        self.last = None          # result of the previous round: 'moved', 'failed', or None (no attempt)
        self.last_kind = None     # 'base' / 'proto' / 'pc' : what the attempt of the previous round was
        self.lastdir = 0
        # BASE
        self.parked = False; self.frozen = False; self.phi = 0
        self.role = None; self.roles_fixed = False; self.c = 0
        self.helper = False; self.h = None
        self.proto = None; self.supp = -1
        # PC
        self.pcrole = None; self.fwd = None; self.y = None; self.s = self.beta = self.rho = 0
        self.pcm = None; self.tI = None
        self.why = None

    def informed(self):
        return self.n is not None

    def term(self, why):
        self.mode = 'TERM'; self.why = why
        return STAY

    def mv(self, ldir, kind):
        self.lastdir = ldir; self.cur_kind = kind
        return ldir

    def look(self, t, snap):
        """snap: atL, myport (local dir or None), here (other at my node), oport (local dir or None),
        res ('moved','failed',None)."""
        if snap['res'] == 'moved':
            self.x += self.lastdir
        self.last = snap['res']; self.last_kind = getattr(self, 'cur_kind', None)
        self.cur_kind = None
        if snap['atL']:
            self.sight.add(self.x)
            if self.n is None and len(self.sight) >= 2:
                s = sorted(self.sight); self.n = s[1] - s[0]
        if self.mode == 'PC' and self.informed() and self.tI is None:
            self.tI = t
        co = snap['here']
        catch = co and ((snap['myport'] is None) != (snap['oport'] is None))
        newco = co and ((not self.prev_co) or catch)
        self.prev_co = co
        if self.mode == 'BASE':
            return self.base(t, snap, co, catch, newco)
        if self.mode == 'PC':
            return self.pc(t, snap, co, catch, newco)
        return STAY

    # ------------------------------------------------------------------ BASE
    def base(self, t, snap, co, catch, newco):
        j, G, S = phase(t)
        W = 2 * G
        inLW = t < S + 2 * W
        bothnode = co and snap['myport'] is None and snap['oport'] is None
        failed_base = (self.last == 'failed' and self.last_kind == 'base')
        # bookkeeping rules 1, 2, 5
        if t == S:
            self.parked = bool(snap['atL']); self.frozen = False; self.role = None
            self.roles_fixed = False; self.helper = False; self.phi = 0
        if t == S + W:
            if (not self.parked) and (not self.frozen) and failed_base:
                self.d = -self.d; self.phi = 1
            else:
                self.phi = 0
        if inLW and snap['atL'] and not self.frozen:
            self.parked = True
        if t == S + 2 * W:
            if snap['atL'] and not self.frozen:
                self.parked = True
            if not self.roles_fixed:
                self.role = 'F' if self.parked else 'B'
            self.c = 0
            if self.informed() and G >= self.n:
                self.helper = True; self.h = t
        # role B counter (bookkeeping of the previous attempt; only base attempts count)
        if not inLW and t > S + 2 * W and self.role == 'B' and not self.helper:
            if self.last_kind == 'base':
                if self.last == 'failed': self.c += 1
                elif self.last == 'moved': self.c = 0
        # meeting protocol start
        if self.proto is None and newco and t > self.supp:
            if catch:
                self.proto = {'k': 'C', 'st': 0, 'X': snap['myport'] is not None,
                              'fwd': snap['myport'] if snap['myport'] is not None else snap['oport']}
            elif bothnode and snap['atL'] and S <= t <= S + 2 * W:
                self.proto = {'k': 'L', 'st': 0, 'r': t, 'S': S, 'W': W}
            elif bothnode:
                self.proto = {'k': 'N', 'st': 0}
        if self.proto is not None:
            out = self.run_proto(t, snap)
            if out != 'fall':
                return out
        return self.base_act(t, snap, S, W, G)

    def base_act(self, t, snap, S, W, G):
        if self.helper:
            P = 6 * self.n
            if t >= self.h + 2 * P:
                return self.term('helper')
            if t == self.h + P:
                self.d = -self.d
            return self.mv(self.d, 'base')
        if t < S + 2 * W:
            if self.parked or self.frozen:
                return STAY
            return self.mv(self.d, 'base')
        if self.role == 'B' and self.c >= 9 * G:
            self.d = -self.d; self.c = 0
        return self.mv(self.d, 'base')

    def other_in_node(self, snap):
        return snap['here'] and snap['oport'] is None

    def run_proto(self, t, snap):
        p = self.proto; st = p['st']; p['st'] += 1; k = p['k']
        if k == 'C':
            if st == 0:
                return STAY
            if st == 1:
                if self.informed():
                    p['sig'] = True
                    return self.mv(self.d, 'proto')
                return STAY
            if p.get('sig') or not self.other_in_node(snap):
                return self.term('C-signal')
            self.proto = None
            self.mode = 'PC'
            self.pcrole = 'X' if p['X'] else 'Y'
            self.fwd = p['fwd']
            self.y = 'bounce'; self.s = self.beta = self.rho = 0
            self.pcm = None
            return self.pc_act(t, snap)
        if k == 'N':
            if st == 0:
                if self.informed():
                    p['sig'] = True
                    return self.mv(self.d, 'proto')
                return STAY
            if p.get('sig') or not self.other_in_node(snap):
                return self.term('N-signal')
            self.proto = None
            return 'fall'
        # L
        if st == 0:
            if self.informed():
                p['sig'] = True
                return self.mv(self.d, 'proto')
            return STAY
        if st == 1:
            if p.get('sig') or not self.other_in_node(snap):
                return self.term('L-signal')
            p['flag'] = self.phi if p['r'] >= p['S'] + p['W'] else 0
            if p['flag'] == 1:
                return STAY
            return self.mv(self.d, 'proto')
        if p['flag'] == 1 and self.other_in_node(snap):
            return self.term('L-cert11')
        self.role = 'B' if p['flag'] == 1 else 'F'
        self.roles_fixed = True
        self.frozen = True
        self.supp = p['S'] + 2 * p['W'] - 1
        self.proto = None
        return 'fall'

    # ------------------------------------------------------------------ PC
    def pc(self, t, snap, co, catch, newco):
        if self.tI is not None and t >= self.tI + 12 * self.n:
            return self.term('PC-deadline')
        if self.pcrole == 'Y' and self.last_kind == 'pc':
            if self.y == 'bounce':
                if self.last == 'moved': self.s += 1
                elif self.last == 'failed': self.beta += 1
            elif self.last == 'moved':
                self.rho += 1
        if self.pcrole == 'Y' and self.y == 'bounce' and (self.beta > self.s or self.informed()):
            self.y = 'return'; self.rho = 0
        if self.pcm is None and newco:
            mine, oth = snap['myport'], snap['oport']
            cert = self.informed()
            if self.pcrole == 'Y':
                if self.y == 'bounce': cert = True
                if mine is not None and oth is None: cert = True
                if mine is None and oth is not None and self.rho <= 2 * self.s and self.y == 'return': cert = True
            else:
                if mine is None and oth is not None: cert = True
                if mine is None and oth is None: cert = True
            self.pcm = {'st': 0, 'cert': cert}
        if self.pcm is not None:
            m = self.pcm; st = m['st']; m['st'] += 1
            if st == 0:
                return STAY
            if st == 1:
                if m['cert']:
                    m['sig'] = True
                    return self.mv(self.fwd if self.pcrole == 'X' else -self.fwd, 'proto')
                return STAY
            if m.get('sig') or not self.other_in_node(snap):
                return self.term('PC-signal')
            self.pcm = None
            if self.pcrole == 'Y':
                self.y = 'bounce'; self.s = self.beta = self.rho = 0
                if self.informed(): self.y = 'return'
        return self.pc_act(t, snap)

    def pc_act(self, t, snap):
        if self.pcrole == 'X':
            return self.mv(self.fwd, 'pc')
        return self.mv(-self.fwd if self.y == 'bounce' else self.fwd, 'pc')


def run(n, pos, sig, adv, tmax=None, rng=None, term_on_port=True):
    rng = rng or random.Random(0)
    A = [Agent(), Agent()]
    node = list(pos); port = [None, None]; res = [None, None]
    vis = set(pos); tt = [None, None]
    tmax = tmax or 5000 * n
    for t in range(tmax):
        acts = [None, None]
        for i in (0, 1):
            if A[i].mode == 'TERM':
                continue
            o = 1 - i
            here = node[o] == node[i]
            snap = {'atL': node[i] == 0,
                    'myport': None if port[i] is None else port[i] * sig[i],
                    'here': here,
                    'oport': (port[o] * sig[i]) if (here and port[o] is not None) else None,
                    'res': res[i]}
            a = A[i].look(t, snap)
            if A[i].mode == 'TERM':
                tt[i] = t
                if len(vis) < n:
                    return {'err': 'early', 't': t, 'i': i, 'why': A[i].why, 'vis': len(vis)}
                a = None
            acts[i] = a
        if all(a.mode == 'TERM' for a in A):
            return {'t': max(tt), 'why': (A[0].why, A[1].why)}
        want = [None if acts[i] is None else acts[i] * sig[i] for i in (0, 1)]   # physical
        lost = [False, False]
        if node[0] == node[1] and want[0] is not None and want[0] == want[1]:
            if port[0] == want[0]: L = 1
            elif port[1] == want[1]: L = 0
            else: L = adv.contention(t, n, node, want, A, sig, rng)
            want[L] = None; lost[L] = True
        edges = [None if want[i] is None else (node[i] if want[i] == 1 else (node[i] - 1) % n) for i in (0, 1)]
        miss = adv.choose(t, n, node, port, want, edges, A, sig, rng)
        for i in (0, 1):
            if A[i].mode == 'TERM':
                if not term_on_port: port[i] = None
                res[i] = None
                continue
            if lost[i]:
                port[i] = None; res[i] = 'failed'
            elif want[i] is None:
                port[i] = None; res[i] = None
            elif edges[i] == miss:
                port[i] = want[i]; res[i] = 'failed'
            else:
                node[i] = (node[i] + want[i]) % n; port[i] = None; res[i] = 'moved'; vis.add(node[i])
    return {'err': 'timeout', 'modes': [a.mode for a in A], 'inf': [a.n for a in A]}


# ------------------------------------------------------------------ adversaries
class Adv:
    def contention(self, t, n, node, want, A, sig, rng):
        return rng.randrange(2)


class Random(Adv):
    def __init__(self, p): self.p = p
    def choose(self, t, n, node, port, want, edges, A, sig, rng):
        c = [e for e in edges if e is not None]
        return rng.choice(c) if c and rng.random() < self.p else None


def _range(a):
    pts = list(a.sight) + [a.x]
    return max(pts) - min(pts)


class Lead(Adv):
    """block the edge in front of the leading agent (larger number of distinct positions explored, ties: 0);
    pin when head-on."""
    def choose(self, t, n, node, port, want, edges, A, sig, rng):
        if edges[0] is not None and edges[0] == edges[1]:
            return edges[0]
        order = sorted((0, 1), key=lambda i: -(A[i].__dict__.get('maxx', 0) - A[i].__dict__.get('minx', 0)))
        for i in order:
            if edges[i] is not None:
                return edges[i]
        return None


class Alternate(Adv):
    def choose(self, t, n, node, port, want, edges, A, sig, rng):
        if edges[0] is not None and edges[0] == edges[1]:
            return edges[0]
        i = t % 2
        return edges[i] if edges[i] is not None else edges[1 - i]


class PinNearL(Adv):
    """never let an agent enter the landmark if avoidable, pin head-on, avoid co-locations, never let an
    agent learn n if avoidable; otherwise block the agent extending its range."""
    def __init__(self, allowL=0.0): self.allowL = allowL
    def choose(self, t, n, node, port, want, edges, A, sig, rng):
        if edges[0] is not None and edges[0] == edges[1]:
            return edges[0]
        danger = []
        for i in (0, 1):
            if want[i] is None: continue
            nn = (node[i] + want[i]) % n
            a = A[i]
            xn = a.x + want[i] * sig[i]
            sc = 0
            if nn == 0 and a.n is None and a.sight and xn not in a.sight: sc = 4
            elif nn == node[1 - i]: sc = 3
            elif nn == 0 and rng.random() >= self.allowL: sc = 2
            else:
                pts = list(a.sight) + [a.x]
                lo, hi = min(pts + [a.x]), max(pts + [a.x])
                sc = 1 if (xn > hi or xn < lo) else 0
            danger.append((sc, rng.random(), i))
        if not danger: return None
        danger.sort(reverse=True)
        return edges[danger[0][2]] if danger[0][0] > 0 else None


class Greedy(Adv):
    """one-step lookahead over {none, e0, e1}: penalise informing, co-location, landmark entry,
    reward pins; tie-break randomly."""
    def __init__(self, wL=50, noise=1.0): self.wL, self.noise = wL, noise
    def choose(self, t, n, node, port, want, edges, A, sig, rng):
        best = None
        for m in {None, edges[0], edges[1]}:
            sc = rng.random() * self.noise
            nn = list(node)
            for i in (0, 1):
                if want[i] is not None and edges[i] != m:
                    nn[i] = (node[i] + want[i]) % n
                    a = A[i]; xn = a.x + want[i] * sig[i]
                    if nn[i] == 0 and a.n is None and a.sight and xn not in a.sight: sc -= 1000
                    if nn[i] == 0: sc -= self.wL
            if nn[0] == nn[1] and nn != list(node): sc -= 100
            if m is not None and edges[0] == m == edges[1]: sc += 10
            if best is None or sc > best[0]: best = (sc, m)
        return best[1]


class PinUntil(Adv):
    """pin head-on until a fixed offset before each landmark-window midpoint W, then release; otherwise
    behave like PinNearL.  Targets rule 2 and Lemma 3's (P)/(Q) split."""
    def __init__(self, k): self.k = k; self.base = PinNearL()
    def choose(self, t, n, node, port, want, edges, A, sig, rng):
        j, G, S = phase(t)
        if edges[0] is not None and edges[0] == edges[1]:
            if t == S + 2 * G - 1 - self.k:
                return None
            return edges[0]
        return self.base.choose(t, n, node, port, want, edges, A, sig, rng)


class PassBlockX(Adv):
    """let head-on agents cross; block X in PC; otherwise random."""
    def choose(self, t, n, node, port, want, edges, A, sig, rng):
        if edges[0] is not None and edges[0] == edges[1]:
            return None
        for i in (0, 1):
            if A[i].mode == 'PC' and A[i].pcrole == 'X' and edges[i] is not None:
                return edges[i]
        c = [e for e in edges if e is not None]
        return rng.choice(c) if c and rng.random() < 0.8 else None


class Symmetric(Adv):
    """keep mirror symmetry about the landmark axis: remove an edge only if both agents try to cross it
    (antipodal pin), else remove nothing."""
    def choose(self, t, n, node, port, want, edges, A, sig, rng):
        if edges[0] is not None and edges[0] == edges[1]:
            return edges[0]
        return None


class Mixed(Adv):
    """switch between the strategies above every k rounds."""
    def __init__(self, k, rng):
        self.k = k
        self.pool = [Random(0.7), Lead(), Alternate(), PinNearL(), Greedy(), PassBlockX(), Symmetric()]
        self.cur = rng.choice(self.pool)
    def choose(self, t, n, node, port, want, edges, A, sig, rng):
        if t % self.k == 0: self.cur = rng.choice(self.pool)
        return self.cur.choose(t, n, node, port, want, edges, A, sig, rng)


class Keeper(Adv):
    """Strong heuristic adversary with randomised priorities: pin head-on agents; never let an agent become
    informed if avoidable; avoid co-locations (or seek catches, if seekcatch); keep agents off the
    landmark during landmark windows; otherwise block the agent with the larger explored range."""
    def __init__(self, rng, eps=0.05, seekcatch=False):
        self.eps = eps; self.seek = seekcatch
        self.w = {'inf': 100, 'co': rng.choice([5, 20, 50]), 'L': rng.choice([1, 10, 30]),
                  'rng': rng.choice([0, 1, 3])}
        self.contpref = rng.randrange(3)
    def contention(self, t, n, node, want, A, sig, rng):
        return rng.randrange(2) if self.contpref == 2 else self.contpref
    def choose(self, t, n, node, port, want, edges, A, sig, rng):
        if rng.random() < self.eps:
            c = [e for e in edges if e is not None] + [None]
            return rng.choice(c)
        if edges[0] is not None and edges[0] == edges[1]:
            return edges[0]
        j, G, S = phase(t)
        inLW = t < S + 4 * G
        best = None
        for m in {None, edges[0], edges[1]}:
            sc = rng.random() * 0.5
            nn = list(node); moved = [False, False]
            for i in (0, 1):
                if want[i] is not None and edges[i] != m:
                    nn[i] = (node[i] + want[i]) % n; moved[i] = True
                    a = A[i]; xn = a.x + want[i] * sig[i]
                    if nn[i] == 0 and a.n is None and a.sight and xn not in a.sight: sc -= self.w['inf']
                    if nn[i] == 0 and inLW: sc -= self.w['L']
                    pts = list(a.sight) + [a.x]
                    if xn > max(pts) or xn < min(pts): sc -= self.w['rng']
            if nn[0] == nn[1] and any(moved):
                sc += (self.w['co'] if self.seek else -self.w['co'])
            if best is None or sc > best[0]: best = (sc, m)
        return best[1]


class OneMover(Adv):
    """Theorem U's adversary: never a co-location, at most one agent moves per round."""
    def choose(self, t, n, node, port, want, edges, A, sig, rng):
        if edges[0] is not None and edges[0] == edges[1]:
            return edges[0]
        def lands(i):
            return want[i] is not None and (node[i] + want[i]) % n == node[1 - i]
        if want[0] is not None:
            if lands(1): return edges[1]
            return edges[0]
        return edges[1]


class Starve(Adv):
    """block agent v always, unless that would let the other agent step onto v's node (then block the other,
    i.e. pin or hold it).  Exercises the helper path (Lemma 7)."""
    def __init__(self, v, eps=0.0): self.v = v; self.eps = eps
    def choose(self, t, n, node, port, want, edges, A, sig, rng):
        v, o = self.v, 1 - self.v
        if rng.random() < self.eps:
            return rng.choice([edges[0], edges[1], None])
        if edges[0] is not None and edges[0] == edges[1]:
            return edges[0]
        if want[o] is not None and (node[o] + want[o]) % n == node[v] and edges[v] is None:
            return edges[o]
        if want[o] is not None and (node[o] + want[o]) % n == node[v]:
            return edges[o]
        return edges[v] if edges[v] is not None else None


class StarveThenKeep(Adv):
    """Starve agent v until the other agent is informed, then play Keeper (targets Lemma 7 / PC deadlines)."""
    def __init__(self, v, rng, eps=0.0):
        self.s = Starve(v); self.k = Keeper(rng, eps=eps); self.v = v
    def contention(self, t, n, node, want, A, sig, rng):
        return self.k.contention(t, n, node, want, A, sig, rng)
    def choose(self, t, n, node, port, want, edges, A, sig, rng):
        if A[1 - self.v].n is None:
            return self.s.choose(t, n, node, port, want, edges, A, sig, rng)
        return self.k.choose(t, n, node, port, want, edges, A, sig, rng)
