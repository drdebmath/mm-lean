"""Asynchronous whiteboard engine (the semantics of Papers/BlackHoleModel.lean) and two protocols:

* `R`       : Ignorance-R, the repaired protocol of proof/bhs-ignorance-repair.md, Section 3;
* `Printed` : Algorithm 1 of Dobrev et al. 2006 as printed (interpretation: Section 2.2 of the report).

An event (i) lets agent i act at its node (atomic read/write/choose) or, if in transit, arrive.
"""
import random

UNEXP, DANG, EXPL = 0, 1, 2


class Graph:
    def __init__(self, n, edges, rng=None, ports=None):
        self.n = n
        nb = [[] for _ in range(n)]
        for (x, y) in edges:
            nb[x].append(y)
            nb[y].append(x)
        if ports is not None:
            nb = [list(p) for p in ports]
        elif rng is not None:
            for l in nb:
                rng.shuffle(l)
        self.nbr = nb
        self.deg = [len(l) for l in nb]
        self.rev = [[nb[y].index(x) for y in nb[x]] for x in range(n)]


class Agent:
    def __init__(self, i):
        self.id = i
        self.pos = None
        self.status = 'here'      # 'here' | 'transit' | 'dead' | 'done'
        self.port = None          # port of the transit
        self.entry = None
        self.out = None
        self.moves = 0
        self.s = {'mode': 'W'}    # protocol state


class Run:
    def __init__(self, G, h, b, k, proto):
        self.G, self.h, self.b, self.k, self.proto = G, h, b, k, proto
        self.board = [None] * G.n          # None = board0
        self.ag = [Agent(i) for i in range(k)]
        for a in self.ag:
            a.pos = h
        self.moves = 0
        self.dead_ports = []               # (node, port) of every death
        self.log = []

    def enabled(self):
        return [a.id for a in self.ag if a.status in ('here', 'transit')]

    def step(self, i):
        a = self.ag[i]
        G = self.G
        if a.status == 'transit':
            y = G.nbr[a.pos][a.port]
            if y == self.b:
                a.status = 'dead'
                self.dead_ports.append((a.pos, a.port))
            else:
                a.entry = G.rev[a.pos][a.port]
                a.pos = y
                a.status = 'here'
            return 'arrive'
        if a.status != 'here':
            return 'none'
        act = self.proto.act(self, a, G.deg[a.pos])
        if act[0] == 'go':
            p = act[1]
            assert 0 <= p < G.deg[a.pos], "protocol chose a port that does not exist"
            a.status, a.port = 'transit', p
            a.moves += 1
            self.moves += 1
        elif act[0] == 'stop':
            a.status, a.out = 'done', act[1]
        return act[0]

    def follow(self, x, path):
        """Nodes visited by the walk `path` from x, or None if a port does not exist."""
        seen = [x]
        for p in path:
            if p >= self.G.deg[x]:
                return None
            x = self.G.nbr[x][p]
            seen.append(x)
        return seen


# --------------------------------------------------------------------------- Ignorance-R

class R:
    """Ignorance-R.  Node board: {'port': [state]*deg, 'parent': q}.
    Home board in addition: 'dir': list of [fwd, bwd, req]."""
    def __init__(self, n):
        self.n = n

    def act(self, run, a, deg):
        s = a.s
        x = a.pos
        B = run.board[x]
        m = s['mode']
        if m == 'W':
            if B is None:                                    # first action of the run: the home base
                B = run.board[x] = {'port': [UNEXP] * deg, 'parent': None, 'dir': [[(), (), 2]]}
            d = B['dir']
            if len(d) == self.n - 1:
                out = []
                for (f, bw, _) in d:
                    out += list(f) + list(bw)
                return ('stop', out)
            for e in d:
                if e[2] > 0:
                    e[2] -= 1
                    s.update(mode='GO', fwd=e[0], bwd=e[1], todo=list(e[0]))
                    return ('wait',)
            return ('wait',)
        if m in ('GO', 'RET'):
            if s['todo']:
                return ('go', s['todo'].pop(0))
            s['mode'] = 'X'
            return ('wait',)
        if m == 'X':
            for p in range(deg):
                if B['port'][p] == UNEXP:
                    B['port'][p] = DANG
                    s.update(mode='OUT', p=p)
                    return ('go', p)
            s.update(mode='HOME', todo=list(s['bwd']))
            return ('wait',)
        if m == 'OUT':
            q = a.entry
            if B is None:
                B = run.board[x] = {'port': [UNEXP] * deg, 'parent': q}
                B['port'][q] = EXPL
                s.update(mode='BACKNEW', q=q)
            else:
                B['port'][q] = EXPL
                s['mode'] = 'BACK'
            return ('go', q)
        if m == 'BACK':
            B['port'][s['p']] = EXPL
            s['mode'] = 'X'
            return ('wait',)
        if m == 'BACKNEW':
            B['port'][s['p']] = EXPL
            s.update(mode='REG', todo=list(s['bwd']))
            return ('wait',)
        if m == 'REG':
            if s['todo']:
                return ('go', s['todo'].pop(0))
            B['dir'].append([tuple(s['fwd']) + (s['p'],), (s['q'],) + tuple(s['bwd']), 2])
            s.update(mode='RET', todo=list(s['fwd']))
            return ('wait',)
        if m == 'HOME':
            if s['todo']:
                return ('go', s['todo'].pop(0))
            s['mode'] = 'W'
            return ('wait',)
        raise AssertionError(m)


def check_R(run):
    """Checks of a finished run of Ignorance-R; returns a list of failures."""
    G, n, b, h = run.G, run.G.n, run.b, run.h
    bad = []
    alive = [a for a in run.ag if a.status != 'dead']
    if not alive:
        bad.append('no survivor')
    if len(set(run.dead_ports)) != len(run.dead_ports):
        bad.append('two deaths through one port')
    if len(run.dead_ports) > G.deg[b]:
        bad.append('more deaths than deg(b)')
    safe = set(range(n)) - {b}
    for a in alive:
        if a.status != 'done':
            bad.append('survivor not stopped')
            continue
        if a.pos != h:
            bad.append('stopped away from home')
        w = run.follow(a.pos, a.out)
        if w is None or b in w or set(w) != safe:
            bad.append('output is not a walk through all safe nodes')
    if any(run.board[x] is None for x in safe):
        bad.append('unvisited safe node')
    if run.moves > 8 * n * n:
        bad.append('more than 8 n^2 moves')
    return bad


# --------------------------------------------------------------------------- the printed protocol

class Printed:
    """Algorithm 1 as printed.  Node board: port states, 'parent', 'tree' (tree ports), 'ca', 'expanded'.
    Home board in addition: 'cn', 'ce', 'home'.  Interpretation (report, Section 2.2):
    * the search leaves by the next tree port after the entry port, cyclically ("right hand on the wall");
    * completion: the agent that finds no unexplored port at a node not marked expanded marks it, sets
      ca(u) <- 0 there (`clear=True`; the counter is at u, so it cannot be set after the return to h),
      returns to h and increments ce;
    * an agent at h stops when ce = n - 1 (and declares every dangerous port a link of the black hole).
    `clear=False` is the "retain the request" variant."""
    def __init__(self, n, clear=True, home_requests=None):
        self.n, self.clear, self.home_requests = n, clear, home_requests

    def act(self, run, a, deg):
        s = a.s
        x = a.pos
        B = run.board[x]
        m = s['mode']
        if m == 'W':
            if B is None:
                c0 = deg if self.home_requests is None else self.home_requests
                B = run.board[x] = {'port': [UNEXP] * deg, 'parent': None, 'tree': [], 'ca': c0,
                                    'expanded': False, 'cn': c0, 'ce': 0, 'home': True}
            if B['ce'] == self.n - 1:
                return ('stop', [])
            if B['cn'] > 0:
                B['cn'] -= 1
                s.update(mode='S', fruitless=0, moved=False)
            return ('wait',)
        if m == 'S':
            if B['ca'] > 0:
                B['ca'] -= 1
                s['mode'] = 'X'
                return ('wait',)
            tp = sorted(B['tree'] + ([B['parent']] if B['parent'] is not None else []))
            if not tp:
                s['fruitless'] += 1
                return ('wait',)
            e = a.entry if (a.entry in tp and s.get('moved')) else None
            nxt = tp[0] if e is None else tp[(tp.index(e) + 1) % len(tp)]
            s['moved'] = True
            s['fruitless'] += 1
            return ('go', nxt)
        if m == 'X':
            s['moved'] = False
            for p in range(deg):
                if B['port'][p] == UNEXP:
                    B['port'][p] = DANG
                    s.update(mode='OUT', p=p)
                    return ('go', p)
            if B['expanded']:
                s['mode'] = 'HOME'
            else:
                B['expanded'] = True
                if self.clear:
                    B['ca'] = 0
                s['mode'] = 'HOMEC'
            return ('wait',)
        if m == 'OUT':
            q = a.entry
            if B is None:
                B = run.board[x] = {'port': [UNEXP] * deg, 'parent': q, 'tree': [], 'ca': 2,
                                    'expanded': False}
                B['port'][q] = EXPL
                s['mode'] = 'BACKNEW'
            else:
                B['port'][q] = EXPL
                s['mode'] = 'BACK'
            return ('go', q)
        if m == 'BACK':
            B['port'][s['p']] = EXPL
            s['mode'] = 'X'
            return ('wait',)
        if m == 'BACKNEW':
            B['port'][s['p']] = EXPL
            B['tree'].append(s['p'])
            s.update(mode='REG', trail=[])
            return ('wait',)
        if m in ('REG', 'HOME', 'HOMEC'):
            if not B.get('home'):
                if m == 'REG':
                    pass
                return ('go', B['parent'])
            if m == 'REG':
                B['cn'] += 2
                s['mode'] = 'RET'
                s['todo'] = list(reversed(s['trail']))
                return ('wait',)
            if m == 'HOMEC':
                B['ce'] += 1
            s['mode'] = 'W'
            return ('wait',)
        if m == 'RET':
            if s['todo']:
                return ('go', s['todo'].pop(0))
            s['mode'] = 'X'
            return ('wait',)
        raise AssertionError(m)

    @staticmethod
    def after_arrival(run, a):
        """The agent on a registration trip remembers its way back (the entry ports)."""
        if a.s['mode'] == 'REG' and a.status == 'here':
            a.s['trail'].append(a.entry)

    @staticmethod
    def balance(run):
        """(cn, #searching, #registering, sum of ca): the paper claims cn + #s + 2 #u = sum ca."""
        hb = run.board[run.h]
        if hb is None:
            return None
        ns = sum(1 for a in run.ag if a.status != 'dead' and a.s['mode'] == 'S')
        nu = sum(1 for a in run.ag if a.status != 'dead' and a.s['mode'] in ('BACKNEW', 'REG'))
        sca = sum(B['ca'] for B in run.board if B is not None)
        return hb['cn'], ns, nu, sca


# --------------------------------------------------------------------------- schedulers

def sched_random(rng):
    return lambda run, en: rng.choice(en)


def sched_lazy(rng, pdel=0.02, modes=('OUT',)):
    """Delays the agents in transit through a dangerous (cautious) port as long as another agent can
    do something; delivers one of them with small probability, so that the run is fair in the limit."""
    def f(run, en):
        slow = [i for i in en if run.ag[i].status == 'transit' and run.ag[i].s['mode'] in modes]
        fast = [i for i in en if i not in slow]
        busy = [i for i in fast if not (run.ag[i].status == 'here' and run.ag[i].s['mode'] == 'W')]
        if slow and (not busy or rng.random() < pdel):
            return rng.choice(slow)
        return rng.choice(busy or fast or slow)
    return f


def sched_adversary(rng, pdel=0.0, modes=('OUT',)):
    """As `sched_lazy`, but an agent counts as busy exactly when its event would change the
    configuration: an idle agent at the home base that can take a request acts before any delayed
    agent is delivered."""
    def f(run, en):
        slow = [i for i in en if run.ag[i].status == 'transit' and run.ag[i].s['mode'] in modes]
        fast = [i for i in en if i not in slow]
        busy = [i for i in fast if not _noop(run, i)]
        if slow and (not busy or rng.random() < pdel):
            return rng.choice(slow)
        return rng.choice(busy or fast or slow)
    return f


def sched_priority(rng, k):
    """A fixed random priority order: the first enabled agent that is not idle acts."""
    order = list(range(k))
    rng.shuffle(order)
    def f(run, en):
        for i in order:
            if i in en and not (run.ag[i].status == 'here' and run.ag[i].s['mode'] == 'W'
                                and rng.random() < 0.9):
                return i
        return rng.choice(en)
    return f


def execute(run, sched, max_events=200000, hook=None):
    """Runs until no agent is enabled or no event can change the configuration (then the run is
    quiescent: only idle waits remain); returns the number of events."""
    ev = 0
    idle = 0
    while ev < max_events:
        en = run.enabled()
        if not en:
            break
        i = sched(run, en)
        a = run.ag[i]
        before = (a.status, repr(a.s), repr(run.board[a.pos]))
        kind = run.step(i)
        if hasattr(run.proto, 'after_arrival') and kind == 'arrive':
            run.proto.after_arrival(run, a)
        ev += 1
        if hook is not None and hook(run, i, kind):
            return ev
        after = (a.status, repr(a.s), repr(run.board[a.pos]))
        idle = idle + 1 if before == after else 0
        if idle > 20 * run.k + 50:
            if all(_noop(run, j) for j in run.enabled()):
                break
            idle = 0
    return ev


def _noop(run, j):
    """Would the event of agent j leave the configuration unchanged?"""
    import copy
    a = run.ag[j]
    if a.status == 'transit':
        return False
    snap = (copy.deepcopy(run.board[a.pos]), copy.deepcopy(a.s), run.moves, a.moves)
    x = a.pos
    run.step(j)
    changed = (repr(run.board[x]) != repr(snap[0]) or a.s != snap[1] or a.status != 'here')
    run.board[x], a.s, run.moves, a.moves = snap
    a.status, a.out, a.port = 'here', None, None
    return not changed
