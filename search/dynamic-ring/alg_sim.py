"""Full simulator of algorithm LWR (landmark windows + roles + helper + post-catch protocol PC).

Model: ring Z_n, landmark at node 0, FSYNC, two anonymous agents with private orientations sigma in {+1,-1},
at most one edge missing per round (adaptive adversary), port mutual exclusion, undetected crossings.
Agents only use local information (their own frame, the landmark flag, what they see at their node).
The simulator checks: no termination before every node is visited; both agents terminate.
"""
import random

STAY, MOVE = 0, 1


class Agent:
    def __init__(self, name):
        self.name = name
        self.x = 0                      # cover position in own frame
        self.sightings = set()
        self.n = None                   # known ring size
        self.mode = 'BASE'
        self.d = 1                      # current local direction
        self.prev_co = False
        self.mp = None                  # meeting-protocol state (dict) or None
        self.no_trigger_until = -1
        self.signaled = False
        # LW / RP state
        self.parked = False
        self.frozen = False
        self.phi = 0
        self.role = None
        self.role_from_meeting = False
        self.bcount = 0
        self.helper = False
        self.helper_start = None
        # PC state
        self.pc = None
        self.t_inf = None

    # ----- schedule -------------------------------------------------------------
    @staticmethod
    def schedule(t, cR):
        j, S = 0, 0
        while True:
            G = 1 << j
            W = 2 * G
            L = 2 * W + cR * G
            if t < S + L:
                off = t - S
                if off < W: part = 'A'
                elif off < 2 * W: part = 'B'
                else: part = 'R'
                return j, G, W, S, part, off
            S += L
            j += 1

    def informed(self):
        return self.n is not None

    def observe_landmark(self, at_landmark, t):
        if at_landmark:
            self.sightings.add(self.x)
            if self.n is None and len(self.sightings) >= 2:
                s = sorted(self.sightings)
                self.n = min(b - a for a, b in zip(s, s[1:]))
                if self.mode == 'PC' and self.t_inf is None:
                    self.t_inf = t

    # ----- main step ------------------------------------------------------------
    def step(self, t, snap, cR, DPC):
        """snap: dict(at_l, my_port, other_here, other_port, result) ; returns (action, local dir)."""
        res = snap['result']
        if res == 'moved':
            self.x += self.last_dir
        self.observe_landmark(snap['at_l'], t)
        if self.mode == 'PC' and self.informed() and self.t_inf is None:
            self.t_inf = t
        co = snap['other_here']
        catch_cfg = co and ((snap['my_port'] is None) != (snap['other_port'] is None))
        new_co = co and (not self.prev_co or catch_cfg)
        self.prev_co = co
        if self.mode == 'PC':
            act = self.step_pc(t, snap, res, new_co, catch_cfg, DPC)
        else:
            act = self.step_base(t, snap, res, new_co, catch_cfg, cR)
        if act[0] == MOVE:
            self.last_dir = act[1]
        return act

    def terminate(self, why='?'):
        self.mode = 'TERM'
        self.why = why
        return (STAY, 0)

    # ----- meeting protocol in BASE ------------------------------------------------
    def start_mp(self, t, snap, kind, in_B):
        mp = {'kind': kind, 'step': 0, 'r': t, 'in_B': in_B}
        if kind == 'catch':
            mp['front'] = snap['my_port'] is not None
            mp['fwd'] = snap['my_port'] if mp['front'] else snap['other_port']
        self.mp = mp

    def step_base(self, t, snap, res, new_co, catch_cfg, cR):
        j, G, W, S, part, off = self.schedule(t, cR)
        # schedule boundaries (state updates at the Look of the first round of a part)
        if off == 0:
            self.parked = snap['at_l']
            self.frozen = False
            self.phi = 0
            self.role = None
            self.role_from_meeting = False
            self.helper = False
        if off == W and part == 'B':
            blocked_last = res in ('blocked', 'failed') and self.last_action == MOVE
            if (not self.parked) and (not self.frozen) and self.mp is None and blocked_last:
                self.d = -self.d
                self.phi = 1
            else:
                self.phi = 0
        if off == 2 * W and part == 'R':
            if snap['at_l'] and not self.frozen:
                self.parked = True                      # arrival in the last round of B counts
            if not self.role_from_meeting:
                self.role = 'F' if self.parked else 'B'
            self.parked = False
            self.frozen = False
            self.bcount = 0
            if self.informed() and G >= self.n:
                self.helper = True
                self.helper_start = t
        # meeting protocol
        if self.mp is None and new_co and t > self.no_trigger_until:
            if catch_cfg:
                self.start_mp(t, snap, 'catch', None)
            elif snap['at_l'] and (part in ('A', 'B') or off == 2 * W):
                self.start_mp(t, snap, 'L', part == 'B' or off == 2 * W)
            else:
                self.start_mp(t, snap, 'node', None)
        if self.mp is not None:
            return self.do_mp(t, snap, part, S, W)
        # helper termination
        if self.helper:
            P = 6 * self.n
            if t == self.helper_start + 2 * P:
                return self.terminate('helper-deadline')
            if t == self.helper_start + P:
                self.d = -self.d
            self.last_action = MOVE
            return (MOVE, self.d)
        if part in ('A', 'B'):
            if snap['at_l'] and not self.frozen:
                self.parked = True
            if self.parked or self.frozen:
                self.last_action = STAY
                return (STAY, 0)
            self.last_action = MOVE
            return (MOVE, self.d)
        # role phase
        if self.role == 'B':
            if res in ('blocked', 'failed') and self.last_action == MOVE:
                self.bcount += 1
            elif res == 'moved':
                self.bcount = 0
            if self.bcount >= 9 * G:
                self.d = -self.d
                self.bcount = 0
        self.last_action = MOVE
        return (MOVE, self.d)

    def do_mp(self, t, snap, part, S, W):
        mp = self.mp
        k = mp['kind']
        st = mp['step']
        mp['step'] += 1
        if k == 'catch':
            if st == 0:
                self.last_action = STAY
                return (STAY, 0)
            if st == 1:
                if self.informed():
                    self.signaled = True
                    self.last_action = MOVE
                    return (MOVE, self.d)
                self.last_action = STAY
                return (STAY, 0)
            # st == 2: read
            if self.signaled or not (snap['other_here'] and snap['other_port'] is None):
                return self.terminate('mp-catch-signal')
            # both uninformed: enter PC
            self.mp = None
            self.mode = 'PC'
            self.pc = {'role': 'X' if mp['front'] else 'Y', 'fwd': mp['fwd'],
                       'y': 'bounce', 's': 0, 'beta': 0, 'rho': 0, 'mp': None}
            self.prev_co = True
            return self.step_pc_normal(t, snap, None)
        if k == 'node':
            if st == 0:
                if self.informed():
                    self.signaled = True
                    self.last_action = MOVE
                    return (MOVE, self.d)
                self.last_action = STAY
                return (STAY, 0)
            if self.signaled or not (snap['other_here'] and snap['other_port'] is None):
                return self.terminate('mp-node-signal')
            self.mp = None
            return self.step_base_resume(t, snap)
        # landmark meeting during an LW window
        if st == 0:
            if self.informed():
                self.signaled = True
                self.last_action = MOVE
                return (MOVE, self.d)
            self.last_action = STAY
            return (STAY, 0)
        if st == 1:
            if self.signaled or not (snap['other_here'] and snap['other_port'] is None):
                return self.terminate('mp-L-signal')
            mp['phi'] = self.phi if mp['in_B'] else 0
            if mp['phi'] == 1:
                self.last_action = STAY
                return (STAY, 0)
            self.last_action = MOVE
            return (MOVE, self.d)
        # st == 2: read flags
        if mp['phi'] == 1 and snap['other_here'] and snap['other_port'] is None:
            return self.terminate('L-cert11')                       # flags (1,1): certified
        self.role = 'B' if mp['phi'] == 1 else 'F'
        self.role_from_meeting = True
        self.frozen = True
        self.parked = False
        self.mp = None
        self.no_trigger_until = S + 2 * W - 1
        self.last_action = STAY
        return (STAY, 0)

    def step_base_resume(self, t, snap):
        # after a node meeting: continue as in the current part without re-running boundary logic
        self.last_action = MOVE
        if self.frozen or self.parked:
            self.last_action = STAY
            return (STAY, 0)
        return (MOVE, self.d)

    # ----- post-catch protocol PC ---------------------------------------------------
    def step_pc(self, t, snap, res, new_co, catch_cfg, DPC):
        pc = self.pc
        if self.t_inf is not None and t >= self.t_inf + DPC * self.n:
            return self.terminate('pc-deadline')
        # update Y's counters with the result of the previous (normal) move, before any certification
        if pc['role'] == 'Y' and pc['mp'] is None and res is not None and self.last_action == MOVE:
            if pc['y'] == 'bounce':
                if res == 'moved': pc['s'] += 1
                else: pc['beta'] += 1
                if pc['beta'] > pc['s']:
                    pc['y'], pc['rho'] = 'return', 0
            else:
                if res == 'moved': pc['rho'] += 1
        if pc['role'] == 'Y' and pc['mp'] is None and pc['y'] == 'bounce' and self.informed():
            pc['y'], pc['rho'] = 'return', 0            # an informed Y stops bouncing (as in the paper)
        if pc['mp'] is None and new_co:
            cert = self.informed()
            mine, other = snap['my_port'], snap['other_port']
            if pc['role'] == 'Y':
                if pc['y'] == 'bounce':
                    cert = True
                elif mine is not None and other is None:       # X caught Y (X lapped Y)
                    cert = True
                elif mine is None and other is not None:       # Y caught X
                    cert = cert or pc['rho'] <= 2 * pc['s']
            else:
                if mine is None and other is not None:         # X caught Y
                    cert = True
                elif mine is None and other is None:           # node meeting: Y bouncing
                    cert = True
            pc['mp'] = {'step': 0, 'cert': cert}
        if pc['mp'] is not None:
            m = pc['mp']
            st = m['step']
            m['step'] += 1
            if st == 0:
                self.last_action = STAY
                return (STAY, 0)
            if st == 1:
                if m['cert']:
                    self.signaled = True
                    self.last_action = MOVE
                    return (MOVE, pc['fwd'] if pc['role'] == 'X' else -pc['fwd'])
                self.last_action = STAY
                return (STAY, 0)
            if self.signaled or not (snap['other_here'] and snap['other_port'] is None):
                return self.terminate('pc-signal')
            pc['mp'] = None
            if pc['role'] == 'Y':
                pc['y'], pc['s'], pc['beta'], pc['rho'] = 'bounce', 0, 0, 0
            return self.step_pc_normal(t, snap, None)
        return self.step_pc_normal(t, snap, None)

    def step_pc_normal(self, t, snap, res):
        pc = self.pc
        if pc['role'] == 'X':
            self.last_action = MOVE
            return (MOVE, pc['fwd'])
        if res is not None and self.last_action == MOVE:
            if pc['y'] == 'bounce':
                if res == 'moved': pc['s'] += 1
                else: pc['beta'] += 1
                if pc['beta'] > pc['s']:
                    pc['y'], pc['rho'] = 'return', 0
            else:
                if res == 'moved': pc['rho'] += 1
        self.last_action = MOVE
        return (MOVE, -pc['fwd'] if pc['y'] == 'bounce' else pc['fwd'])


def simulate(n, pos, sig, adversary, cR=128, DPC=12, tmax=None, rng=None):
    rng = rng or random.Random(0)
    agents = [Agent('a'), Agent('b')]
    for a in agents:
        a.last_dir = 1
        a.last_action = STAY
    node = list(pos)
    port = [None, None]              # global direction of the port the agent stands on
    result = [None, None]
    visited = {pos[0], pos[1]}
    term_time = [None, None]
    if tmax is None:
        tmax = 6000 * n
    t = 0
    while t < tmax:
        acts = []
        for i in (0, 1):
            if agents[i].mode == 'TERM':
                acts.append((STAY, 0))
                continue
            o = 1 - i
            snap = {'at_l': node[i] == 0,
                    'my_port': None if port[i] is None else port[i] * sig[i],
                    'other_here': node[o] == node[i],
                    'other_port': None if (node[o] != node[i] or port[o] is None) else port[o] * sig[i],
                    'result': result[i]}
            act = agents[i].step(t, snap, cR, DPC)
            if agents[i].mode == 'TERM':
                term_time[i] = t
                if len(visited) < n:
                    return {'error': 'early termination', 't': t, 'agent': i}
                act = (STAY, 0)
            acts.append(act)
        if all(a.mode == 'TERM' for a in agents):
            return {'t': t, 'term': term_time, 'why': [a.why for a in agents]}
        # ports
        want = [None, None]
        for i in (0, 1):
            if acts[i][0] == MOVE:
                want[i] = acts[i][1] * sig[i]
        newport = [None, None]
        failed = [False, False]
        for i in (0, 1):
            newport[i] = want[i]
        if node[0] == node[1] and want[0] is not None and want[0] == want[1]:
            if port[0] == want[0]: loser = 1
            elif port[1] == want[1]: loser = 0
            else: loser = adversary.contention(node, want, agents, rng)
            newport[loser] = None
            failed[loser] = True
        edges = []
        for i in (0, 1):
            if newport[i] is not None:
                e = node[i] if newport[i] == 1 else (node[i] - 1) % n
                edges.append(e)
            else:
                edges.append(None)
        missing = adversary.choose(t, n, node, newport, edges, agents, sig, rng)
        for i in (0, 1):
            if newport[i] is None:
                port[i] = None
                result[i] = 'failed' if failed[i] else 'stayed'
            elif edges[i] == missing:
                port[i] = newport[i]
                result[i] = 'blocked'
            else:
                node[i] = (node[i] + newport[i]) % n
                port[i] = None
                result[i] = 'moved'
                visited.add(node[i])
        t += 1
    return {'error': 'timeout', 't': t, 'modes': [a.mode for a in agents],
            'n': [a.n for a in agents]}


class RandomAdv:
    def __init__(self, p=0.6):
        self.p = p
    def contention(self, node, want, agents, rng):
        return rng.randrange(2)
    def choose(self, t, n, node, newport, edges, agents, sig, rng):
        cand = [e for e in edges if e is not None]
        if cand and rng.random() < self.p:
            return rng.choice(cand)
        return None


class SmartAdv:
    """Greedy adaptive adversary: avoid informing agents, avoid co-locations, pin when possible,
    keep agents away from the landmark during windows, otherwise slow the agent with the larger range."""
    def __init__(self, noise=0.3, cR=128, w_inf=1000, w_co=100, w_L=50, w_pin=10):
        self.noise, self.cR = noise, cR
        self.w_inf, self.w_co, self.w_L, self.w_pin = w_inf, w_co, w_L, w_pin
    def contention(self, node, want, agents, rng):
        return rng.randrange(2)
    def choose(self, t, n, node, newport, edges, agents, sig, rng):
        cands = {None}
        for e in edges:
            if e is not None: cands.add(e)
        part = Agent.schedule(t, self.cR)[4]
        best, bests = None, None
        for m in cands:
            sc = 0.0
            newnode = list(node)
            moved = [False, False]
            for i in (0, 1):
                if newport[i] is not None and edges[i] != m:
                    newnode[i] = (node[i] + newport[i]) % n
                    moved[i] = True
            for i in (0, 1):
                a = agents[i]
                if a.mode == 'TERM': continue
                if moved[i]:
                    xn = a.x + newport[i] * sig[i]
                    if newnode[i] == 0 and a.n is None and a.sightings and xn not in a.sightings:
                        sc -= self.w_inf
                    if newnode[i] == 0 and part in ('A', 'B'):
                        sc -= self.w_L
                    lo = min([a.x] + list(a.sightings)); hi = max([a.x] + list(a.sightings))
                    if xn > hi or xn < lo:
                        sc -= 1
            if newnode[0] == newnode[1] and (moved[0] or moved[1]):
                sc -= self.w_co
            if m is not None and edges[0] == m and edges[1] == m:
                sc += self.w_pin
            sc += rng.random() * self.noise * 3
            if bests is None or sc > bests:
                best, bests = m, sc
        return best


class StaticAdv:
    """Removes one fixed edge forever (static path), optionally switching to another edge every `period` rounds."""
    def __init__(self, e, period=None):
        self.e, self.period = e, period
    def contention(self, node, want, agents, rng):
        return rng.randrange(2)
    def choose(self, t, n, node, newport, edges, agents, sig, rng):
        if self.period:
            return (self.e + (t // self.period) * 7) % n
        return self.e % n


class PinnerAdv:
    """Pins whenever the agents are head-on; otherwise blocks the agent that would extend its range or reach
    the landmark; never lets an agent learn n if it can avoid it; avoids co-location."""
    def contention(self, node, want, agents, rng):
        return rng.randrange(2)
    def choose(self, t, n, node, newport, edges, agents, sig, rng):
        if edges[0] is not None and edges[0] == edges[1]:
            return edges[0]
        danger = []
        for i in (0, 1):
            a = agents[i]
            if newport[i] is None or a.mode == 'TERM': continue
            nn = (node[i] + newport[i]) % n
            xn = a.x + newport[i] * sig[i]
            if nn == 0 and a.n is None and a.sightings and xn not in a.sightings:
                danger.append((3, i))
            elif nn == node[1 - i]:
                danger.append((2, i))
            elif nn == 0:
                danger.append((1, i))
        if danger:
            danger.sort(reverse=True)
            return edges[danger[0][1]]
        cand = [e for e in edges if e is not None]
        return rng.choice(cand) if cand and rng.random() < 0.7 else None


class PassBlockXAdv:
    """Targets the post-catch protocol: when the agents are head-on it lets them pass; otherwise it blocks
    the agent playing X in PC (or a random agent in BASE)."""
    def contention(self, node, want, agents, rng):
        return rng.randrange(2)
    def choose(self, t, n, node, newport, edges, agents, sig, rng):
        if edges[0] is not None and edges[0] == edges[1]:
            return None
        for i in (0, 1):
            a = agents[i]
            if a.mode == 'PC' and a.pc['role'] == 'X' and edges[i] is not None:
                return edges[i]
        cand = [e for e in edges if e is not None]
        return rng.choice(cand) if cand and rng.random() < 0.8 else None
