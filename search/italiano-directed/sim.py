"""Simulator of Algorithm 2 (with Algorithm 1) of Italiano, Pattanayak, Sharma,
"Dispersion of mobile robots on directed anonymous graphs", JPDC 204 (2025) 105139, §5.

Referee check of hub task 2 (13 Nov 2026).  Synchronous rounds; a robot crosses one arc per
round; ports are 0-indexed here (the paper's port 1 is our port 0).

Faithfulness notes (each is a reading of the paper, named so that it can be varied):
* A phase is simulated as a macro-step: retrace1 costs |C| rounds (the smallest-ID robot walks
  the cycle C), retrace2 costs |C| rounds, the walk from the cycle closing node c to the
  backtrack target b costs dist_C(c, b) rounds, every explore step 1 round, every walk along
  rootPort pointers 1 round per arc.  This is exactly the paper's cost accounting (Lemma 6/11).
* The cycle C from c: at a `visited` node follow recentPort, at a `fully-visited` node follow
  rootPort, until back at c (the paper's C and C').
* b = the node of C farthest from c (c itself allowed) with an unvisited port
  (recentPort < outdeg - 1).
* retrace2: rootPort of every y != c on C is set to (the port followed at y, rank(c)) if unset or
  if rank(c) is smaller than the stored rank (the text's update rule; option
  `root_update='always'` overwrites unconditionally, the pseudocode's line 22).
* rank: `rank_mode='order'` (k'-th first visit by this DFS, §5.3) or `'depth'` (rank of the
  previous node + 1, the nodeRank carried by the robots, §5.1).
* Subsumption (Algorithm 2 lines 6-10): `merge='erase'` (the text: the subsuming DFS erases all
  variables of the settled robot except `settled` and sets them as for a newly visited node, so
  it explores its out-ports again) or `merge='adopt'` (alternative reading: only the DFS ID is
  overwritten, Fig. 6(iv); the exploration state is kept).
* A subsumed DFS's unsettled robots walk to head(j): along j's pointers if that reaches head(j),
  otherwise a shortest path (counted in `approx_walks`; a lower bound on the real walk).
* Events the paper does not specify (a DFS's own nodes taken over while it is mid-phase) are
  resolved by treating the DFS as subsumed by the new owner; they are counted in `odd_events`.
"""
from collections import deque


class Node:
    __slots__ = ("owner", "rank", "rp", "status", "root", "ccr")

    def __init__(self, owner, rank):
        self.owner = owner
        self.rank = rank
        self.rp = 0          # recentPort (0-indexed): the last port taken
        self.status = "V"    # V = visited, F = fully-visited
        self.root = None     # rootPort
        self.ccr = None      # cycle-closing-node rank stored with rootPort


class DFS:
    def __init__(self, did, robots, pos):
        self.id = did
        self.robots = sorted(robots)   # unsettled robots
        self.pos = pos                 # node of the unsettled robots (head)
        self.counter = 0               # rank counter (order mode)
        self.carry = 0                 # carried nodeRank (depth mode)
        self.busy_until = 0            # round at which the pending action fires
        self.action = None             # pending action: (kind, data)
        self.alive = True              # has unsettled robots and is not subsumed


class Sim:
    def __init__(self, out, start, rank_mode="order", merge="erase", root_update="smaller",
                 max_rounds=10**7):
        self.out = out
        self.n = len(out)
        self.nodes = [None] * self.n
        self.rank_mode = rank_mode
        self.merge = merge
        self.root_update = root_update
        self.max_rounds = max_rounds
        self.dfs = {}
        self.unsettled = sum(len(r) for r in start.values())
        self.k = self.unsettled
        self.approx_walks = 0
        self.odd_events = 0
        self.last_settle = 0
        self.log = []
        for v, robots in start.items():
            if not robots:
                continue
            did = max(robots)
            d = DFS(did, robots, v)
            self.dfs[did] = d
            d.action = ("arrive", None)  # at round 0 the robots "arrive" at their start node
            d.busy_until = 0

    # --- helpers -------------------------------------------------------------------------
    def new_rank(self, d):
        if self.rank_mode == "order":
            d.counter += 1
            return d.counter
        return d.carry + 1

    def settle(self, d, v, rnd):
        r = d.robots.pop()          # the highest-ID unsettled robot settles
        self.unsettled -= 1
        self.last_settle = rnd
        nd = Node(d.id, self.new_rank(d))
        self.nodes[v] = nd
        return nd

    def take_over(self, d, v):
        """Subsuming DFS d writes its own variables at the settled node v (merge='erase')."""
        nd = self.nodes[v]
        nd.owner = d.id
        nd.rank = self.new_rank(d)
        nd.rp = 0
        nd.status = "V"
        nd.root = None
        nd.ccr = None
        return nd

    def ptr(self, v):
        nd = self.nodes[v]
        if nd.status == "V":
            return nd.rp
        return nd.root

    def cycle_from(self, c, owner):
        """Follow pointers from c until back at c.  Returns list of (node, port) or None."""
        path = []
        v = c
        for _ in range(4 * self.n + 4):
            nd = self.nodes[v]
            if nd is not None and self.merge == "adopt" and nd.owner < owner:
                nd.owner = owner          # adopt reading: the lower DFS's node is taken as is
            if nd is None or nd.owner != owner:
                return None
            p = self.ptr(v)
            if p is None:
                return None
            path.append((v, p))
            v = self.out[v][p]
            if v == c:
                return path
        return None

    def head(self, did):
        d = self.dfs[did]
        # follow subsumption chain
        seen = set()
        while not d.alive and getattr(d, "into", None) is not None and d.id not in seen:
            seen.add(d.id)
            d = self.dfs[d.into]
        return d

    def walk_len(self, src, tgt_dfs):
        """Length of the walk from src to the head of tgt_dfs: along the target's pointers if
        they lead there, otherwise a shortest path (counted)."""
        h = tgt_dfs.pos
        v, steps = src, 0
        for _ in range(2 * self.n + 2):
            if v == h:
                return steps
            nd = self.nodes[v]
            if nd is None or nd.owner != tgt_dfs.id:
                break
            p = self.ptr(v)
            if p is None:
                break
            v = self.out[v][p]
            steps += 1
        self.approx_walks += 1
        dist = {src: 0}
        q = deque([src])
        while q:
            x = q.popleft()
            if x == h:
                return dist[x]
            for y in self.out[x]:
                if y not in dist:
                    dist[y] = dist[x] + 1
                    q.append(y)
        raise RuntimeError("head unreachable")

    def subsume_into(self, d, j, src, rnd):
        """d's unsettled robots walk to head(j) and join DFS j."""
        tgt = self.head(j)
        d.alive = False
        d.into = tgt.id
        w = self.walk_len(src, tgt)
        robots = d.robots
        d.robots = []
        # they join when they arrive; the target acts on them at its next decision
        tgt.pending = getattr(tgt, "pending", []) + [(rnd + w, robots)]
        if tgt.action is None:      # idle target: wake it at the arrival round
            tgt.action = ("resume", None)
            tgt.busy_until = rnd + w
        else:
            self.approx_walks += 1   # joins an active DFS at its next decision (approximation)
        self.log.append((rnd, f"DFS {d.id} subsumed into {tgt.id} at node {src}, walk {w}"))

    def absorb(self, d, rnd):
        keep = []
        for (t, robots) in getattr(d, "pending", []):
            if t <= rnd:
                d.robots = sorted(d.robots + robots)
            else:
                keep.append((t, robots))
        d.pending = keep

    # --- main loop -----------------------------------------------------------------------
    def run(self):
        rnd = 0
        guard = 0
        while self.unsettled > 0:
            if rnd > self.max_rounds:
                raise RuntimeError("round cap")
            ready = [d for d in self.dfs.values()
                     if d.alive and d.action is not None and d.busy_until <= rnd]
            if not ready:
                nxt = [d.busy_until for d in self.dfs.values() if d.alive and d.action is not None]
                if not nxt:
                    raise RuntimeError("deadlock: unsettled robots but no action")
                rnd = max(rnd + 1, min(nxt))
                guard = 0
                continue
            guard += 1
            if guard > 10 * len(self.dfs) + 10:
                raise RuntimeError("no progress within a round")
            # higher DFS first: at a node reached in the same round, the higher one settles
            for d in sorted(ready, key=lambda d: -d.id):
                if d.alive and d.action is not None and d.busy_until <= rnd:
                    self.absorb(d, rnd)
                    self.step(d, rnd)
        return self.last_settle

    def step(self, d, rnd):
        kind, data = d.action
        d.action = None
        v = d.pos
        if kind == "resume":
            # an idle DFS woken by arriving robots: exit its head via recentPort
            if not d.robots:
                if getattr(d, "pending", []):
                    d.action = ("resume", None)
                    d.busy_until = min(t for t, _ in d.pending)
                return
            nd = self.nodes[v]
            if nd is None or nd.owner != d.id:
                self.odd_events += 1
                self.subsume_into(d, nd.owner, v, rnd)
                return
            self.exit_port(d, v, nd.rp, rnd)
            return
        if kind == "arrive":
            self.arrive(d, v, rnd)
            return
        if kind == "close":        # c is the cycle closing node: start retrace1
            self.retrace(d, v, rnd)
            return
        if kind == "after_retrace":
            self.after_retrace(d, data, rnd)
            return
        if kind == "at_b":
            nd = self.nodes[v]
            if nd is None or nd.owner != d.id:
                self.odd_events += 1
                self.subsume_into(d, nd.owner, v, rnd)
                return
            nd.rp += 1
            self.exit_port(d, v, nd.rp, rnd)
            return
        raise RuntimeError(kind)

    def exit_port(self, d, v, p, rnd):
        nd = self.nodes[v]
        d.carry = nd.rank
        d.pos = self.out[v][p]
        d.action = ("arrive", None)
        d.busy_until = rnd + 1

    def arrive(self, d, v, rnd):
        nd = self.nodes[v]
        if nd is None:
            nd = self.settle(d, v, rnd)
            if not d.robots:
                # idle: head(d) = v; it resumes if robots join
                if getattr(d, "pending", []):
                    d.action = ("resume", None)
                    d.busy_until = min(t for t, _ in d.pending)
                return
            self.exit_port(d, v, nd.rp, rnd)
            return
        if nd.owner != d.id:
            j = nd.owner
            if j > d.id:
                self.subsume_into(d, j, v, rnd)
                return
            # d subsumes j
            if self.merge == "erase":
                nd = self.take_over(d, v)
                self.exit_port(d, v, nd.rp, rnd)
                return
            nd.owner = d.id      # adopt: keep the exploration state
            # fall through: treated as d's own node
        if nd.status == "V":
            d.action = ("close", None)
            d.busy_until = rnd
            self.retrace(d, v, rnd)
            return
        # fully-visited: follow rootPort pointers to the first visited node
        w, steps = v, 0
        while self.nodes[w].status == "F":
            p = self.nodes[w].root
            if p is None or self.nodes[w].owner != d.id:
                self.odd_events += 1
                raise RuntimeError(f"rootPort chain broken at {w} (DFS {d.id}, round {rnd})")
            w = self.out[w][p]
            steps += 1
            if self.nodes[w] is None or self.nodes[w].owner != d.id:
                self.odd_events += 1
                raise RuntimeError(f"rootPort chain leaves DFS {d.id} at {w}")
            if steps > 2 * self.n:
                raise RuntimeError("rootPort loop")
        d.pos = w
        d.action = ("close", None)
        d.busy_until = rnd + steps

    def retrace(self, d, c, rnd):
        d.action = None
        cyc = self.cycle_from(c, d.id)
        if cyc is None:
            self.odd_events += 1
            raise RuntimeError(f"cycle from {c} not closed (DFS {d.id}, round {rnd})")
        L = len(cyc)
        b_idx = None
        for idx, (y, _) in enumerate(cyc):
            ny = self.nodes[y]
            if ny.status == "V" and ny.rp < len(self.out[y]) - 1:
                b_idx = idx
        d.action = ("after_retrace", (c, cyc, b_idx))
        d.busy_until = rnd + 2 * L      # retrace1 + retrace2

    def after_retrace(self, d, data, rnd):
        c, cyc, b_idx = data
        nc = self.nodes[c]
        if nc is None or nc.owner != d.id:
            self.odd_events += 1
            self.subsume_into(d, nc.owner, c, rnd)
            return
        rc = nc.rank
        for (y, p) in cyc[1:]:
            ny = self.nodes[y]
            if ny.owner != d.id:
                continue
            if self.root_update == "always" or ny.root is None or (ny.ccr is not None and rc < ny.ccr):
                ny.root, ny.ccr = p, rc
        if b_idx is not None:
            for (y, _) in cyc[b_idx + 1:]:
                self.nodes[y].status = "F"
            b = cyc[b_idx][0]
            d.pos = b
            d.action = ("at_b", None)
            d.busy_until = rnd + b_idx
            return
        for (y, _) in cyc:
            self.nodes[y].status = "F"
        if nc.root is None:
            raise RuntimeError(f"closing node {c} has no rootPort (DFS {d.id}, round {rnd})")
        w, steps = c, 0
        while self.nodes[w].status == "F":
            p = self.nodes[w].root
            if p is None:
                raise RuntimeError("rootPort missing")
            w = self.out[w][p]
            steps += 1
            if self.nodes[w] is None or self.nodes[w].owner != d.id:
                self.odd_events += 1
                raise RuntimeError("rootPort chain leaves the DFS")
            if steps > 2 * self.n:
                raise RuntimeError("rootPort loop")
        d.pos = w
        d.action = ("close", None)
        d.busy_until = rnd + steps


def check_dispersed(sim):
    occ = sum(1 for nd in sim.nodes if nd is not None)
    return occ == sim.k and sim.unsettled == 0
