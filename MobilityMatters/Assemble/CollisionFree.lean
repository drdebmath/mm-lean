module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MobilityMatters.Formalization.Framework

@[expose] public section

/-!
# The assembler of the family `collision-free-exploration`

The survey's family `collision-free-exploration` belongs to the model
`mobile-agents-on-graphs`, but the engine of that model (`Assemble/GraphAgents.lean`) has no
**vision** of the other agents (nothing, their presence one edge away, or the ball of radius 1
or 2 around the agent), no rule that forbids two agents to share a node, and no axis
`coverage`.  This file is the assembler of the family, kept apart so that the families the
graph-agent assembler serves are not touched (the precedent is `Assemble/MovingTarget.lean`).

## The problem (the survey's statement)

`k ≥ 2` agents start at distinct nodes of a connected undirected graph `G` with `n` nodes and
move in synchronous rounds: in each round an agent stays or crosses one edge.  A **collision**
is two agents at the same node in the same round; two agents that cross one edge in opposite
directions do not collide.  Exploration is **collision-free** if no collision ever happens,
also with an agent that the adversary has not yet woken up.  Unless a setting says otherwise,
every agent must visit every node and then stop.  The agents run the same deterministic
algorithm, cannot mark nodes and send no messages; what they perceive of each other (their
**vision**) and what they know of `G` are fixed by the setting, and in some settings an oracle
places coloured **pebbles** on nodes before the start.  **Time** is the number of rounds from
the wake-up of the later agent until the last move of an agent: the length of the agents'
routes in [Czyzowicz2017Collisionfree] (Section 2: a route of length `l` puts the agent on
`R_i` at the end of round `i` and does not move it in any round after `l`), which does not count
the round in which an agent decides that the exploration is over.

## The model

* An **instance** (`CFInstance`) is a port-labelled graph (`CFGraph`: `n` nodes, the degree of
  every node, the neighbour behind every port and the port at the other end), the team `k`,
  the start nodes, the **wake-up rounds** (the adversary's), and the bound on `n` the agents
  are told (`knowledge = bound-n`; under `knowledge = exact-n` the agents are told `n` itself and
  the bound is not read).  The adversary chooses all of it, the port numbers
  included.
* An instance is **well formed** (`WellFormed`) when the ports are a proper port labelling of
  a simple connected graph, the start nodes are distinct, the team is the axis' (any `k` with
  `2 ≤ k ≤ n`, or `k = 2` on a graph of at least three nodes [Bhagat2025Deterministic]), the
  bound is at least `n` under `bound-n`, every wake-up round is `0` under a simultaneous start, and the graph
  is a tree (connected, `n - 1` edges) or bipartite when the topology says so.
* What an agent **perceives** in a round is its `View` (`viewCore`): the degree of its node,
  the label of its node and of its neighbours (labelled nodes; the label of node `v` is
  `v + 1`), the colour of the pebble on its node (`0`: none), and, by vision:
  `none` -- nothing of the other agents; `presence` -- whether some other agent is on a
  neighbouring node, not which one [Das2025Collisionfree]; `radius-1`/`radius-2` -- the ball of
  that radius, described by the port walks of length at most the radius: for each walk, the
  port by which it enters its last node, the degree and label of that node and whether another
  agent is on it, whether two walks end at the same node, and whether a port of the end of a
  walk leads to the end of another walk (so the induced subgraph with its port numbers and the
  agents on it, [Bhagat2025Deterministic]; the degrees of the nodes of the ball are slightly
  more than the induced subgraph shows).  Under every vision the view also holds the port by
  which the agent entered its node in its last move (`entry`; `none` before its first move):
  an agent that crosses an edge "learns the port q, through which it entered w"
  ([Das2025Collisionfree] §1.2, p. 2; hub task 187, finding E3: before 18 Nov 2026 the views
  under `none` and `presence` had no entry port).
* An **algorithm** (`CFAlgo`) is the number of pebble colours, the **oracle** that places at
  most one pebble on every node of every instance (it knows the graph, the team and the start
  nodes, not the wake-up rounds nor the bound: [Das2025Collisionfree] §1.2, p. 3, a placement is
  a function of `(G, v1, v2)`; `pebbles`, hub task 186, finding E1), and the
  common deterministic rule `act`: from what the agent was told (`Know`: the bound, or the map
  and its own start node) and the list of its views since its wake-up, the action of the
  round: stay, stop for good, or cross the edge of a port (a port the node does not have is a
  stay).  Memory and computation are unbounded: the rule reads the whole history.
* The **execution** (`run`) is synchronous: before its wake-up round an agent sleeps on its
  start node (and is seen there); in every later round every agent that has not stopped
  looks, appends its view to its history, and acts; all agents move at once.
* An algorithm **solves** an instance (`Solves`) when no two agents are ever on one node, the
  coverage holds (every agent visits every node, or every node is visited by some agent), and
  every agent stops -- at its start node in the settings with labelled nodes, which are the
  ones of [Czyzowicz2017Collisionfree], where every agent returns.
* The **measures**: `colours` is the number of pebble colours; `time` is the least `T` such
  that no agent moves after the round `T` counted from the later wake-up (`SettledBy`; the
  route length of [Czyzowicz2017Collisionfree]), when there is one (`timeBounded`), and `0`
  otherwise.  (Before 6 Nov 2026 the time was the least `T` with every agent *stopped*
  (`StoppedBy`), one round more than the paper's on the path of two nodes: the stop round was
  counted.  A solver stops every agent, so `StoppedBy T` gives `SettledBy T`
  (`settledBy_of_stoppedBy`), and every upper bound proved before still holds.)  `size` is
  `n`; `degree` the largest degree; `edges` the number of edges.  The team is the adversary's (`team`), not a measure of the algorithm:
  `agents` is `0`, and the survey records no bound on it; the team of a run is the team of the
  instance (`teamAt`, read by the shapes `…T` of `Formalization/TeamFromInstance.lean`).
  Memory is unbounded (`bits = 0`).

## What the model does not capture

* Only the values `dynamics = static`, `direction = undirected` and `timing = sync`, which
  every variant records, are assembled.
* Under `knowledge = bound-n` the model tells the agents a bound `N ≥ n`; the settings of
  [Das2025Collisionfree], whose agents know `n` itself (§1.2, p. 2), take `knowledge = exact-n`
  (hub task 186, finding E2: before 18 Nov 2026 they were read with `bound-n`, and their upper
  bounds were stated a little more strongly than the source's).
-/

namespace MobilityMatters.Assemble.CollisionFree

open MobilityMatters.Formalization

/-! ## The axes -/

inductive CFDynamics where
  | static
  deriving DecidableEq, Repr

inductive CFDirection where
  | undirected
  deriving DecidableEq, Repr

inductive CFTiming where
  | sync
  deriving DecidableEq, Repr

/-- The **node identifiers**: anonymous nodes, or labelled ones. -/
inductive CFNodeIds where
  | anonymous
  | labelled
  deriving DecidableEq, Repr

/-- The **team**: any number `k` of agents with `2 ≤ k ≤ n`, unknown to them, or two. -/
inductive CFTeam where
  | any
  | two
  deriving DecidableEq, Repr

/-- What must be **visited**: every node by every agent, or every node by some agent. -/
inductive CFCoverage where
  | each
  | team
  deriving DecidableEq, Repr

/-- The **knowledge** of the graph: nothing, an upper bound on `n`, `n` itself (hub task 186),
or a map with the agent's own start node. -/
inductive CFKnowledge where
  | none
  | boundN
  | exactN
  | map
  deriving DecidableEq, Repr

/-- The **vision** of the other agents. -/
inductive CFVision where
  | none
  | presence
  | radius1
  | radius2
  deriving DecidableEq, Repr

/-- The **help** of an oracle: nothing, or coloured pebbles. -/
inductive CFHelp where
  | none
  | pebbles
  deriving DecidableEq, Repr

/-- The **start**: the adversary wakes the agents, or all start together. -/
inductive CFStart where
  | delay
  | simultaneous
  deriving DecidableEq, Repr

/-- The **topology**: any connected graph, a tree, or a bipartite graph. -/
inductive CFTopology where
  | arbitrary
  | tree
  | bipartite
  deriving DecidableEq, Repr

def CFDynamics.id : CFDynamics → String | .static => "static"
def CFDirection.id : CFDirection → String | .undirected => "undirected"
def CFTiming.id : CFTiming → String | .sync => "sync"
def CFNodeIds.id : CFNodeIds → String | .anonymous => "anonymous" | .labelled => "labelled"
def CFTeam.id : CFTeam → String | .any => "any" | .two => "two"
def CFCoverage.id : CFCoverage → String | .each => "each" | .team => "team"
def CFKnowledge.id : CFKnowledge → String
  | .none => "none" | .boundN => "bound-n" | .exactN => "exact-n" | .map => "map"
def CFVision.id : CFVision → String
  | .none => "none" | .presence => "presence" | .radius1 => "radius-1" | .radius2 => "radius-2"
def CFHelp.id : CFHelp → String | .none => "none" | .pebbles => "pebbles"
def CFStart.id : CFStart → String | .delay => "delay" | .simultaneous => "simultaneous"
def CFTopology.id : CFTopology → String
  | .arbitrary => "arbitrary" | .tree => "tree" | .bipartite => "bipartite"

/-- The **axes** of a variant of the family. -/
structure CFAxes where
  dynamics : CFDynamics
  direction : CFDirection
  nodeIds : CFNodeIds
  timing : CFTiming
  team : CFTeam
  coverage : CFCoverage
  knowledge : CFKnowledge
  vision : CFVision
  help : CFHelp
  start : CFStart
  topology : CFTopology

/-- The **assumptions** of a variant, in the alphabetical order of the axis names: the
direction, the dynamics and the timing always (every variant records them), the other axes
when they depart from the weakest value (`each`, `none`, `none`, `anonymous`, `delay`, `any`,
`arbitrary`, `none`). -/
def axesToAssumptions (a : CFAxes) : Assumptions :=
  (if a.coverage = .each then [] else [("coverage", a.coverage.id)]) ++
  [("direction", a.direction.id), ("dynamics", a.dynamics.id)] ++
  (if a.help = .none then [] else [("help", a.help.id)]) ++
  (if a.knowledge = .none then [] else [("knowledge", a.knowledge.id)]) ++
  (if a.nodeIds = .anonymous then [] else [("node-ids", a.nodeIds.id)]) ++
  (if a.start = .delay then [] else [("start", a.start.id)]) ++
  (if a.team = .any then [] else [("team", a.team.id)]) ++
  [("timing", a.timing.id)] ++
  (if a.topology = .arbitrary then [] else [("topology", a.topology.id)]) ++
  (if a.vision = .none then [] else [("vision", a.vision.id)])

/-- The **goal** of the family: explore without collisions, scored by the time and by the
number of pebble colours. -/
inductive CFGoal where
  | explore
  deriving DecidableEq, Repr

/-- The goal of the family `collision-free-exploration`. -/
def collisionFreeGoal : CFGoal := .explore

/-! ## The graphs and the instances -/

/-- A **port-labelled graph**: `n` nodes, the degree of every node, the neighbour behind the
port `p` of a node (a junk value when `p` is not a port of the node), and the port `p` has at
that neighbour. -/
structure CFGraph where
  n : ℕ
  deg : Fin n → ℕ
  nbr : Fin n → ℕ → Fin n
  back : Fin n → ℕ → ℕ

/-- The end of a port walk from `v` (entered by the port `i`) and the port by which it enters
its last node; `none` when the walk uses a port the node does not have. -/
def CFGraph.walkEnd (g : CFGraph) : Fin g.n → ℕ → List ℕ → Option (Fin g.n × ℕ)
  | v, i, [] => some (v, i)
  | v, _, p :: ps => if p < g.deg v then g.walkEnd (g.nbr v p) (g.back v p) ps else none

/-- The node a port walk from `v` ends at. -/
def CFGraph.endNode (g : CFGraph) (v : Fin g.n) (w : List ℕ) : Option (Fin g.n) :=
  (g.walkEnd v 0 w).map Prod.fst

/-- The ports are a **proper port labelling** of a simple graph: the port at the other end
leads back, no loop, no two ports of a node lead to the same neighbour. -/
def CFGraph.PortsOk (g : CFGraph) : Prop :=
  (∀ v p, p < g.deg v →
    g.back v p < g.deg (g.nbr v p) ∧ g.nbr (g.nbr v p) (g.back v p) = v ∧
      g.back (g.nbr v p) (g.back v p) = p) ∧
  (∀ v p, p < g.deg v → g.nbr v p ≠ v) ∧
  (∀ v p q, p < g.deg v → q < g.deg v → g.nbr v p = g.nbr v q → p = q)

/-- The graph is **connected**: a port walk leads from every node to every node. -/
def CFGraph.Connected (g : CFGraph) : Prop :=
  ∀ u v : Fin g.n, ∃ w : List ℕ, g.endNode u w = some v

/-- The **simple graph under the port labelling** (6 Nov 2026): two nodes are adjacent when a
port of one of them leads to the other.  Its diameter is the parameter `D` of the survey. -/
def CFGraph.toSimpleGraph (g : CFGraph) : SimpleGraph (Fin g.n) :=
  SimpleGraph.fromRel fun u v => ∃ p, p < g.deg u ∧ g.nbr u p = v

/-- An **instance**: the graph, the team, the start nodes, the wake-up rounds and the bound on
`n` the agents are told. -/
structure CFInstance where
  g : CFGraph
  k : ℕ
  start : Fin k → Fin g.n
  wake : Fin k → ℕ
  bound : ℕ

/-- The **team condition**. -/
def TeamOk : CFTeam → CFInstance → Prop
  | .any, w => 2 ≤ w.k ∧ w.k ≤ w.g.n
  | .two, w => w.k = 2 ∧ 3 ≤ w.g.n

/-- The **topology condition**. -/
def TopologyOk : CFTopology → CFGraph → Prop
  | .arbitrary, _ => True
  | .tree, g => ∑ v, g.deg v + 2 = 2 * g.n
  | .bipartite, g => ∃ c : Fin g.n → Bool, ∀ v p, p < g.deg v → c (g.nbr v p) ≠ c v

/-- An instance is **well formed** for the axes. -/
def WellFormed (axes : CFAxes) (w : CFInstance) : Prop :=
  w.g.PortsOk ∧ w.g.Connected ∧ Function.Injective w.start ∧ TeamOk axes.team w ∧
    (axes.knowledge = .boundN → w.g.n ≤ w.bound) ∧
    (axes.start = .simultaneous → ∀ i, w.wake i = 0) ∧ TopologyOk axes.topology w.g

/-! ## What an agent perceives -/

/-- What an agent perceives of a node of its ball. -/
structure Cell where
  deg : ℕ
  label : ℕ
  occupied : Bool

/-- The **view** of an agent in a round. -/
structure View where
  deg : ℕ
  label : ℕ
  nbrLabels : List ℕ
  pebble : ℕ
  presence : Bool
  ball : List ℕ → Option (ℕ × Cell)
  same : List ℕ → List ℕ → Bool
  link : List ℕ → ℕ → List ℕ → Bool
  /-- The port by which the agent entered its node in its last move (`none` before its first
  move; hub task 187, finding E3). -/
  entry : Option ℕ

/-- The radius of the ball an agent sees. -/
def CFVision.radius : CFVision → Option ℕ
  | .radius1 => some 1
  | .radius2 => some 2
  | _ => Option.none

/-- The label of a node: `v + 1` with labelled nodes, `0` with anonymous ones. -/
def labelOf (ids : CFNodeIds) {n : ℕ} (v : Fin n) : ℕ :=
  match ids with
  | .labelled => v.val + 1
  | .anonymous => 0

/-- The **view** of an agent on node `v` of `g`, with the pebbles `peb`, the nodes `occ`
occupied by the *other* agents, and the port `e` by which the agent entered `v`. -/
def viewCore (ids : CFNodeIds) (vis : CFVision) (g : CFGraph) (peb : Fin g.n → ℕ)
    (v : Fin g.n) (occ : Fin g.n → Bool) (e : Option ℕ) : View where
  deg := g.deg v
  label := labelOf ids v
  nbrLabels := match ids with
    | .labelled => (List.range (g.deg v)).map (fun p => (g.nbr v p).val + 1)
    | .anonymous => []
  pebble := peb v
  presence := match vis with
    | .presence => decide (∃ p : Fin (g.deg v), occ (g.nbr v p) = true)
    | _ => false
  ball w := match vis.radius with
    | some r => if w.length ≤ r then
        (g.walkEnd v 0 w).map (fun x => (x.2, ⟨g.deg x.1, labelOf ids x.1, occ x.1⟩))
        else none
    | none => none
  same w w' := match vis.radius with
    | some r => decide (w.length ≤ r ∧ w'.length ≤ r ∧ (g.endNode v w).isSome ∧
        g.endNode v w = g.endNode v w')
    | none => false
  link w p w' := match vis.radius with
    | some r => decide (w.length ≤ r ∧ w'.length ≤ r ∧
        ∃ u, g.endNode v w = some u ∧ p < g.deg u ∧ g.endNode v w' = some (g.nbr u p))
    | none => false
  entry := e

/-! ## The algorithms -/

/-- A **map**: the graph, with nodes read as numbers, and the agent's own start node. -/
structure CFMap where
  n : ℕ
  deg : ℕ → ℕ
  nbr : ℕ → ℕ → ℕ
  back : ℕ → ℕ → ℕ
  me : ℕ

/-- What an agent is **told** before the start. -/
structure Know where
  bound : Option ℕ
  map : Option CFMap

/-- The **action** of an agent in a round. -/
inductive CFAction where
  | stay
  | stop
  | move (p : ℕ)

/-- An **algorithm**: the number of pebble colours, the oracle, and the common rule. -/
structure CFAlgo where
  colours : ℕ
  oracle : (w : CFInstance) → Fin w.g.n → ℕ
  act : Know → List View → CFAction

/-- An algorithm is **admissible** when its oracle uses at most its colours, and places no
pebble at all in a setting without help. -/
def Admissible (axes : CFAxes) (alg : CFAlgo) : Prop :=
  (∀ w v, alg.oracle w v ≤ alg.colours) ∧ (axes.help = .none → alg.colours = 0)

/-- What agent `i` is told. -/
def know (axes : CFAxes) (w : CFInstance) (i : Fin w.k) : Know where
  bound := match axes.knowledge with
    | .boundN => some w.bound
    | .exactN => some w.g.n
    | _ => none
  map := match axes.knowledge with
    | .map => some ⟨w.g.n, fun v => if h : v < w.g.n then w.g.deg ⟨v, h⟩ else 0,
        fun v p => if h : v < w.g.n then (w.g.nbr ⟨v, h⟩ p).val else 0,
        fun v p => if h : v < w.g.n then w.g.back ⟨v, h⟩ p else 0, (w.start i).val⟩
    | _ => none

/-! ## The execution -/

/-- The **state** of an agent: its node, its views since its wake-up, whether it has
stopped, and the port by which it entered its node in its last move (hub task 187). -/
structure AState (n : ℕ) where
  pos : Fin n
  hist : List View
  stopped : Bool
  entry : Option ℕ

/-- The nodes occupied by the agents other than `i`. -/
def occOf {n k : ℕ} (pos : Fin k → Fin n) (i : Fin k) (u : Fin n) : Bool :=
  decide (∃ j, j ≠ i ∧ pos j = u)

/-- The pebbles of the instance.  The oracle is shown the graph, the team and the start nodes
only: the wake-up rounds are replaced by `0` and the bound by `n` ([Das2025Collisionfree] §1.2,
p. 3: a pebble placement is a function of the instance `(G, v1, v2)`; hub task 186, finding E1:
an oracle that sees the schedule solves the class of Theorem 2.1 with one colour). -/
def pebbles (alg : CFAlgo) (w : CFInstance) : Fin w.g.n → ℕ :=
  alg.oracle { w with wake := fun _ => 0, bound := w.g.n }

/-- The node after the action. -/
def CFGraph.after (g : CFGraph) (v : Fin g.n) : CFAction → Fin g.n
  | .move p => if p < g.deg v then g.nbr v p else v
  | _ => v

/-- The state after an action, from node `v` entered by the port `e`, with the history `h`.
A move by a port of `v` records the port at the other end of the edge. -/
def applyAct (g : CFGraph) (v : Fin g.n) (e : Option ℕ) (h : List View) :
    CFAction → AState g.n
  | .stay => ⟨v, h, false, e⟩
  | .stop => ⟨v, h, true, e⟩
  | .move p => ⟨g.after v (.move p), h, false, if p < g.deg v then some (g.back v p) else e⟩

/-- The view of agent `i` when the agents are on the nodes `posf` and `i` entered its node by
the port `e`. -/
def viewAt (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (posf : Fin w.k → Fin w.g.n)
    (i : Fin w.k) (e : Option ℕ) : View :=
  viewCore axes.nodeIds axes.vision w.g (pebbles alg w) (posf i) (occOf posf i) e

/-- One **round**: every awake agent that has not stopped looks, appends its view and acts. -/
def step (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (t : ℕ)
    (s : Fin w.k → AState w.g.n) (i : Fin w.k) : AState w.g.n :=
  if t < w.wake i ∨ (s i).stopped = true then s i else
    let h := (s i).hist ++ [viewAt axes alg w (fun j => (s j).pos) i (s i).entry]
    applyAct w.g (s i).pos (s i).entry h (alg.act (know axes w i) h)

/-- The **execution**: the states of the agents at the start of every round. -/
def run (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) : ℕ → Fin w.k → AState w.g.n
  | 0 => fun i => ⟨w.start i, [], false, none⟩
  | t + 1 => step axes alg w t (run axes alg w t)

/-- The node of agent `i` at the start of round `t`. -/
def pos (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (t : ℕ) (i : Fin w.k) : Fin w.g.n :=
  (run axes alg w t i).pos

/-! ## The goal -/

/-- **No collision**: no two agents are ever on one node. -/
def NoCollision (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) : Prop :=
  ∀ t (i j : Fin w.k), i ≠ j → pos axes alg w t i ≠ pos axes alg w t j

/-- The **coverage**. -/
def Covers (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) : Prop :=
  match axes.coverage with
  | .each => ∀ (i : Fin w.k) (v : Fin w.g.n), ∃ t, pos axes alg w t i = v
  | .team => ∀ v : Fin w.g.n, ∃ t i, pos axes alg w t i = v

/-- Every agent **stops**, at its start node in the settings with labelled nodes
([Czyzowicz2017Collisionfree]: every agent returns). -/
def AllStop (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) : Prop :=
  ∀ i : Fin w.k, ∃ t, (run axes alg w t i).stopped = true ∧
    (axes.nodeIds = .labelled → pos axes alg w t i = w.start i)

/-- The algorithm **solves** the instance. -/
def Solves (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) : Prop :=
  NoCollision axes alg w ∧ Covers axes alg w ∧ AllStop axes alg w

/-- The later wake-up round. -/
def lastWake (w : CFInstance) : ℕ := Finset.univ.sup w.wake

/-- Every agent has stopped `T` rounds after the later wake-up. -/
def StoppedBy (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (T : ℕ) : Prop :=
  ∀ i, (run axes alg w (lastWake w + T) i).stopped = true

/-- **No agent moves after the round `T`** counted from the later wake-up: every agent is, in
every later round, where it is `T` rounds after the later wake-up.  The least such `T` is the
**route length** of [Czyzowicz2017Collisionfree] (Section 2: "`λ` does not move in any round
`r > l`"), which does not count the round in which the agents decide that they are done
(6 Nov 2026). -/
def SettledBy (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (T : ℕ) : Prop :=
  ∀ i s, pos axes alg w (lastWake w + T + s) i = pos axes alg w (lastWake w + T) i

open Classical in
/-- The **time**: the least `T` such that no agent moves after `T` rounds from the later
wake-up (`SettledBy`; `0` when there is none, and then `timeBounded` fails).  Until 6 Nov 2026
it was the least `T` with every agent stopped (`StoppedBy`), one round more than the paper's
route length. -/
noncomputable def time (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) : ℕ :=
  if h : ∃ T, SettledBy axes alg w T then Nat.find h else 0

/-! ## The assembler -/

/-- The **assembled model** of a variant of the family `collision-free-exploration`. -/
noncomputable def assemble (axes : CFAxes) (_goal : CFGoal) : Model where
  assumptions := axesToAssumptions axes
  World := { w : CFInstance // WellFormed axes w }
  Algo := { alg : CFAlgo // Admissible axes alg }
  goal alg w := Solves axes alg.1 w.1
  Solves alg w := Solves axes alg.1 w.1
  team w := w.1.k
  size w := w.1.g.n
  edges w := (∑ v, w.1.g.deg v) / 2
  degree w := Finset.univ.sup w.1.g.deg
  -- the **diameter** of the graph under the ports (6 Nov 2026)
  diameter w := graphDiameter w.1.g.toSimpleGraph
  agents _ := 0
  colours alg := alg.1.colours
  bits _ _ := 0
  time alg w := time axes alg.1 w.1
  timeBounded alg w := ∃ T, SettledBy axes alg.1 w.1 T
  teamAt _ w := w.1.k

/-- The assembled model carries the assumptions of the variant. -/
theorem assemble_assumptions (axes : CFAxes) (goal : CFGoal) :
    (assemble axes goal).assumptions = axesToAssumptions axes := rfl

/-- **The team of the run is the team of the instance** (option A of
`proof/team-from-instance-plan.md`): the program `act` is one rule for every team, told only the
bound or the map (`Know`), and the instance carries `k`. -/
theorem assemble_teamAt (axes : CFAxes) (goal : CFGoal) (alg : (assemble axes goal).Algo)
    (w : (assemble axes goal).World) :
    (assemble axes goal).teamAt alg w = (assemble axes goal).team w := rfl

/-! ## Basic facts about the execution -/

/-- A sleeping agent does not move. -/
theorem run_succ_of_asleep (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (t : ℕ)
    (i : Fin w.k) (h : t < w.wake i) : run axes alg w (t + 1) i = run axes alg w t i := by
  show step axes alg w t (run axes alg w t) i = _
  simp [step, h]

/-- A stopped agent stays stopped, where it is. -/
theorem run_succ_of_stopped (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (t : ℕ)
    (i : Fin w.k) (h : (run axes alg w t i).stopped = true) :
    run axes alg w (t + 1) i = run axes alg w t i := by
  show step axes alg w t (run axes alg w t) i = _
  simp [step, h]

theorem run_add_of_stopped (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (t : ℕ)
    (i : Fin w.k) (h : (run axes alg w t i).stopped = true) :
    ∀ s, run axes alg w (t + s) i = run axes alg w t i := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← Nat.add_assoc, run_succ_of_stopped axes alg w _ i (by rw [ih]; exact h), ih]

/-- **Stopped agents do not move**: when every agent has stopped `T` rounds after the later
wake-up, no agent moves after that round. -/
theorem settledBy_of_stoppedBy (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) {T : ℕ}
    (h : StoppedBy axes alg w T) : SettledBy axes alg w T := by
  intro i s
  unfold pos
  rw [run_add_of_stopped axes alg w _ i (h i) s]

/-- The time is at most every round after which no agent moves. -/
theorem time_le_of_settledBy (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) {T : ℕ}
    (h : SettledBy axes alg w T) : time axes alg w ≤ T := by
  classical
  unfold time; rw [dif_pos ⟨T, h⟩]; exact Nat.find_min' _ h

/-- The time of a time-bounded run is a round after which no agent moves. -/
theorem settledBy_time (axes : CFAxes) (alg : CFAlgo) (w : CFInstance)
    (h : ∃ T, SettledBy axes alg w T) : SettledBy axes alg w (time axes alg w) := by
  classical
  unfold time; rw [dif_pos h]; exact Nat.find_spec h

/-- The round of an awake agent that has not stopped. -/
theorem run_succ_of_awake (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (t : ℕ)
    (i : Fin w.k) (hw : w.wake i ≤ t) (hs : (run axes alg w t i).stopped = false) :
    run axes alg w (t + 1) i =
      applyAct w.g (run axes alg w t i).pos (run axes alg w t i).entry
        ((run axes alg w t i).hist ++
          [viewAt axes alg w (pos axes alg w t) i (run axes alg w t i).entry])
        (alg.act (know axes w i)
          ((run axes alg w t i).hist ++
            [viewAt axes alg w (pos axes alg w t) i (run axes alg w t i).entry])) := by
  show step axes alg w t (run axes alg w t) i = _
  have h1 : ¬ t < w.wake i := by omega
  simp only [step, h1, hs, false_or, Bool.false_eq_true, ite_false]
  rfl

/-! ## The view depends only on the ball -/

/-- The nodes an agent on `v` can see: the ends of the port walks of length at most the
radius, or the node and its neighbours under `presence`. -/
def Seen (vis : CFVision) (g : CFGraph) (v : Fin g.n) (u : Fin g.n) : Prop :=
  match vis.radius with
  | some r => ∃ w : List ℕ, w.length ≤ r ∧ g.endNode v w = some u
  | none => vis = .presence ∧ ∃ p, p < g.deg v ∧ g.nbr v p = u

/-- **The view depends on the other agents only through the nodes the agent sees.** -/
theorem viewCore_congr (ids : CFNodeIds) (vis : CFVision) (g : CFGraph) (peb : Fin g.n → ℕ)
    (v : Fin g.n) (occ occ' : Fin g.n → Bool) (e : Option ℕ)
    (h : ∀ u, Seen vis g v u → occ u = occ' u) :
    viewCore ids vis g peb v occ e = viewCore ids vis g peb v occ' e := by
  unfold viewCore
  congr 1
  · cases vis <;> simp only
    unfold Seen at h
    simp only [CFVision.radius] at h
    apply decide_congr_of_iff
    constructor
    · rintro ⟨p, hp⟩; exact ⟨p, by rw [← h _ ⟨trivial, p.1, p.2, rfl⟩]; exact hp⟩
    · rintro ⟨p, hp⟩; exact ⟨p, by rw [h _ ⟨trivial, p.1, p.2, rfl⟩]; exact hp⟩
  · funext w
    cases hr : vis.radius with
    | none => rfl
    | some r =>
      simp only
      split_ifs with hl
      · cases he : g.walkEnd v 0 w with
        | none => rfl
        | some x =>
          simp only [Option.map_some]
          have hs : Seen vis g v x.1 := by
            unfold Seen; rw [hr]
            exact ⟨w, hl, by simp [CFGraph.endNode, he]⟩
          rw [h _ hs]
      · rfl
where
  decide_congr_of_iff {p q : Prop} [Decidable p] [Decidable q] (hpq : p ↔ q) :
      decide p = decide q := by
    simp [hpq]

end MobilityMatters.Assemble.CollisionFree
