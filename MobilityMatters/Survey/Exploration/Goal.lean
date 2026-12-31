module

public import MobilityMatters.Basic
public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Graphs.Agents
public import MobilityMatters.Graphs.Dynamics
public import MobilityMatters.Problems.Exploration
public import MobilityMatters.Specs.Graphs
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/Exploration/Models.lean`.
-/

/-!
# The family `exploration`: the goal and the measures

The survey's family `exploration` is *graph exploration by a single agent*
(`data/problems/exploration.json`): one agent is put down on a node `s` of an unknown
**anonymous**, **port-labelled** graph `G` with `n` nodes and maximum degree `Δ`, it walks
from node to node along **edges**, and it must **visit every node**.  What the family asks
is not *whether* the task is solvable but *how much* the agent must remember and how long
it must walk; the two **measures** are the **time** (the number of **moves**, i.e. of edge
traversals, until every node has been visited; for periodic exploration, the **period**)
and the **memory** (the number of **bits** of the agent's state; the number of **pebbles**
is counted separately).

The family has one goal axis, the survey's `termination` axis, with the values `return`,
`stop` and `perpetual`, and the variant `designer-ports` asks for the *periodic* reading of
`perpetual` ("every node is visited infinitely often", measured by its period).  The
requirements themselves are the shared predicates of `MobilityMatters.Problems`
(`ExploreReturn`, `ExploreStop`, `ExplorePerpetual`, `ExploreInfinitelyOften`), which the
family `exploration-recolourable` uses as well; the definitions below are the family's
names for them, and each of them *is* that predicate (`GoalReturn_iff` and its siblings
hold by `rfl`).  The variant `memoryless-pebbles` states its goal in the older terms of
maze search -- every **edge** has been traversed -- and that fifth requirement is
`GoalEdgeExploration` below.  The family has **no detection axis**: the agent is alone on
the graph, so there is nobody to announce anything, and the difference between the
variants is what the agent is *told* before it starts (the `knowledge` axis), not what it
may learn later.

The file is written on top of the layers that every model shares:

* `MobilityMatters.Common.Goals` gives the temporal vocabulary (`Exploration`,
  `PerpetualExploration`, `Terminating`), and the file below shows that the goals of the
  family are exactly those predicates read on the agent's walk;
* `MobilityMatters.Common.Round` gives the Look–Compute–Move engine, and the file below
  reads the goals on the walk of an entity in an **execution** of that engine;
* `MobilityMatters.Common.Memory` gives the measure of the **memory**, `Common.bits`,
  which the family uses as it is.

## The variants, their assumptions, and the component of each

Every value of every axis of the family is defined **once**, at the most general layer it
makes sense at, and the table below says where it lives.  `PENDING` means that the
component does not exist yet and names the layer file it will come from.

| variant | its assumptions (`data/problems/exploration.json`) | the Lean component of each |
|---|---|---|
| `perpetual` | dynamics=static, direction=undirected, termination=perpetual | `Graphs.Static`, `Graphs.Undirected`, `Problems.ExplorePerpetual` (`GoalPerpetual` here) |
| `stop` | dynamics=static, direction=undirected, termination=stop | `Graphs.Static`, `Graphs.Undirected`, `Problems.ExploreStop` (`GoalStop` here) |
| `known-n` | dynamics=static, direction=undirected, knowledge=bound-n, termination=stop | `Graphs.Static`, `Graphs.Undirected`, `Problems.KnowsBoundN`, `Problems.ExploreStop` |
| `randomized` | dynamics=static, direction=undirected, knowledge=bound-n, algorithm=randomized, termination=stop | `Graphs.Static`, `Graphs.Undirected`, `Problems.KnowsBoundN`, `Graphs.RandomizedStep`, `Problems.ExploreStop`; the **success probability** ("stops correctly with constant probability", [Aleliunas1979Random]) is **PENDING** (no probability layer exists; it would come with the model file) |
| `one-pebble` | dynamics=static, direction=undirected, markers=one-pebble, termination=stop | `Graphs.Static`, `Graphs.Undirected`, `Problems.OnePebble`, `Problems.ExploreStop` |
| `pebbles` | dynamics=static, direction=undirected, markers=pebbles, termination=return (by the title) | `Graphs.Static`, `Graphs.Undirected`, `Problems.Pebbles`, `Problems.ExploreReturn` |
| `memoryless-pebbles` | dynamics=static, direction=undirected, markers=pebbles, termination=perpetual | `Graphs.Static`, `Graphs.Undirected`, `Problems.Pebbles`, `Problems.ExplorePerpetual`; the one-state agent is `Problems.ObliviousAgent` / `Problems.FiniteAgent`; this variant's goal is **edge** exploration, `GoalEdgeExploration` here |
| `trees-perpetual` | dynamics=static, direction=undirected, termination=perpetual, topology=tree | `Graphs.Static`, `Graphs.Undirected`, `Problems.ExplorePerpetual`, `Graphs.IsTreeTopology` |
| `trees-stop` | dynamics=static, direction=undirected, termination=stop, topology=tree | `Graphs.Static`, `Graphs.Undirected`, `Problems.ExploreStop`, `Graphs.IsTreeTopology` |
| `trees-return` | dynamics=static, direction=undirected, termination=return (by the title), topology=tree | `Graphs.Static`, `Graphs.Undirected`, `Problems.ExploreReturn`, `Graphs.IsTreeTopology` |
| `designer-labels` | dynamics=static, direction=undirected, advice=labels, termination=stop | `Graphs.Static`, `Graphs.Undirected`, `Problems.SomeLabelling`, `Problems.ExploreStop` |
| `designer-ports` | dynamics=static, direction=undirected, advice=ports, termination=perpetual | `Graphs.Static`, `Graphs.Undirected`, `Problems.SomePortNumbering`, `Problems.ExplorePerpetual`; the **period** measure is `PeriodicWithin` here |
| `directed-pebble` | dynamics=static, direction=directed, markers=one-pebble, termination=stop | `Graphs.Static`, `Graphs.StronglyConnected`, `Problems.OnePebble`, `Problems.ExploreStop` |
| `directed-pebble-known-n` | dynamics=static, direction=directed, knowledge=bound-n, markers=one-pebble, termination=stop | `Graphs.Static`, `Graphs.StronglyConnected`, `Problems.KnowsBoundN`, `Problems.OnePebble`, `Problems.ExploreStop` |
| `directed-labelled` | dynamics=static, direction=directed, node-ids=labelled, termination=stop | `Graphs.Static`, `Graphs.StronglyConnected`, `Graphs.LabelledNodes`, `Problems.ExploreStop` |
| `dynamic-ring` | dynamics=1-interval, direction=undirected, termination=perpetual, topology=ring | `Graphs.OneIntervalConnected`, `Graphs.Undirected`, `Problems.ExplorePerpetual`, `Graphs.IsRing`; the walk must follow the edges of the round, `Specs.MovesAlongEdges` |
| `temporal-offline` | dynamics=1-interval, direction=undirected, knowledge=map, termination=perpetual | `Graphs.OneIntervalConnected`, `Graphs.Undirected`, `Problems.KnowsMap`, `Problems.ExplorePerpetual`; the walk must follow the edges of the round, `Specs.MovesAlongEdges` |

### What is still missing (PENDING), and where it will come from

| what | why it is needed | the layer file it will come from |
|---|---|---|
| the Look–Compute–Move **system of a single agent on a port-labelled graph**: the **view** (the degree of the node, the port by which the agent entered it) and the **action** (the port to leave by, or to stop) | the goals are read on the walk of an execution of the engine, and the engine needs a system for the family | `MobilityMatters/Graphs/AgentsRound.lean` (layer 1): the file now exists, with `Graphs.AgentsRound.PortGraph`, `AgentSnap` (the view), `AgentAct` (stay, leave by a port, terminate) and `agentSystem`; it is being written in parallel and does not compile yet, so the family does not depend on it here |
| the **memory axis** (`bits`, `colours`) as a constraint on the algorithm | the measure of the memory of the family | `MobilityMatters/Common/Memory.lean` (layer 0): **done**, and the family uses its `Common.bits` |
| the **model** of each variant (`model_perpetual`, `model_stop`, ...): the type of instances, the type of algorithms, the goal, and the four measures `agents`, `colours`, `bits`, `time` of `MobilityMatters.Formalization.Framework` | the obligations of the family (`Claims.exploration`) are statements over such a model | `MobilityMatters/Survey/Exploration/<Variant>.lean` (layer 2) |
| the **success probability** of the randomized variant | the variant asks the agent to stop *correctly with constant probability* | with the model of the variant; there is no probability layer yet |
| the **number of pebbles** and the **period** as measures of the framework's `Model` | the framework measures `agents`, `colours`, `bits` and `time`, but the family also measures the pebbles and the period | with the models of the variants `pebbles`, `memoryless-pebbles` and `designer-ports` |

## What is proved here

* the five goals of the family, and that each of the four termination goals is the shared
  predicate of `MobilityMatters.Problems` (`GoalReturn_iff` and its siblings) and the goal
  of the atlas axis at that value (`GoalReturn_eq_axis` and its siblings);
* that the goals are ordered as the atlas orders the `termination` axis: with return
  implies with stop implies perpetual, and the periodic goal implies the perpetual one;
* that the goals of the family are the goals of `MobilityMatters.Common.Goals` read on the
  agent's walk (`goalPerpetual_iff_exploration` and its siblings);
* the **measures**: the exploration time (`coverTime`), the halting time (`stopTime`), the
  memory in bits (`Common.bits`, of `Common/Memory.lean`), the number of pebbles in use
  (`pebblesInUse`), and the period of a periodic exploration (`PeriodicWithin`);
* **sanity**: every goal is met on the trivial one-node instance, and every goal fails on
  some walk, so no goal is vacuous.
-/

namespace MobilityMatters.Survey.Exploration

open Classical
open MobilityMatters.Common
open MobilityMatters.Problems

variable {V : Type*}

/-! ## The walk of the agent -/

/-- A **walk** of the exploring agent: the node it occupies in each round.  The family
`exploration` has a single agent, so a run of the family is a walk on the graph, exactly as
in `MobilityMatters.Problems`. -/
abbrev AgentWalk (V : Type*) := ℕ → V

/-! ## The goals of the family, one per goal variant

The `termination` axis of the family has the values `return`, `stop` and `perpetual`; the
variant `designer-ports` asks for the periodic reading of `perpetual`, in which every node
is visited infinitely often and the run is measured by its **period**.  The four
requirements below are the family's names for the shared predicates of
`MobilityMatters.Problems`; each of them *is* that predicate. -/

/-- **Exploration with return** (the `termination = return` goal): the agent visits every
node and then halts at its **start node** `s`.  This is the strongest of the three
requirements of the atlas ([Fraigniaud2005Automaton], §1, and [Diks2004Tree]). -/
def GoalReturn (w : AgentWalk V) : Prop := ExploreReturn w

/-- **Exploration with stop** (the `termination = stop` goal): the agent visits every node
and then halts, at any node.  Also called *terminating exploration* ([Dieudonne2012Tokens]). -/
def GoalStop (w : AgentWalk V) : Prop := ExploreStop w

/-- **Perpetual exploration** (the `termination = perpetual` goal): every node is visited
at least once, and the agent never has to stop ([Fraigniaud2005Automaton]). -/
def GoalPerpetual (w : AgentWalk V) : Prop := ExplorePerpetual w

/-- **Periodic exploration**: every node is visited infinitely often.  This is the
*strong* reading of `termination = perpetual`, used by the variant `designer-ports`, whose
measure is the **period** ([Ilcinkas2008Ports], [Czyzowicz2012Periodic]). -/
def GoalPeriodic (w : AgentWalk V) : Prop := ExploreInfinitelyOften w

/-- The goal of the family for the `termination = return` value is the shared predicate
`Problems.ExploreReturn`. -/
theorem GoalReturn_iff {w : AgentWalk V} : GoalReturn w ↔ ExploreReturn w := Iff.rfl

/-- The goal of the family for the `termination = stop` value is the shared predicate
`Problems.ExploreStop`. -/
theorem GoalStop_iff {w : AgentWalk V} : GoalStop w ↔ ExploreStop w := Iff.rfl

/-- The goal of the family for the `termination = perpetual` value is the shared predicate
`Problems.ExplorePerpetual`. -/
theorem GoalPerpetual_iff {w : AgentWalk V} : GoalPerpetual w ↔ ExplorePerpetual w := Iff.rfl

/-- The periodic goal of the family is the shared predicate
`Problems.ExploreInfinitelyOften`. -/
theorem GoalPeriodic_iff {w : AgentWalk V} : GoalPeriodic w ↔ ExploreInfinitelyOften w := Iff.rfl

/-- The goal of the family for the `termination = return` value is the goal of the atlas
axis `Problems.Termination` at that value. -/
theorem GoalReturn_eq_axis {w : AgentWalk V} :
    GoalReturn w ↔ (Termination.return_ : Termination).goal w := Iff.rfl

/-- The goal of the family for the `termination = stop` value is the goal of the atlas
axis `Problems.Termination` at that value. -/
theorem GoalStop_eq_axis {w : AgentWalk V} :
    GoalStop w ↔ (Termination.stop : Termination).goal w := Iff.rfl

/-- The goal of the family for the `termination = perpetual` value is the goal of the
atlas axis `Problems.Termination` at that value. -/
theorem GoalPerpetual_eq_axis {w : AgentWalk V} :
    GoalPerpetual w ↔ (Termination.perpetual : Termination).goal w := Iff.rfl

/-! ### Edge exploration: the goal of the variant `memoryless-pebbles`

The variant `memoryless-pebbles` states its goal in the older terms of maze search: its
statement says that "exploration is complete when every edge has been traversed at least
once" ([Pattanayak2024Memoryless]).  The requirement is therefore a *stronger* one than
the exploration of the nodes, and it is the only goal of the family that mentions the
edges. -/

/-- The agent traverses the **edge** `uv` at the round `t`: the edge is there, the agent
is at one of its ends in the round `t` and at the other end in the round `t + 1`. -/
def TraversesEdge (G : SimpleGraph V) (w : AgentWalk V) (t : ℕ) (u v : V) : Prop :=
  G.Adj u v ∧ ((w t = u ∧ w (t + 1) = v) ∨ (w t = v ∧ w (t + 1) = u))

/-- **Edge exploration**: every edge of the graph has been traversed at least once.  This
is the goal of the variant `memoryless-pebbles` ([Pattanayak2024Memoryless]). -/
def GoalEdgeExploration (G : SimpleGraph V) (w : AgentWalk V) : Prop :=
  ∀ u v, G.Adj u v → ∃ t, TraversesEdge G w t u v

/-- Edge exploration implies exploration of the nodes, as soon as every node has a
neighbour: to traverse an edge the agent has to stand on one of its ends. -/
theorem goalEdgeExploration_perpetual {G : SimpleGraph V} {w : AgentWalk V}
    (hne : ∀ v, ∃ u, G.Adj u v) (h : GoalEdgeExploration G w) : GoalPerpetual w := by
  intro v
  obtain ⟨u, hu⟩ := hne v
  obtain ⟨t, ht⟩ := h u v hu
  rcases ht with ⟨-, h1 | h1⟩
  · exact ⟨t + 1, h1.2⟩
  · exact ⟨t, h1.1⟩

/-! ### The goals are ordered as the atlas orders the requirement -/

/-- **With return implies with stop**: an agent that comes back to its start node has
stopped there. -/
theorem GoalReturn.imp_stop {w : AgentWalk V} (h : GoalReturn w) : GoalStop w :=
  ExploreReturn.stop h

/-- **With stop implies perpetual**: an agent that has visited every node and stopped has
visited every node. -/
theorem GoalStop.imp_perpetual {w : AgentWalk V} (h : GoalStop w) : GoalPerpetual w :=
  ExploreStop.perpetual h

/-- **With return implies perpetual**, in one step. -/
theorem GoalReturn.imp_perpetual {w : AgentWalk V} (h : GoalReturn w) : GoalPerpetual w :=
  h.imp_stop.imp_perpetual

/-- **The atlas order on the requirement is sound**: an algorithm that meets a stronger
requirement meets every weaker one.  This is `Problems.Termination.goal_anti`, read on the
goals of this file. -/
theorem goal_anti {a b : Termination} (h : AtlasAxis.AssumesLess a b) (w : AgentWalk V) :
    a.goal w → b.goal w :=
  Termination.goal_anti h w

/-! ### The goals in the vocabulary of `MobilityMatters.Common.Goals` -/

/-- The perpetual goal of the family is the exploration goal of `Common.Goals`, read on
the agent's walk: every node is visited at least once. -/
theorem goalPerpetual_iff_exploration {w : AgentWalk V} :
    GoalPerpetual w ↔ Goals.Exploration w (fun cfg v => cfg = v) := Iff.rfl

/-- The periodic goal of the family is the perpetual exploration goal of `Common.Goals`,
read on the agent's walk: every node is visited infinitely often. -/
theorem goalPeriodic_iff_perpetualExploration {w : AgentWalk V} :
    GoalPeriodic w ↔ Goals.PerpetualExploration w (fun cfg v => cfg = v) := Iff.rfl

/-- The stopping goal of the family visits every node. -/
theorem goalStop_exploration {w : AgentWalk V} (h : GoalStop w) :
    Goals.Exploration w (fun cfg v => cfg = v) := by
  intro v
  obtain ⟨T, hcov, -⟩ := h
  obtain ⟨t, -, ht⟩ := hcov v
  exact ⟨t, ht⟩

/-- The stopping goal of the family **terminates**: from some round on the agent never
moves again, which is the terminating goal of `Common.Goals` read on the walk. -/
theorem goalStop_terminating {w : AgentWalk V} (h : GoalStop w) :
    ∃ T, Goals.Terminating w (fun cfg (_ : Unit) => cfg = w T) (fun _ => True) := by
  obtain ⟨T, -, hhalt⟩ := h
  refine ⟨T, ?_⟩
  refine Exists.intro T ⟨?_, trivial⟩
  intro t ht x
  exact hhalt t ht

/-- The stopping goal of the family visits every node *and* terminates: it is the
terminating exploration goal of `Common.Goals` read on the walk. -/
theorem goalStop_terminatingExploration {w : AgentWalk V} (h : GoalStop w) :
    Goals.Exploration w (fun cfg v => cfg = v) ∧
      ∃ T, Goals.Terminating w (fun cfg (_ : Unit) => cfg = w T) (fun _ => True) := by
  obtain ⟨T, hcov, hhalt⟩ := h
  refine ⟨?_, T, ?_⟩
  · intro v
    obtain ⟨t, -, ht⟩ := hcov v
    exact ⟨t, ht⟩
  · refine Exists.intro T ⟨?_, trivial⟩
    intro t ht x
    exact hhalt t ht

/-- The returning goal of the family terminates **at its start node**. -/
theorem goalReturn_terminating {w : AgentWalk V} (h : GoalReturn w) :
    ∃ T, Goals.Terminating w (fun cfg (_ : Unit) => cfg = w T) (fun cfg => cfg = w 0) := by
  obtain ⟨T, -, hhalt, hback⟩ := h
  refine ⟨T, ?_⟩
  refine Exists.intro T ⟨?_, ?_⟩
  · intro t ht x
    exact hhalt t ht
  · exact hback

/-! ## The goals on an execution of the Look–Compute–Move engine

`MobilityMatters.Common.Round` produces an `Execution`: a sequence of configurations, a
round schedule and the adversary's choices.  The goals of the family are read on the
**walk** of the agent in such an execution. -/

/-- The **walk** of the entity `i` in an execution of the Look–Compute–Move engine: the
position it occupies in each round. -/
def ExecutionWalk {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (i : ι) : ℕ → sys.Pos :=
  fun t => (e.conf t i).1.1

/-- The **goal of the family**, read on the walk of the entity `i` in an execution. -/
def ExecutionExplores {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (i : ι) : Prop :=
  GoalPerpetual (ExecutionWalk e i)

/-- An entity that the scheduler does not activate keeps its position: its walk is
constant from that round on. -/
theorem ExecutionWalk_inactive {ι : Type*} {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} {e : Execution sys alg} {t : ℕ} {i : ι}
    (hi : i ∉ e.sched t) : ExecutionWalk e i (t + 1) = ExecutionWalk e i t :=
  congrArg (fun c => c.1.1) (e.inactive_unchanged hi)

/-! ### A trivial execution

A toy Look–Compute–Move system: one agent, one node, and an agent that never moves.  It
is the trivial instance of the family, on which every goal is met. -/

/-- The trivial system: a single agent on a single node, with no light and no view. -/
def trivialSystem : System Unit where
  Pos := Fin 1
  Light := Unit
  Snap := Unit
  Act := Unit
  Adv := Unit
  look := fun _ _ _ => ()
  move := fun _ c _ _ => (c ()).1

/-- The trivial algorithm: the agent does nothing, in every round. -/
def trivialAlg : Algorithm trivialSystem Unit where
  init := ()
  initLight := ()
  compute := fun _ _ => ((), (), ())

/-- The trivial execution: in every round the agent is activated and stays on its node. -/
def trivialExec : Execution trivialSystem trivialAlg where
  conf := fun _ _ => (((0 : Fin 1), ()), ())
  sched := fun _ => Set.univ
  adv := fun _ => ()
  step_eq := by
    intro t
    funext i
    simp [step, trivialSystem, trivialAlg]

/-- In the trivial execution the agent never moves: its walk is constant. -/
theorem trivialExec_walk (t : ℕ) : ExecutionWalk trivialExec () t = (0 : Fin 1) := rfl

/-- The trivial execution meets the perpetual goal of the family. -/
theorem trivialExec_explores : ExecutionExplores trivialExec () := by
  intro v
  refine ⟨0, ?_⟩
  have h : v = (0 : Fin 1) := Fin.ext (by omega)
  subst h
  rfl

/-! ## The measures of the family

The survey measures the family by two quantities: the **time** (the number of **moves**,
i.e. of edge traversals, until every node is visited; for periodic exploration, the
**period**) and the **memory** (the number of **bits** of the agent's state; the number of
**pebbles** is counted separately). -/

/-! ### Time -/

/-- The **exploration time**: the number of moves the agent makes until every node of the
graph has been visited.  The hypothesis is the promise that such a round exists. -/
noncomputable abbrev coverTime (w : AgentWalk V) (h : ∃ T, CoversBy w T) : ℕ :=
  Measures.firstTime (P := fun t => CoversBy w t) (c := fun t => t) h

/-- The exploration time is a round by which every node has been visited. -/
theorem coverTime_spec {w : AgentWalk V} {h : ∃ T, CoversBy w T} :
    CoversBy w (coverTime w h) :=
  Measures.firstTime_spec (P := fun t => CoversBy w t) (c := fun t => t) (h := h)

/-- The exploration time is the *least* round by which every node has been visited. -/
theorem coverTime_min {w : AgentWalk V} {h : ∃ T, CoversBy w T} {t : ℕ} (ht : CoversBy w t) :
    coverTime w h ≤ t :=
  Measures.firstTime_le (P := fun t => CoversBy w t) (c := fun t => t) (h := h) ht

/-- On a finite graph, a perpetual exploration has an exploration time: the agent cannot
visit all the nodes without a last visit. -/
theorem exists_coverTime [Fintype V] {w : AgentWalk V} (h : GoalPerpetual w) :
    ∃ T, CoversBy w T := by
  classical
  refine ⟨∑ v : V, Nat.find (h v), fun v => ⟨Nat.find (h v), ?_, Nat.find_spec (h v)⟩⟩
  have hle : Nat.find (h v) ≤ ∑ x : V, Nat.find (h x) := by
    have h1 : Nat.find (h v) ≤ Finset.univ.sum (fun x => Nat.find (h x)) := by
      exact Finset.single_le_sum (s := (Finset.univ : Finset V)) (f := fun x => Nat.find (h x))
        (fun i _ => Nat.zero_le _) (Finset.mem_univ v)
    simpa using h1
  exact hle

/-- The **halting time**: the number of moves the agent makes before it has visited every
node and stopped for good.  The hypothesis is the promise that the agent stops. -/
noncomputable abbrev stopTime (w : AgentWalk V) (h : ∃ T, CoversBy w T ∧ HaltsAt w T) : ℕ :=
  Measures.firstTime (P := fun t => CoversBy w t ∧ HaltsAt w t) (c := fun t => t) h

/-- At the halting time the agent has visited every node and never moves again. -/
theorem stopTime_spec {w : AgentWalk V} {h : ∃ T, CoversBy w T ∧ HaltsAt w T} :
    CoversBy w (stopTime w h) ∧ HaltsAt w (stopTime w h) :=
  Measures.firstTime_spec (P := fun t => CoversBy w t ∧ HaltsAt w t) (c := fun t => t) (h := h)

/-- The exploration time is no later than the halting time: the agent cannot have
finished exploring before it has finished walking. -/
theorem coverTime_le_stopTime {w : AgentWalk V} {h : ∃ T, CoversBy w T ∧ HaltsAt w T}
    (hc : ∃ T, CoversBy w T) : coverTime w hc ≤ stopTime w h :=
  coverTime_min (h := hc) (stopTime_spec (h := h)).1

/-! ### Period -/

/-- **Periodic exploration with period `p`**: in every window of `p + 1` consecutive rounds,
every node is visited.  The survey measures a periodic exploration by its period
([Ilcinkas2008Ports], [Czyzowicz2012Periodic]). -/
def PeriodicWithin (w : AgentWalk V) (p : ℕ) : Prop :=
  ∀ t v, ∃ t', t ≤ t' ∧ t' ≤ t + p ∧ w t' = v

/-- A periodic exploration is a perpetual one: every node is visited at least once. -/
theorem periodicWithin_perpetual {w : AgentWalk V} {p : ℕ} (h : PeriodicWithin w p) :
    GoalPerpetual w := by
  intro v
  obtain ⟨t', -, -, ht'⟩ := h 0 v
  exact ⟨t', ht'⟩

/-- A periodic exploration is a perpetual one in the strong sense: every node is visited
infinitely often. -/
theorem periodicWithin_periodic {w : AgentWalk V} {p : ℕ} (h : PeriodicWithin w p) :
    GoalPeriodic w := by
  intro v t
  obtain ⟨t', hle, -, ht'⟩ := h t v
  exact ⟨t', hle, ht'⟩

/-! ### Memory

The **memory** of the family is the number of **bits** of the agent's state.  The measure
is `MobilityMatters.Common.Memory.bits`, defined once in `Common/Memory.lean`: the least
`k` with `|S| ≤ 2 ^ k` bits for a state type `S` (`Common.bits_le_iff`).  The family
uses it as follows. -/

/-- More states means more memory. -/
theorem memory_mono {S T : Type*} [Fintype S] [Fintype T]
    (h : Fintype.card S ≤ Fintype.card T) :
    Common.bits (S := S) ≤ Common.bits (S := T) :=
  Nat.clog_mono_right 2 h

/-- A **memoryless agent** -- one with a single state -- uses no bits at all: this is
the agent of the variant `memoryless-pebbles`, whose result is "0 bits, 2 pebbles"
([Pattanayak2024Memoryless]). -/
theorem memory_of_memoryless_agent : Common.bits (S := Unit) = 0 :=
  Common.bits_unit

/-! ### Pebbles -/

/-- The **number of pebbles in use**: the total number of markers lying on the nodes of
the graph.  The survey counts the pebbles separately from the memory
([Fraigniaud2006Reduced], [Disser2019Pebbles]). -/
noncomputable def pebblesInUse [Fintype V] (peb : V → ℕ) : ℕ := ∑ v, peb v

/-- The budget of the `markers = pebbles` assumption is exactly a bound on the measure:
the agent carries at most `p` pebbles. -/
theorem pebblesInUse_le_iff [Fintype V] (p : ℕ) (peb : V → ℕ) :
    pebblesInUse peb ≤ p ↔ Pebbles p peb := Iff.rfl

/-- With one pebble the agent uses at most one marker. -/
theorem pebblesInUse_le_one [Fintype V] (peb : V → Bool) (h : OnePebble peb) :
    pebblesInUse (fun v => if peb v then 1 else 0) ≤ 1 := by
  classical
  have h' : Pebbles 1 (fun v => if peb v then 1 else 0) := (onePebble_iff peb).mp h
  exact (pebblesInUse_le_iff 1 _).mp h'

/-! ## Sanity: the goals can be met, and they are not vacuous -/

/-- The **trivial instance** of the family: the graph with a single node, and the agent
that stays on it. -/
def trivialWalk : AgentWalk (Fin 1) := fun _ => 0

/-- The **two-node graph**: the single edge between the two nodes. -/
def twoNodeGraph : SimpleGraph (Fin 2) := SimpleGraph.fromRel fun x y => x ≠ y

/-- The trivial walk meets the goal of the variant `memoryless-pebbles` (edge
exploration): the one-node graph has no edge to traverse. -/
theorem trivialWalk_edgeExploration :
    GoalEdgeExploration (SimpleGraph.fromRel fun x y : Fin 1 => x ≠ y) trivialWalk := by
  intro u v hu
  have huv : u = v := Fin.ext (by omega)
  subst huv
  exact False.elim (hu.1 rfl)

/-- The trivial walk meets the goal of the variant `pebbles` (exploration with return). -/
theorem trivialWalk_return : GoalReturn trivialWalk := by
  refine ⟨0, ?_, ?_, rfl⟩
  · intro v
    refine ⟨0, le_rfl, ?_⟩
    have h : v = (0 : Fin 1) := Fin.ext (by omega)
    subst h
    rfl
  · intro t ht
    rfl

/-- The trivial walk meets the goal of the variant `stop`. -/
theorem trivialWalk_stop : GoalStop trivialWalk := by
  obtain ⟨T, hcov, hhalt⟩ := trivialWalk_return
  exact ⟨T, hcov, hhalt.1⟩

/-- The trivial walk meets the goal of the variant `perpetual`. -/
theorem trivialWalk_perpetual : GoalPerpetual trivialWalk := by
  intro v
  refine ⟨0, ?_⟩
  have h : v = (0 : Fin 1) := Fin.ext (by omega)
  subst h
  rfl

/-- The trivial walk meets the goal of the variant `designer-ports` (periodic
exploration). -/
theorem trivialWalk_periodic : GoalPeriodic trivialWalk := by
  intro v t
  refine ⟨t, le_rfl, ?_⟩
  have h : v = (0 : Fin 1) := Fin.ext (by omega)
  subst h
  rfl

/-- The agent that never leaves its start node: on the two-node graph it visits only one
node, so it meets none of the goals. -/
def stuckWalk : AgentWalk (Fin 2) := fun _ => 0

/-- The stuck agent does not meet the goal of the variant `stop`: it never visits the
second node, so it never knows that it has explored. -/
theorem stuckWalk_not_stop : ¬ GoalStop stuckWalk := by
  rintro ⟨T, hcov, -⟩
  obtain ⟨t, -, ht⟩ := hcov 1
  have hne : (0 : Fin 2) ≠ 1 := by omega
  exact hne ht

/-- The stuck agent does not meet the goal of the variant `pebbles` (exploration with
return), for the same reason. -/
theorem stuckWalk_not_return : ¬ GoalReturn stuckWalk := by
  rintro ⟨T, hcov, -, -⟩
  obtain ⟨t, -, ht⟩ := hcov 1
  have hne : (0 : Fin 2) ≠ 1 := by omega
  exact hne ht

/-- The stuck agent does not meet the goal of the variant `perpetual`. -/
theorem stuckWalk_not_perpetual : ¬ GoalPerpetual stuckWalk := by
  intro h
  obtain ⟨t, ht⟩ := h 1
  have hne : (0 : Fin 2) ≠ 1 := by omega
  exact hne ht

/-- The stuck agent does not meet the periodic goal of the variant `designer-ports`. -/
theorem stuckWalk_not_periodic : ¬ GoalPeriodic stuckWalk := by
  intro h
  obtain ⟨t', -, ht'⟩ := h 1 0
  have hne : (0 : Fin 2) ≠ 1 := by omega
  exact hne ht'

/-- The stuck agent does not meet the goal of the variant `memoryless-pebbles` (edge
exploration) either: it never traverses the edge of the two-node graph. -/
theorem stuckWalk_not_edgeExploration : ¬ GoalEdgeExploration twoNodeGraph stuckWalk := by
  intro h
  obtain ⟨t, ht⟩ := h 0 1 (by simp [twoNodeGraph])
  have hne : (0 : Fin 2) ≠ 1 := by omega
  rcases ht with ⟨-, h1 | h1⟩
  · exact hne (by simpa [stuckWalk] using h1.2)
  · exact hne (by simpa [stuckWalk] using h1.1)

/-- The agent that walks back and forth on the two-node graph for ever: it visits every
node infinitely often, but it never stops. -/
def altWalk : AgentWalk (Fin 2) := fun t => ⟨t % 2, by omega⟩

/-- Two consecutive rounds of the alternating walk are at different nodes. -/
theorem altWalk_succ_ne {t : ℕ} : altWalk (t + 1) ≠ altWalk t := by
  intro h
  have h1 : (t + 1) % 2 = t % 2 := congrArg Fin.val h
  omega

/-- The alternating agent never stops, so it does not meet the goal of the variant
`stop`. -/
theorem altWalk_not_stop : ¬ GoalStop altWalk := by
  rintro ⟨T, -, hhalt⟩
  have h1 := hhalt (T + 1) (by omega)
  exact altWalk_succ_ne h1

/-- The alternating agent never stops, so it does not meet the goal of the variant
`pebbles` (exploration with return) either. -/
theorem altWalk_not_return : ¬ GoalReturn altWalk := by
  rintro ⟨T, -, hhalt, -⟩
  have h1 := hhalt (T + 1) (by omega)
  exact altWalk_succ_ne h1

/-- The alternating agent meets the goal of the variant `perpetual`. -/
theorem altWalk_perpetual : GoalPerpetual altWalk := by
  intro v
  have hv : v.val < 2 := v.isLt
  refine ⟨v.val, ?_⟩
  show altWalk v.val = v
  apply Fin.ext
  show v.val % 2 = v.val
  omega

/-- The alternating agent meets the periodic goal of the variant `designer-ports`. -/
theorem altWalk_periodic : GoalPeriodic altWalk := by
  intro v t
  have hv : v.val < 2 := v.isLt
  refine ⟨2 * t + v.val, by omega, ?_⟩
  show altWalk (2 * t + v.val) = v
  apply Fin.ext
  show (2 * t + v.val) % 2 = v.val
  omega

/-- The agent that visits the two nodes of the two-node graph and then stays at the
second: it stops, but it does not visit the first node again, so it is not periodic. -/
def stopWalk : AgentWalk (Fin 2) := fun t => if t = 0 then (0 : Fin 2) else 1

/-- The stopping agent meets the goal of the variant `stop`. -/
theorem stopWalk_stop : GoalStop stopWalk := by
  refine ⟨1, ?_, ?_⟩
  · intro v
    have hv : v.val < 2 := v.isLt
    by_cases h0 : v.val = 0
    · refine ⟨0, by omega, ?_⟩
      show stopWalk 0 = v
      have hv0 : v = (0 : Fin 2) := Fin.ext h0
      subst hv0
      rfl
    · have h1 : v.val = 1 := by omega
      refine ⟨1, by omega, ?_⟩
      show stopWalk 1 = v
      have hv1 : v = (1 : Fin 2) := Fin.ext h1
      subst hv1
      rfl
  · intro t ht
    show stopWalk t = stopWalk 1
    have hne : t ≠ 0 := by omega
    simp [stopWalk, hne]

/-- The stopping agent is not periodic: it never visits the first node again. -/
theorem stopWalk_not_periodic : ¬ GoalPeriodic stopWalk := by
  intro h
  obtain ⟨t', ht', ht'⟩ := h 0 1
  have hne : t' ≠ 0 := by omega
  have h1 : (if t' = 0 then (0 : Fin 2) else 1) = 0 := ht'
  simp [hne] at h1

/-! ### The stopping goal and the periodic goal do not imply each other -/

/-- **The stopping goal and the periodic goal are incomparable**: an agent that stops
after exploring is not periodic, and an agent that is periodic never stops.  This is why
the atlas keeps `termination = stop` and `termination = perpetual` side by side, and it is
the same fact as `MobilityMatters.Goals.terminating_ne_perpetual`, read on the walks of
the agent. -/
theorem stop_ne_periodic :
    ¬ (∀ (w : AgentWalk (Fin 2)) (goal : Prop → Prop),
        goal (GoalStop w) → goal (GoalPeriodic w)) ∧
    ¬ (∀ (w : AgentWalk (Fin 2)) (goal : Prop → Prop),
        goal (GoalPeriodic w) → goal (GoalStop w)) := by
  refine ⟨fun h => stopWalk_not_periodic (h stopWalk id stopWalk_stop),
    fun h => altWalk_not_stop (h altWalk id altWalk_periodic)⟩

/-! ### The goals are not vacuous -/

/-- The goal of the variant `stop` is **not** true of every walk. -/
theorem stop_not_trivial : ¬ (∀ w : AgentWalk (Fin 2), GoalStop w) :=
  fun h => stuckWalk_not_stop (h stuckWalk)

/-- The goal of the variant `pebbles` (exploration with return) is **not** true of every
walk. -/
theorem return_not_trivial : ¬ (∀ w : AgentWalk (Fin 2), GoalReturn w) :=
  fun h => stuckWalk_not_return (h stuckWalk)

/-- The goal of the variant `perpetual` is **not** true of every walk. -/
theorem perpetual_not_trivial : ¬ (∀ w : AgentWalk (Fin 2), GoalPerpetual w) :=
  fun h => stuckWalk_not_perpetual (h stuckWalk)

/-- The periodic goal of the variant `designer-ports` is **not** true of every walk. -/
theorem periodic_not_trivial : ¬ (∀ w : AgentWalk (Fin 2), GoalPeriodic w) :=
  fun h => stuckWalk_not_periodic (h stuckWalk)

/-- The goal of the variant `memoryless-pebbles` (edge exploration) is **not** true of
every walk. -/
theorem edgeExploration_not_trivial :
    ¬ (∀ w : AgentWalk (Fin 2), GoalEdgeExploration twoNodeGraph w) :=
  fun h => stuckWalk_not_edgeExploration (h stuckWalk)

end MobilityMatters.Survey.Exploration
