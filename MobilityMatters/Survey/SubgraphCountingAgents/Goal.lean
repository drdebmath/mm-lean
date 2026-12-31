module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Graphs.Agents
public import MobilityMatters.Graphs.Dynamics
public import MobilityMatters.Problems.Exploration
public import MobilityMatters.Specs.Graphs
public import MobilityMatters.Common.Measures
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

@[expose] public section

/-!
# Triangle and butterfly counting by agents: the goals and the measures

The survey's family `subgraph-counting-agents` ("Triangle and butterfly counting by
agents", model `mobile-agents-on-graphs`) asks for `n` **agents** with **distinct
identifiers** on the **nodes** of an anonymous **port-labelled** graph to count the
**small subgraphs** through every node: the number of **triangles** through a node,
and -- in a **bipartite** graph -- the number of **butterflies** through it.

The family's statement (paraphrased from [Chand2026Triangle], §III, p. 3): "`n` agents with distinct
identifiers (IDs) are placed on the nodes of an anonymous port-labelled graph with
`n` nodes, `m` edges and maximum degree `Δ`.  The start is rooted (all agents on one
node), dispersed (one agent on each node) or arbitrary.  Agents compute only by moving
and by talking with agents on the same node.  The agents must compute, at every node,
the number of triangles (or butterflies) it belongs to: every agent (or node) learns
its part of the output.  **Time** is in synchronous rounds; **memory** in bits per
agent."

This file gives the family its **goals** and its **measures**, once.  The **spec
predicate** of the family is the one already written down in `MobilityMatters.Specs`
and tagged `-- problem: subgraph-counting-agents`: `Specs.CountsSubgraphs`, "at every
node the agents output the number of triangles (or butterflies) through it".  The
goals below are built on that predicate, not on a second copy of it.

The file rests on the layers every model shares:

* `MobilityMatters.Common.Goals` gives the temporal vocabulary: `EventuallyForever`
  (the counts are settled and kept) and `FirstTime` (the round at which they are all
  right, which is the **time** measure of the family);
* `MobilityMatters.Common.Round` gives the Look--Compute--Move engine (`System`,
  `Algorithm`, `Execution`), in which a run of the agents is an `Execution`; the
  goals are read on such an execution below;
* `MobilityMatters.Common.Memory` gives the **memory measure**, `Common.bits`: the
  number of bits an agent needs for its internal state.

## The model

* the **graph** `G = (V, E)` is connected and undirected, with `n` nodes and `m`
  edges; the node `v` has the **ports** `1, …, deg v`, and "a single edge connecting
  two nodes receives independent port numbering at the two ends"
  ([Chand2026Triangle], §III);
* the **nodes are anonymous**: "The nodes of `G` do not have any distinguishing
  identifiers or labels.  The nodes do not possess any memory and hence cannot store
  any information" ([Chand2026Triangle], §III);
* there are `n` **agents**, `Fin n`, each with a **distinct identifier**: "Each agent
  has a unique ID (we bound the IDs of the agents by `nᶜ`, for some large constant `c`)";
  the largest of them is `L` ([Chand2026Triangle], §III; [Chand2025Butterfly], §2.1);
* the agents talk to the agents **at their own node** only (the `local` value of the
  `communication` axis, `Graphs.localReadable`): "Only the collocated agents at a
  node can sense each other and exchange information"
  ([Chand2026Triangle], §III);
* a **round** is synchronous: "We consider a synchronous system where the agents are
  synchronized to a common clock ... The time complexity of an algorithm is the number
  of rounds required to achieve the goal" ([Chand2026Triangle], §III);
* the agents **start dispersed** in the variant `butterflies` ("One agent per node
  (dispersed initial configuration)", [Chand2025Butterfly], §2.1) and in an
  **arbitrary** configuration in the variant `triangles` ("Starting from an arbitrary
  placement of `n` agents, we first obtain a dispersed configuration",
  [Chand2026Triangle], Abstract).

A **run of the counting** is `out : ℕ → V → ℕ`: in the round `t`, the agent standing
at the node `v` reports the number `out t v`.  The output of the family is a number
*per node*, which is why the spec predicate is indexed by the node.

## The goals, and the readings of them

| reading | Lean definition | where it comes from |
|---|---|---|
| at every node the agents report the right number | `Goal` | the spec predicate `Specs.CountsSubgraphs`; the family's statement |
| the goal, reached in some round | `GoalReached`, `GoalAt` | the survey's *time* measure counts the rounds until the counts are right |
| the goal, reached and kept | `GoalSettled` | the agents have computed the numbers and keep them |
| the goal, kept for ever | `GoalForever` | the counts are settled once and for all |
| the goal of the variant `triangles` | `GoalTriangles`, `GoalTrianglesReached`, `GoalTrianglesForever` | [Chand2026Triangle], Problem 1(a) |
| the goal of the variant `butterflies` | `GoalButterflies`, `GoalButterfliesReached`, `GoalButterfliesForever` | [Chand2025Butterfly], §2.2, Problem 2 |
| in one round, every node carries an agent and every agent reports the count of its node | `ReportsEveryNode` | the goal the models read, in a round (hub task 128, APPROVAL #128, D1): [Chand2025Butterfly], §2.2, p. 2, "The agents compute the number of butterflies associated with each node (local count)"; [Chand2026Triangle], Problem 1(a), p. 4 |

## The variants, their assumptions, and their Lean components

The assumptions are the ones the survey records for each variant
(`data/problems/subgraph-counting-agents.json`).  Every one of them is defined *once*,
in the layer it belongs to; this file only says which definition each of them is.
The generated models list the same assumptions, with the source's sentence for each,
in the docstrings of `model_triangles` and `model_butterflies` (hub task 128).

| variant | its assumptions (the survey's JSON) | the Lean component of each |
|---|---|---|
| `triangles` (the **standard** variant) | `dynamics=static`, `direction=undirected`, `ids=unique`, `communication=local`, `timing=sync`; the axes the variant leaves out: `knowledge=none` (the level-0 value of the family's own axis), `count=k-le-n`, `faults=none`, `node-memory=none`, `node-ids=anonymous`, `algorithm=deterministic`, `initial=arbitrary`, `topology=arbitrary` | the goals `GoalTriangles`, `GoalTrianglesReached`, `GoalTrianglesForever`; `dynamics` → `Graphs.Static`; `direction` → `Graphs.Undirected`; `ids` → `Graphs.UniqueIds`; `communication` → `Graphs.localReadable`; `timing` → `Schedule.AgentSync`; `knowledge` → `Problems.KnowsNothing`; `count` → `Graphs.AtMostNodes`; `faults` → `Graphs.NoFaults`; `node-memory` → `Graphs.NoWhiteboard`; `node-ids` → `Graphs.PortNumbering`; `algorithm` → `Graphs.DeterministicStep`; `initial` → `Graphs.ArbitraryStart`; `topology` → `Graphs.ArbitraryTopology`; the assumptions of the variant: `TrianglesAssumptions`; the model → `model_triangles`, `MobilityMatters/Survey/SubgraphCountingAgents/Models/Triangles.lean` (generated); the agents' Look–Compute–Move system → `MobilityMatters/Graphs/AgentsRound.lean` |
| `butterflies` | the above, plus `initial=dispersed` and `topology=bipartite` | the goals `GoalButterflies`, `GoalButterfliesReached`, `GoalButterfliesForever`; `initial` → `Graphs.Dispersed`; `topology` → `Graphs.IsBipartiteTopology`; the assumptions of the variant: `ButterfliesAssumptions`; the model → `model_butterflies`, `MobilityMatters/Survey/SubgraphCountingAgents/Models/Butterflies.lean` (generated) |

### The axes the family ignores, and the values they take

The family ignores the axes `count`, `faults`, `node-memory`, `node-ids` and
`algorithm` (`data/problems/subgraph-counting-agents.json`, `ignore_axes`).  They take
the values of the **standard setting** of the model `mobile-agents-on-graphs`
(`data/models/mobile-agents-on-graphs.json`, §"description"): "`k ≤ n` agents, no
faults, no node memory, anonymous nodes, and a deterministic algorithm".  Their Lean
components are `Graphs.AtMostNodes`, `Graphs.NoFaults`, `Graphs.NoWhiteboard`,
`Graphs.PortNumbering` and `Graphs.DeterministicStep`.

### What is *not* an assumption of the model

The butterfly algorithm of [Chand2025Butterfly] assumes that the agents know `L`,
the largest identifier ("requiring only the highest agent ID `λ` among the `n`
agents", §Abstract).  That is a **precondition of the result**, not an axis value of
the variant: the survey records it on the result (`assumes`), and the family's own
`knowledge` axis has only the two values `none` and `n-delta`.  The same is true of
the `Δ` and the `D` of [Chand2026Triangle]: its Theorem 2 removes them by letting the
agents "first disperse across the graph, construct a spanning tree from a designated
root, and collect the necessary parameters".

## The measures

* the **time**: the number of rounds until every node reports the right number --
  `CountingTime`, the time of first success of `Common.Goals`.  The bounds of the
  family are on this measure: `O(n log² n + Δ log L)` rounds
  ([Chand2026Triangle], Theorem 2) and `O(n log L + Δ)` rounds
  ([Chand2025Butterfly], Theorem 4.4);
* the **memory**: the number of **bits per agent** -- `MemoryBits`, the general
  measure `MobilityMatters.Common.bits`.  The bounds are `O(Δ log L)` bits
  ([Chand2026Triangle], Theorem 2; [Chand2025Butterfly], Lemma 4.3); the shape of
  that bound is `NeighbourListBits`: the identifiers of the `Δ` neighbours, each
  `⌈log₂ L⌉` bits wide.

**What the models read** (hub task 318, coordinator ruling of 23 Nov 2026).  The goals
`Goal`, `GoalAt`, `GoalSettled` and the measure `CountingTime` above are **superseded** as
the readings of the rows: the generated models read `ReportsEveryNode` in a round (the
family goal of `Assemble/GraphAgents/Assumptions/Family/SubgraphCountingAgents/Goal.lean`,
`holdsAtOf`/`readOf`), and the time of a row is the first such round (stabilisation, not
termination); the memory is the engine's (the used memory, the register and, under the
label space `.powTeam 2`, the identifier charge).  The count a node must report is chosen by
the variant's topology axis (`countOf` reports butterflies iff `Tp.bipartite`, a constant of
the model's topology meaning: `true` for `butterflies`, `false` for `triangles`).  The identifiers of both sources are at most `n^c` ([Chand2025Butterfly] §2.1 p. 2,
"[0, n^O(1)]"; [Chand2026Triangle] §III p. 3 and Theorem 2, "[0, n^c]"), so `log λ = O(log n)`:
the rows state `O(D log n)` bits and `O(n log n + D)`, resp. `O(n log² n + D log n)` rounds,
with the declared deviations `c = 2` (labels at most `n²`), `D ≥ Δ` (the engine's degree bound
replaces `Δ`; a positive row is then weaker than the source) and, for the butterflies, the
knowledge of `λ` NOT MODELLED (a row is then stronger than the source).

[Chand2026Triangle], the other theorems: Theorem 1 (dispersion, leader election and the
spanning tree) is part 1 of the Theorem 2 row and is counted in it; Theorem 3 (truss
decomposition, `O(mΔ log λ + mD)` rounds, `O(Δ² log λ)` bits), Theorem 4 (triangle
centrality) and Theorem 5 (local clustering coefficients, dispersed start) are application
text of the survey's note only: NOT STATED, no row.

## What is proved here

* the goal of each variant **is** the spec predicate of the family
  (`goalTriangles_iff_spec`, `goalButterflies_iff_spec`);
* the goal, **kept for ever**, implies the goal, **reached**
  (`goalForever_imp_goalReached`), and the goal, **reached and kept**, implies both
  (`goalSettled_imp_goalForever`, `goalSettled_imp_goalReached`);
* the goal is read on an **execution** of the Look--Compute--Move engine
  (`ExecutionGoal`), and the **toy execution** of this file meets it;
* the **measures**: the counting time is the least round from which the counts are all
  right (`countingTime_spec`, `countingTime_min`, `countingTime_le_iff`), and the
  memory is the number of bits of the agent's state (`memoryBits_*`,
  `memoryBits_neighbourList`);
* the **defaults**: the standard assumptions of the family agree with the generated
  ones, they record nothing on the axes the family ignores, and the two variants of
  the family record what the survey records for them;
* **sanity**: each goal is met on the trivial instance -- the graph without edges,
  which has no triangle at all and, having fewer than four nodes, no butterfly either,
  so the count is `0` at every node -- and each goal **fails** for an agent that
  reports the wrong number, so no goal is trivially true;
* **every node reported** (`ReportsEveryNode`, hub task 128): the reports then give the
  spec predicate at every node (`ReportsEveryNode.exists_report`, `ReportsEveryNode.goal`);
  the one agent of the one-node graph reporting `0` meets it
  (`trivial_reportsEveryNode_triangles`, `trivial_reportsEveryNode_butterflies`); an agent
  reporting nothing fails it (`not_reportsEveryNode_of_none`); and the two agents gathered
  on node `0` of the two-node path, both reporting its count, fail it although every agent
  reports the count of its own node (`gathered_reportsOwnNode`,
  `gathered_not_reportsEveryNode`, `gathered_twoNodeGraph_not_reportsEveryNode`).

The generated models (`Models/Triangles.lean`, `Models/Butterflies.lean`) rest on the
graph-agent engine (`MobilityMatters/Assemble/GraphAgents/Core.lean`, on the agents'
Look--Compute--Move system `MobilityMatters/Graphs/AgentsRound.lean`).  The engine reads
the goal of the family in a round through
`Assemble/GraphAgents/Assumptions/Family/SubgraphCountingAgents/Goal.lean`, which is
`ReportsEveryNode` on the positions and the counts of the agents (hub task 128).  This
file does not import the engine; its own goals are also read on the executions of the
generic engine through `ExecutionOutput`.

| source | Lean name | status |
|---|---|---|
| the count at every node (§2.2 of [Chand2025Butterfly]; Problem 1(a) of [Chand2026Triangle]), read on the agents in a round | `ReportsEveryNode` | DEFINED |
| every node reported gives the spec predicate | `ReportsEveryNode.exists_report`, `ReportsEveryNode.goal` | PROVED |
| sanity: met on the trivial instance | `trivial_reportsEveryNode_triangles`, `trivial_reportsEveryNode_butterflies` | PROVED |
| sanity: not every report meets it | `not_reportsEveryNode_of_none`, `gathered_not_reportsEveryNode`, `gathered_twoNodeGraph_not_reportsEveryNode` | PROVED |

[Chand2026Triangle]: https://doi.org/10.1109/TON.2026.3734259
[Chand2025Butterfly]: https://doi.org/10.1145/3694906.3743334
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Problems
open MobilityMatters.Specs

variable {V : Type*} {k : ℕ}

/-! ## The run of the counting -/

/-- A **run of the counting**: in the round `t`, the agent standing at the node `v`
reports the number `out t v`.  The output of the family is a number *per node*, so
the run is indexed by the node and not by the agent. -/
abbrev CountingRun (V : Type*) := ℕ → V → ℕ

/-! ## The goal of the family, once -/

/-- **Subgraph counting**: at every node the agents report the number of triangles (or
butterflies) through it.  This is the spec predicate of the family,
`MobilityMatters.Specs.CountsSubgraphs` (the one tagged
`-- problem: subgraph-counting-agents`), read on the output of the agents; it is
*used* here and not restated. -/
def Goal {V : Type*} [Fintype V] (count : SimpleGraph V → V → ℕ) (G : SimpleGraph V)
    (out : V → ℕ) : Prop :=
  CountsSubgraphs count G out

/-- The goal of the family **in one round**: at round `T` every node reports the right
number. -/
def GoalAt {V : Type*} [Fintype V] (count : SimpleGraph V → V → ℕ) (G : SimpleGraph V)
    (out : CountingRun V) (T : ℕ) : Prop :=
  Goal count G (out T)

/-- The goal of the family, **reached**: in some round, every node reports the right
number.  This is the reading on which the **time** measure is counted. -/
def GoalReached {V : Type*} [Fintype V] (count : SimpleGraph V → V → ℕ)
    (G : SimpleGraph V) (out : CountingRun V) : Prop :=
  ∃ T, GoalAt count G out T

/-- The goal of the family in the vocabulary of `MobilityMatters.Common.Goals`: from
some round on, every node reports the right number, and keeps reporting it.  The
counting task is settled once and for all: the agents have computed the numbers and
keep them. -/
def GoalForever {V : Type*} [Fintype V] (count : SimpleGraph V → V → ℕ)
    (G : SimpleGraph V) (out : CountingRun V) : Prop :=
  EventuallyForever out (fun o => Goal count G o)

/-- The goal of the family, **reached and kept**: in some round every node reports the
right number, and the agents do not change what they report afterwards.  This is the
reading of the family's statement: the agent on each node must *know* the number of
triangles containing it, and what it knows it keeps. -/
def GoalSettled {V : Type*} [Fintype V] (count : SimpleGraph V → V → ℕ)
    (G : SimpleGraph V) (out : CountingRun V) : Prop :=
  ∃ T, (∀ t ≥ T, out t = out T) ∧ Goal count G (out T)

/-- The goal of the family **is** the spec predicate of the family. -/
theorem goal_iff_spec {V : Type*} [Fintype V] (count : SimpleGraph V → V → ℕ)
    (G : SimpleGraph V) (out : V → ℕ) :
    Goal count G out ↔ CountsSubgraphs count G out :=
  Iff.rfl

/-! ## The goals of the variants, one definition per reading -/

/-- The goal of the variant `triangles`: every node reports the number of triangles
through it.  [Chand2026Triangle], Problem 1(a): "Node-Based Triangle Counting: To
count the number of triangles with a given node as a vertex". -/
def GoalTriangles {V : Type*} [Fintype V] (G : SimpleGraph V) (out : V → ℕ) : Prop :=
  Goal Specs.trianglesAt G out

/-- The goal of the variant `butterflies`: every node reports the number of
butterflies through it.  [Chand2025Butterfly], §2.2, Problem 2: "the agents compute
the number of butterflies associated with each node (local count)". -/
def GoalButterflies {V : Type*} [Fintype V] (G : SimpleGraph V) (out : V → ℕ) : Prop :=
  Goal Specs.butterfliesAt G out

/-- The goal of the variant `triangles`, **reached**: in some round, every node
reports the right number of triangles. -/
def GoalTrianglesReached {V : Type*} [Fintype V] (G : SimpleGraph V)
    (out : CountingRun V) : Prop :=
  GoalReached Specs.trianglesAt G out

/-- The goal of the variant `butterflies`, **reached**: in some round, every node
reports the right number of butterflies. -/
def GoalButterfliesReached {V : Type*} [Fintype V] (G : SimpleGraph V)
    (out : CountingRun V) : Prop :=
  GoalReached Specs.butterfliesAt G out

/-- The goal of the variant `triangles`, **kept for ever**: from some round on, every
node reports the right number of triangles. -/
def GoalTrianglesForever {V : Type*} [Fintype V] (G : SimpleGraph V)
    (out : CountingRun V) : Prop :=
  GoalForever Specs.trianglesAt G out

/-- The goal of the variant `butterflies`, **kept for ever**: from some round on, every
node reports the right number of butterflies. -/
def GoalButterfliesForever {V : Type*} [Fintype V] (G : SimpleGraph V)
    (out : CountingRun V) : Prop :=
  GoalForever Specs.butterfliesAt G out

/-- The goal of the variant `triangles` **is** the spec predicate of the family. -/
theorem goalTriangles_iff_spec {V : Type*} [Fintype V] (G : SimpleGraph V)
    (out : V → ℕ) : GoalTriangles G out ↔ CountsSubgraphs Specs.trianglesAt G out :=
  Iff.rfl

/-- The goal of the variant `butterflies` **is** the spec predicate of the family. -/
theorem goalButterflies_iff_spec {V : Type*} [Fintype V] (G : SimpleGraph V)
    (out : V → ℕ) : GoalButterflies G out ↔ CountsSubgraphs Specs.butterfliesAt G out :=
  Iff.rfl

/-- The goal of the variant `triangles`, reached, is the spec predicate read on the
run. -/
theorem goalTrianglesReached_iff_spec {V : Type*} [Fintype V] (G : SimpleGraph V)
    (out : CountingRun V) :
    GoalTrianglesReached G out ↔ ∃ T, CountsSubgraphs Specs.trianglesAt G (out T) := by
  rfl

/-- The goal of the variant `butterflies`, reached, is the spec predicate read on the
run. -/
theorem goalButterfliesReached_iff_spec {V : Type*} [Fintype V] (G : SimpleGraph V)
    (out : CountingRun V) :
    GoalButterfliesReached G out ↔ ∃ T, CountsSubgraphs Specs.butterfliesAt G (out T) := by
  rfl

/-! ## The readings of the goal -/

/-- **Keeping the goal implies reaching it**: the counts are right in some round. -/
theorem goalForever_imp_goalReached {V : Type*} [Fintype V] (count : SimpleGraph V → V → ℕ)
    (G : SimpleGraph V) (out : CountingRun V) (h : GoalForever count G out) :
    GoalReached count G out := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T, hT T le_rfl⟩

/-- **Reaching the goal and keeping it implies keeping it for ever**. -/
theorem goalSettled_imp_goalForever {V : Type*} [Fintype V] (count : SimpleGraph V → V → ℕ)
    (G : SimpleGraph V) (out : CountingRun V) (h : GoalSettled count G out) :
    GoalForever count G out := by
  obtain ⟨T, hstable, hT⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  rw [hstable t ht]
  exact hT

/-- **Reaching the goal and keeping it implies reaching it**. -/
theorem goalSettled_imp_goalReached {V : Type*} [Fintype V] (count : SimpleGraph V → V → ℕ)
    (G : SimpleGraph V) (out : CountingRun V) (h : GoalSettled count G out) :
    GoalReached count G out := by
  obtain ⟨T, _, hT⟩ := h
  exact ⟨T, hT⟩

/-- A run that reports the right number from the first round on and never changes it
is a run that has **settled**. -/
theorem goalSettled_of_const {V : Type*} [Fintype V] (count : SimpleGraph V → V → ℕ)
    (G : SimpleGraph V) (o : V → ℕ) (h : Goal count G o) (out : CountingRun V)
    (hout : ∀ t, out t = o) : GoalSettled count G out := by
  refine ⟨0, fun t _ => ?_, ?_⟩
  · rw [hout t, hout 0]
  · rw [hout 0]
    exact h

/-! ## The measures of the family -/

/-- **Superseded as the reading of the rows** (hub task 318; see "What the models read" above:
the models' time is the first round of `ReportsEveryNode`).  The **time** measure of the family: the number of rounds until every node reports
the right number of triangles (or butterflies).  It is the time of first success of
`MobilityMatters.Common.Goals`.  The bounds of the family are on this measure:
`O(n log² n + Δ log L)` rounds ([Chand2026Triangle], Theorem 2) and `O(n log L + Δ)`
rounds ([Chand2025Butterfly], Theorem 4.4). -/
noncomputable abbrev CountingTime {V : Type*} [Fintype V] (count : SimpleGraph V → V → ℕ)
    (G : SimpleGraph V) (out : CountingRun V) (h : GoalReached count G out) : ℕ :=
  Measures.firstTime (P := fun o => Goal count G o) (c := out) h

/-- In the round of the counting time, every node reports the right number. -/
theorem countingTime_spec {V : Type*} [Fintype V] (count : SimpleGraph V → V → ℕ)
    (G : SimpleGraph V) (out : CountingRun V) {h : GoalReached count G out} :
    Goal count G (out (CountingTime count G out h)) :=
  Measures.firstTime_spec (P := fun o => Goal count G o) (c := out) (h := h)

/-- The counting time is no later than any round in which every node reports the right
number. -/
theorem countingTime_min {V : Type*} [Fintype V] (count : SimpleGraph V → V → ℕ)
    (G : SimpleGraph V) (out : CountingRun V) {h : GoalReached count G out} {t : ℕ}
    (ht : Goal count G (out t)) : CountingTime count G out h ≤ t :=
  Measures.firstTime_le (P := fun o => Goal count G o) (c := out) (h := h) ht

/-- The counting time is the least round from which every node reports the right
number. -/
theorem countingTime_le_iff {V : Type*} [Fintype V] (count : SimpleGraph V → V → ℕ)
    (G : SimpleGraph V) (out : CountingRun V) {h : GoalReached count G out} (t : ℕ) :
    CountingTime count G out h ≤ t ↔ ∃ s ≤ t, Goal count G (out s) :=
  Measures.firstTime_le_iff (P := fun o => Goal count G o) (c := out) (h := h) t

/-- The counting time is `0` when the counts are right in the very first round. -/
theorem countingTime_eq_zero {V : Type*} [Fintype V] (count : SimpleGraph V → V → ℕ)
    (G : SimpleGraph V) (out : CountingRun V) (h : GoalReached count G out)
    (h0 : Goal count G (out 0)) : CountingTime count G out h = 0 :=
  (Measures.firstTime_eq_zero_iff (P := fun o => Goal count G o) (c := out) (h := h)).2 h0

/-- The **memory** of an agent, in bits: the number of bits of its internal state.
This is the `memory` measure of the family ("bits per agent",
`data/problems/subgraph-counting-agents.json`, `measures`). -/
abbrev MemoryBits {S : Type*} [Fintype S] : ℕ := Common.bits (S := S)

/-- An agent with a single state needs no memory at all. -/
theorem memoryBits_unit : MemoryBits (S := Unit) = 0 := Common.bits_unit

/-- An agent with `c` states needs `⌈log₂ c⌉` bits. -/
theorem memoryBits_fin (c : ℕ) : MemoryBits (S := Fin c) = Nat.clog 2 c := Common.bits_fin c

/-- An agent whose state has at most `2 ^ b` possibilities needs at most `b` bits. -/
theorem memoryBits_le_of_states {S : Type*} [Fintype S] (b : ℕ)
    (h : Fintype.card S ≤ 2 ^ b) : MemoryBits (S := S) ≤ b :=
  (Common.bits_le_iff (S := S) (k := b)).2 h

/-- The **identifier** of an agent, in bits: the number of bits that tell the agents
apart.  The identifiers of the model are distinct ([Chand2026Triangle], §III: "Each
agent has a unique ID"), and the largest of them is `L`, so the identifier costs
`⌈log₂ L⌉` bits. -/
def IdBits (L : ℕ) : ℕ := Common.bits (S := Fin L)

/-- The identifier of the agents costs `⌈log₂ L⌉` bits. -/
theorem idBits_eq (L : ℕ) : IdBits L = Nat.clog 2 L := Common.bits_fin L

/-- The **neighbour list** of an agent, in bits: the identifiers of the agents at its
`Δ` neighbouring nodes, each of them `⌈log₂ L⌉` bits wide.  This is the memory the
counting phase needs -- `Δ · ⌈log₂ L⌉` bits, the `O(Δ log L)` of
[Chand2026Triangle], Theorem 2 ("These computations require `O(Δ log λ)` bits per
agent"), and of [Chand2025Butterfly], Lemma 4.3. -/
def NeighbourListBits (Δ L : ℕ) : ℕ := Δ * IdBits L

/-- **The shape of the `O(Δ log L)` memory bound**: if the identifiers fit in `b` bits
(`L ≤ 2 ^ b`), then an agent that stores `Δ` of them needs at most `Δ · b` bits. -/
theorem memoryBits_neighbourList {Δ L b : ℕ} (hL : L ≤ 2 ^ b) :
    MemoryBits (S := Fin (L ^ Δ)) ≤ Δ * b := by
  refine memoryBits_le_of_states (b := Δ * b) ?_
  have h1 : L ^ Δ ≤ (2 ^ b) ^ Δ := Nat.pow_le_pow_left hL Δ
  have h2 : (2 ^ b) ^ Δ = 2 ^ (b * Δ) := by rw [← Nat.pow_mul]
  have h4 : 2 ^ (b * Δ) = 2 ^ (Δ * b) := by rw [Nat.mul_comm b Δ]
  rw [h2, h4] at h1
  simpa using h1

/-- An agent that stores `Δ` identifiers out of `L` needs at most
`NeighbourListBits Δ L` bits, provided the identifiers fit in `b` bits and
`b ≤ ⌈log₂ L⌉` -- which is how the memory bound of the family is read. -/
theorem memoryBits_neighbourList_of_log {Δ L b : ℕ} (hL : L ≤ 2 ^ b)
    (hb : b ≤ IdBits L) : MemoryBits (S := Fin (L ^ Δ)) ≤ NeighbourListBits Δ L := by
  unfold NeighbourListBits
  have h1 : MemoryBits (S := Fin (L ^ Δ)) ≤ Δ * b := memoryBits_neighbourList hL
  have h2 : Δ * b ≤ Δ * IdBits L := Nat.mul_le_mul_left Δ hb
  exact Nat.le_trans h1 h2

/-! ## The goal on an execution of the Look--Compute–Move engine -/

/-- The **output of the agents** of an execution of the Look--Compute--Move engine: in
the round `t`, the agent `home v` -- the agent that lives at the node `v` -- reports
the number its internal state holds.  The internal state is the private memory of the
agent, and the count it has computed is part of it.  In the **dispersed**
configuration there is exactly one agent per node, and it is the one that stands
there. -/
def ExecutionOutput {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (report : S → ℕ) (home : V → ι) : CountingRun V :=
  fun t v => report ((e.conf t (home v)).2)

/-- The **goal of the family**, read on an execution of the Look--Compute--Move engine:
in some round, every node reports the right number. -/
def ExecutionGoal {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    [Fintype V] (count : SimpleGraph V → V → ℕ) (G : SimpleGraph V)
    (e : Execution sys alg) (report : S → ℕ) (home : V → ι) : Prop :=
  GoalReached count G (ExecutionOutput e report home)

/-! ## The trivial instance -/

/-- The **graph without edges**: the trivial instance of the family.  It has no
triangle, and in a graph with fewer than four nodes it has no butterfly either, so
the count is `0` at every node. -/
abbrev emptyGraph (V : Type*) : SimpleGraph V := ⊥

/-- The number of **triangles** through a node is `0` when the graph has no 3-clique:
there is no triangle to count. -/
theorem trianglesAt_eq_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : ∀ s : Finset V, ¬ G.IsNClique 3 s) (v : V) : Specs.trianglesAt G v = 0 := by
  unfold Specs.trianglesAt
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro s hs
  rw [SimpleGraph.mem_cliqueFinset_iff] at hs
  exact fun h' => (h s hs).elim

/-- The number of **butterflies** through a node is `0` when the graph has fewer than
four nodes: there is no 4-cycle to count. -/
theorem butterfliesAt_eq_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hV : Fintype.card V < 4) (v : V) : Specs.butterfliesAt G v = 0 := by
  unfold Specs.butterfliesAt
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro s hs
  rw [Finset.mem_powersetCard] at hs
  have h2 := Finset.card_le_card hs.1
  simp only [Finset.card_univ] at h2
  omega

/-- The number of **triangles** through a node of the graph without edges is `0`:
there is no 3-clique at all. -/
theorem trianglesAt_emptyGraph {V : Type*} [Fintype V] (v : V) :
    Specs.trianglesAt (emptyGraph V) v = 0 :=
  trianglesAt_eq_zero (fun s hs => by
    simp only [emptyGraph, SimpleGraph.isNClique_bot_iff] at hs
    omega) v

/-- The number of **butterflies** through a node of the graph without edges is `0`:
there is no 4-element set at all. -/
theorem butterfliesAt_emptyGraph {V : Type*} [Fintype V] (hV : Fintype.card V < 4) (v : V) :
    Specs.butterfliesAt (emptyGraph V) v = 0 :=
  butterfliesAt_eq_zero hV v

/-- The **one-node graph**: the trivial instance the sanity lemmas use. -/
abbrev trivialGraph : SimpleGraph (Fin 1) := emptyGraph (Fin 1)

/-- The number of triangles through the node of the one-node graph is `0`. -/
theorem trianglesAt_trivialGraph (v : Fin 1) : Specs.trianglesAt trivialGraph v = 0 := by
  show Specs.trianglesAt (emptyGraph (Fin 1)) v = 0
  exact trianglesAt_emptyGraph v

/-- The number of butterflies through the node of the one-node graph is `0`. -/
theorem butterfliesAt_trivialGraph (v : Fin 1) : Specs.butterfliesAt trivialGraph v = 0 := by
  show Specs.butterfliesAt (emptyGraph (Fin 1)) v = 0
  exact butterfliesAt_emptyGraph (by simp) v

/-- The **trivial run** of the family: the agents report `0` at every node, in every
round. -/
def trivialRun : CountingRun (Fin 1) := fun _ _ => 0

/-! ## Sanity: the goals can be met -/

/-- The trivial instance meets the goal of the family: the count at every node is
`0`, and the agent reports `0`. -/
theorem trivial_goal {V : Type*} [Fintype V] (count : SimpleGraph V → V → ℕ)
    (G : SimpleGraph V) (h : ∀ v, count G v = 0) : Goal count G (fun _ => 0) := by
  intro v
  rw [h v]

/-- The trivial instance meets the goal of the variant `triangles`. -/
theorem trivial_goalTriangles : GoalTriangles trivialGraph (fun _ => 0) := by
  intro v
  rw [trianglesAt_trivialGraph]

/-- The trivial instance meets the goal of the variant `butterflies`. -/
theorem trivial_goalButterflies : GoalButterflies trivialGraph (fun _ => 0) := by
  intro v
  rw [butterfliesAt_trivialGraph]

/-- The trivial run reaches the goal of the variant `triangles`, in the very first
round. -/
theorem trivial_goalTrianglesReached : GoalTrianglesReached trivialGraph trivialRun :=
  ⟨0, trivial_goalTriangles⟩

/-- The trivial run reaches the goal of the variant `butterflies`, in the very first
round. -/
theorem trivial_goalButterfliesReached :
    GoalButterfliesReached trivialGraph trivialRun :=
  ⟨0, trivial_goalButterflies⟩

/-- The trivial run keeps the goal of the variant `triangles` for ever: the run never
changes, so the counts are right in every round. -/
theorem trivial_goalTrianglesForever : GoalTrianglesForever trivialGraph trivialRun := by
  refine ⟨0, fun t _ => ?_⟩
  exact trivial_goalTriangles

/-- The trivial run keeps the goal of the variant `butterflies` for ever. -/
theorem trivial_goalButterfliesForever :
    GoalButterfliesForever trivialGraph trivialRun := by
  refine ⟨0, fun t _ => ?_⟩
  exact trivial_goalButterflies

/-- The trivial run has **settled** on the counts of the variant `triangles`. -/
theorem trivial_goalTrianglesSettled :
    GoalSettled Specs.trianglesAt trivialGraph trivialRun :=
  goalSettled_of_const _ _ (fun _ => 0) trivial_goalTriangles trivialRun (fun _ => rfl)

/-- The **time** measure is `0` on the trivial instance: the agents have already
computed the counts in the first round. -/
theorem trivial_countingTime :
    CountingTime Specs.trianglesAt trivialGraph trivialRun trivial_goalTrianglesReached = 0 :=
  countingTime_eq_zero _ _ _ trivial_goalTrianglesReached trivial_goalTriangles

/-- A **toy system** for the sanity lemmas: `k` agents on the one-node graph, each of
them reporting the number `0`.  An agent's view is empty and its action is "stay", so
the agents never move. -/
def trivialSystem (k : ℕ) : System (Fin k) where
  Pos := Fin 1
  Light := Unit
  Snap := Unit
  Act := Unit
  Adv := Unit
  look := fun _ _ _ => ()
  move := fun _ c i _ => (c i).1

/-- The **toy algorithm**: the agents do nothing, in every round, and their state is
the number they report. -/
def trivialAlg (k : ℕ) : Algorithm (trivialSystem k) ℕ where
  init := 0
  initLight := ()
  compute := fun _ _ => (0, (), ())

/-- The **trivial execution**: in every round every agent is activated and stands on
the only node of the one-node graph. -/
def trivialExec (k : ℕ) : Execution (trivialSystem k) (trivialAlg k) where
  conf := fun _ _ => (((0 : Fin 1), ()), 0)
  sched := fun _ => Set.univ
  adv := fun _ => ()
  step_eq := by
    intro t
    funext i
    simp [step, trivialSystem, trivialAlg, Set.mem_univ]

/-- The trivial execution is fully synchronous: every agent acts in every round. -/
theorem trivialExec_isFSync (k : ℕ) :
    ExecUnder MobilityMatters.Schedule.IsFSync (trivialExec k) := by
  simp [ExecUnder, trivialExec, MobilityMatters.Schedule.IsFSync]

/-- The agent that lives at the only node of the one-node graph: the first agent of
the team. -/
def firstAgent (k : ℕ) (hk : 1 ≤ k) : Fin 1 → Fin k := fun _ => ⟨0, by omega⟩

/-- The **goal is met in the Look–Compute–Move engine itself**: the agents of the toy
execution stand on the only node of the one-node graph and report `0`, which is the
number of triangles through it. -/
theorem trivialExec_goalTriangles (k : ℕ) (hk : 1 ≤ k) :
    ExecutionGoal Specs.trianglesAt trivialGraph (trivialExec k) (fun _ => 0)
      (firstAgent k hk) := by
  refine ⟨0, ?_⟩
  intro v
  have hv : v = 0 := Fin.ext (by omega)
  subst hv
  have hval : ExecutionOutput (trivialExec k) (fun _ => 0) (firstAgent k hk) 0 0 = 0 := by
    rfl
  calc ExecutionOutput (trivialExec k) (fun _ => 0) (firstAgent k hk) 0 0 = 0 := hval
    _ = trianglesAt trivialGraph 0 := (trianglesAt_trivialGraph (0 : Fin 1)).symm

/-! ## Sanity: the goals are not trivially true -/

/-- An agent that reports `1` at every node of the one-node graph is **wrong**: the
count there is `0`.  The goal of the variant `triangles` is not true of every
output. -/
theorem goalTriangles_not_trivial : ¬ GoalTriangles trivialGraph (fun _ => 1) := by
  intro h
  have h0 := h (0 : Fin 1)
  rw [trianglesAt_trivialGraph] at h0
  exact absurd h0 (by decide)

/-- The same for the variant `butterflies`. -/
theorem goalButterflies_not_trivial : ¬ GoalButterflies trivialGraph (fun _ => 1) := by
  intro h
  have h0 := h (0 : Fin 1)
  rw [butterfliesAt_trivialGraph] at h0
  exact absurd h0 (by decide)

/-- The goal of the variant `triangles` is **not** true of every run: a run in which
the agents always report `1` never reaches the goal. -/
theorem goalTrianglesReached_not_trivial :
    ¬ GoalTrianglesReached trivialGraph (fun _ _ => 1) := by
  rintro ⟨T, hT⟩
  exact goalTriangles_not_trivial hT

/-- The goal of the variant `butterflies` is **not** true of every run either. -/
theorem goalButterfliesReached_not_trivial :
    ¬ GoalButterfliesReached trivialGraph (fun _ _ => 1) := by
  rintro ⟨T, hT⟩
  exact goalButterflies_not_trivial hT

/-- The goal of the family is not true of every output, in the reading of the run:
the agents must report the *right* number, not some number. -/
theorem goalReached_not_trivial :
    ¬ GoalReached Specs.trianglesAt trivialGraph (fun _ _ => 1) :=
  goalTrianglesReached_not_trivial

/-- The goal of the variant `triangles`, kept for ever, is **not** true of every run
either. -/
theorem goalTrianglesForever_not_trivial :
    ¬ GoalTrianglesForever trivialGraph (fun _ _ => 1) := by
  rintro ⟨T, hT⟩
  exact goalTriangles_not_trivial (hT T le_rfl)

/-- The goal of the variant `butterflies`, kept for ever, is **not** true of every run
either. -/
theorem goalButterfliesForever_not_trivial :
    ¬ GoalButterfliesForever trivialGraph (fun _ _ => 1) := by
  rintro ⟨T, hT⟩
  exact goalButterflies_not_trivial (hT T le_rfl)

/-! ## The defaults of the family -/

/-- The **standard variant** of the family: `triangles`, the one the survey marks
`standard` (`data/problems/subgraph-counting-agents.json`). -/
def standardVariant : String := "triangles"

/-- The **default assumptions** of the family: the values the survey records for the
standard variant `triangles`. -/
def standardAssumptions : Formalization.Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"),
    ("ids", "unique"), ("timing", "sync")]

/-- The **default value of the family's own `knowledge` axis**: no knowledge of the
graph parameters.  Neither variant of the family records the axis, so both take this
level-0 value; [Chand2026Triangle], Theorem 2, places the agents "initially placed
arbitrarily in `G`, without any prior global knowledge". -/
def defaultAssumptions : Formalization.Assumptions := [("knowledge", "none")]

/-- The **axes the family ignores**: the survey's `ignore_axes` for
`data/problems/subgraph-counting-agents.json` -- `count`, `faults`, `node-memory`,
`node-ids` and `algorithm`. -/
def ignoredAxes : List String :=
  ["count", "faults", "node-memory", "node-ids", "algorithm"]

/-- The **values of the ignored axes**: `k ≤ n` agents, no faults, no whiteboards,
anonymous nodes with port numbers, and a deterministic algorithm.  These are the
values of the **standard setting** of the model `mobile-agents-on-graphs`
(`data/models/mobile-agents-on-graphs.json`, §"description"). -/
def ignoredAssumptions : Formalization.Assumptions :=
  [("algorithm", "deterministic"), ("count", "k-le-n"), ("faults", "none"),
    ("node-ids", "anonymous"), ("node-memory", "none")]

/-- The **effective assumptions** of a variant: the assumptions the survey records for
it, together with the default value of the family's own `knowledge` axis and the
values of the axes the family ignores. -/
def effectiveAssumptions (recorded : Formalization.Assumptions) :
    Formalization.Assumptions :=
  recorded ++ defaultAssumptions ++ ignoredAssumptions

/-- The default assumptions of the family record nothing on the axes the family
ignores: those are fixed by the model's standard setting, not by the variant. -/
theorem standardAssumptions_no_ignored_axis :
    ∀ p ∈ standardAssumptions, p.1 ∉ ignoredAxes := by
  intro p hp
  have hcases : p = ("communication", "local") ∨ p = ("direction", "undirected") ∨
      p = ("dynamics", "static") ∨ p = ("ids", "unique") ∨ p = ("timing", "sync") := by
    simpa [standardAssumptions] using hp
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp [ignoredAxes]

/-! ## The assumptions of the variants, in the components of the layers -/

/-- The assumptions of the variant `triangles`, in the components of the layers: a
static undirected graph, synchronous rounds, distinct identifiers, local
communication, `k ≤ n` agents, no faults, no whiteboards, anonymous nodes with port
numbers, a deterministic algorithm, an arbitrary start, an arbitrary topology, and no
knowledge of the graph parameters. -/
def TrianglesAssumptions {k : ℕ} {V L : Type*} [Fintype V]
    (G : Graphs.TemporalGraph V) (σ : Schedule.RoundSchedule (Fin k))
    (id : Graphs.Labelling k L) (Follows : ℕ → Fin k → Prop) (pos₀ : Fin k → V)
    {Prog : Type*} (alg : (ℕ × ℕ) → Prog) : Prop :=
  Graphs.Static G ∧ Graphs.Undirected (Graphs.toDigraph (G 0)) ∧
    Schedule.AgentSync σ ∧ Graphs.UniqueIds id ∧ Graphs.NoFaults Follows ∧
    Graphs.AtMostNodes k (Fintype.card V) ∧ Graphs.ArbitraryStart pos₀ ∧
    Graphs.ArbitraryTopology (G 0) ∧ Problems.KnowsNothing alg

/-- The assumptions of the variant `butterflies`: the same, with a **dispersed**
start and a **bipartite** graph. -/
def ButterfliesAssumptions {k : ℕ} {V L : Type*} [Fintype V]
    (G : Graphs.TemporalGraph V) (σ : Schedule.RoundSchedule (Fin k))
    (id : Graphs.Labelling k L) (Follows : ℕ → Fin k → Prop) (pos₀ : Fin k → V)
    {Prog : Type*} (alg : (ℕ × ℕ) → Prog) : Prop :=
  Graphs.Static G ∧ Graphs.Undirected (Graphs.toDigraph (G 0)) ∧
    Schedule.AgentSync σ ∧ Graphs.UniqueIds id ∧ Graphs.NoFaults Follows ∧
    Graphs.AtMostNodes k (Fintype.card V) ∧ Graphs.Dispersed pos₀ ∧
    Graphs.IsBipartiteTopology (G 0) ∧ Problems.KnowsNothing alg

/-! ## Sanity: the assumptions of the variants can be met -/

/-- The two-node path is connected, undirected and bipartite: it is a graph that
satisfies the assumptions of both variants of the family. -/
def twoNodeGraph : SimpleGraph (Fin 2) := SimpleGraph.pathGraph 2

/-- The two-node path is connected. -/
theorem twoNodeGraph_connected : twoNodeGraph.Connected := by
  exact SimpleGraph.pathGraph_connected 1

/-- The two-node path is bipartite. -/
theorem twoNodeGraph_isBipartite : twoNodeGraph.IsBipartite := by
  exact SimpleGraph.IsBipartite.pathGraph 2

/-- The two-node path is undirected. -/
theorem twoNodeGraph_undirected : Graphs.Undirected (Graphs.toDigraph twoNodeGraph) := by
  intro u v huv
  simp only [Graphs.toDigraph, twoNodeGraph, SimpleGraph.pathGraph_adj] at huv ⊢
  rcases huv with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- The assumptions of the variant `triangles` are satisfiable: the two-node path is
static and undirected, the fully synchronous schedule is synchronous, the two agents
have distinct identifiers, there are no faults, `k = 2 ≤ n = 2`, the start is
arbitrary, the topology is arbitrary, and the agents know nothing. -/
theorem trianglesAssumptions_satisfiable :
    ∃ (G : Graphs.TemporalGraph (Fin 2)) (σ : Schedule.RoundSchedule (Fin 2))
      (id : Graphs.Labelling 2 (Fin 2)) (Follows : ℕ → Fin 2 → Prop)
      (pos₀ : Fin 2 → Fin 2) (alg : (ℕ × ℕ) → Unit),
      TrianglesAssumptions G σ id Follows pos₀ alg := by
  have hstatic : Graphs.Static (fun _ : ℕ => twoNodeGraph) := by
    intro t
    rfl
  have hsync : Schedule.AgentSync (fun _ : ℕ => (Set.univ : Set (Fin 2))) := by
    intro t
    rfl
  have huniq : Graphs.UniqueIds (fun a : Fin 2 => a) := by
    intro a b hab
    exact hab
  have hnofaults : Graphs.NoFaults (fun _ (_ : Fin 2) => True) := by
    intro t a
    trivial
  have hcount : Graphs.AtMostNodes 2 (Fintype.card (Fin 2)) := by
    exact ⟨by simp, by simp⟩
  have hstart : Graphs.ArbitraryStart (fun (_ : Fin 2) => (0 : Fin 2)) := by
    trivial
  have htop : Graphs.ArbitraryTopology twoNodeGraph := twoNodeGraph_connected
  have hknow : Problems.KnowsNothing (fun _ : ℕ × ℕ => ()) := by
    intro p q
    rfl
  exact ⟨fun _ => twoNodeGraph, fun _ => Set.univ, fun a => a, fun _ _ => True,
    fun (_ : Fin 2) => (0 : Fin 2), fun _ : ℕ × ℕ => (), hstatic, twoNodeGraph_undirected,
    hsync, huniq,
    hnofaults, hcount, hstart, htop, hknow⟩

/-- The assumptions of the variant `butterflies` are satisfiable: the two-node path is
bipartite, and the two agents start dispersed, one on each node. -/
theorem butterfliesAssumptions_satisfiable :
    ∃ (G : Graphs.TemporalGraph (Fin 2)) (σ : Schedule.RoundSchedule (Fin 2))
      (id : Graphs.Labelling 2 (Fin 2)) (Follows : ℕ → Fin 2 → Prop)
      (pos₀ : Fin 2 → Fin 2) (alg : (ℕ × ℕ) → Unit),
      ButterfliesAssumptions G σ id Follows pos₀ alg := by
  have hstatic : Graphs.Static (fun _ : ℕ => twoNodeGraph) := by
    intro t
    rfl
  have hsync : Schedule.AgentSync (fun _ : ℕ => (Set.univ : Set (Fin 2))) := by
    intro t
    rfl
  have huniq : Graphs.UniqueIds (fun a : Fin 2 => a) := by
    intro a b hab
    exact hab
  have hnofaults : Graphs.NoFaults (fun _ (_ : Fin 2) => True) := by
    intro t a
    trivial
  have hcount : Graphs.AtMostNodes 2 (Fintype.card (Fin 2)) := by
    exact ⟨by simp, by simp⟩
  have hdispersed : Graphs.Dispersed (fun a : Fin 2 => a) := by
    intro a b hab
    exact hab
  have htop : Graphs.IsBipartiteTopology twoNodeGraph := twoNodeGraph_isBipartite
  have hknow : Problems.KnowsNothing (fun _ : ℕ × ℕ => ()) := by
    intro p q
    rfl
  exact ⟨fun _ => twoNodeGraph, fun _ => Set.univ, fun a => a, fun _ _ => True,
    fun a => a, fun _ : ℕ × ℕ => (), hstatic, twoNodeGraph_undirected, hsync, huniq,
    hnofaults,
    hcount, hdispersed, htop, hknow⟩

/-! ## Every node reported (hub task 128, APPROVAL #128, D1)

The papers ask for a count **at every node**: "The agents compute the number of butterflies
associated with each node (local count)" ([Chand2025Butterfly], §2.2, p. 2); "count the number
of triangles with a given node as a vertex" ([Chand2026Triangle], Problem 1(a), p. 4), "each
agent (at a node) outputs (i) a node-based triangle count" (Abstract).  Read on the agents of
an execution, that is `ReportsEveryNode`: every node carries an agent, and every agent reports
the count of the node it stands on.  Asking only the second half lets every agent walk to one
node and report its count, with `n - 1` nodes unreported (`gathered_not_reportsEveryNode`). -/

/-- **Every node reported**, read on the agents in one round: every node `v` carries an agent
(`pos` is onto), and every agent `i` reports `some (count (pos i))`, the count of the node it
stands on.  `count` is the count of the graph at each node (`Specs.trianglesAt G` or
`Specs.butterfliesAt G`). -/
def ReportsEveryNode {ι : Type*} (count : V → ℕ) (pos : ι → V) (out : ι → Option ℕ) : Prop :=
  (∀ v, ∃ i, pos i = v) ∧ ∀ i, out i = some (count (pos i))

/-- **Every node gets its count**: if every node is reported, then at every node `v` some agent
stands and reports `count v`. -/
theorem ReportsEveryNode.exists_report {ι : Type*} {count : V → ℕ} {pos : ι → V}
    {out : ι → Option ℕ} (h : ReportsEveryNode count pos out) (v : V) :
    ∃ i, pos i = v ∧ out i = some (count v) := by
  obtain ⟨i, hi⟩ := h.1 v
  exact ⟨i, hi, hi ▸ h.2 i⟩

/-- **The reports of the agents meet the spec predicate**: if every node is reported, then the
number reported at each node (by any agent standing there) is the spec's
`Specs.CountsSubgraphs`. -/
theorem ReportsEveryNode.goal [Fintype V] {ι : Type*} {cnt : SimpleGraph V → V → ℕ}
    {G : SimpleGraph V} {pos : ι → V} {out : ι → Option ℕ}
    (h : ReportsEveryNode (cnt G) pos out) :
    ∃ rep : V → ℕ, Goal cnt G rep ∧ ∀ v, ∃ i, pos i = v ∧ out i = some (rep v) :=
  ⟨cnt G, fun _ => rfl, h.exists_report⟩

/-- **Sanity (non-degenerate), triangles**: on the one-node graph, the one agent on the node
reporting `0` reports every node. -/
theorem trivial_reportsEveryNode_triangles :
    ReportsEveryNode (Specs.trianglesAt trivialGraph) (fun _ : Fin 1 => (0 : Fin 1))
      (fun _ => some 0) := by
  refine ⟨fun v => ⟨0, Subsingleton.elim _ _⟩, fun _ => ?_⟩
  rw [trianglesAt_trivialGraph]

/-- **Sanity (non-degenerate), butterflies**: on the one-node graph, the one agent on the node
reporting `0` reports every node. -/
theorem trivial_reportsEveryNode_butterflies :
    ReportsEveryNode (Specs.butterfliesAt trivialGraph) (fun _ : Fin 1 => (0 : Fin 1))
      (fun _ => some 0) := by
  refine ⟨fun v => ⟨0, Subsingleton.elim _ _⟩, fun _ => ?_⟩
  rw [butterfliesAt_trivialGraph]

/-- **Sanity (non-trivial)**: no report meets the goal when an agent reports nothing. -/
theorem not_reportsEveryNode_of_none {ι : Type*} {count : V → ℕ} {pos : ι → V}
    {out : ι → Option ℕ} (i : ι) (hi : out i = none) : ¬ ReportsEveryNode count pos out := by
  intro h
  rw [h.2 i] at hi
  exact Option.some_ne_none _ hi

/-- **The gathered run on the two-node path meets the per-agent reading**: both agents stand on
node `0` and report the count there; every agent reports the count of its own node. -/
theorem gathered_reportsOwnNode (count : Fin 2 → ℕ) :
    ∀ i : Fin 2, (fun _ : Fin 2 => some (count 0)) i =
      some (count ((fun _ : Fin 2 => (0 : Fin 2)) i)) :=
  fun _ => rfl

/-- **Sanity (D1 is not vacuous)**: the gathered run on the two-node path, both agents on node
`0` reporting its count, does **not** report every node: node `1` carries no agent.  The
per-agent reading alone accepts it (`gathered_reportsOwnNode`). -/
theorem gathered_not_reportsEveryNode (count : Fin 2 → ℕ) :
    ¬ ReportsEveryNode count (fun _ : Fin 2 => (0 : Fin 2)) (fun _ => some (count 0)) := by
  rintro ⟨hon, -⟩
  obtain ⟨i, hi⟩ := hon 1
  exact absurd hi (by simp)

/-- **The gathered run on the two-node path, with the butterfly count of the path**: it fails
the goal (the instance of `gathered_not_reportsEveryNode` on `twoNodeGraph`). -/
theorem gathered_twoNodeGraph_not_reportsEveryNode :
    ¬ ReportsEveryNode (Specs.butterfliesAt twoNodeGraph) (fun _ : Fin 2 => (0 : Fin 2))
      (fun _ => some (Specs.butterfliesAt twoNodeGraph 0)) ∧
    ¬ ReportsEveryNode (Specs.trianglesAt twoNodeGraph) (fun _ : Fin 2 => (0 : Fin 2))
      (fun _ => some (Specs.trianglesAt twoNodeGraph 0)) :=
  ⟨gathered_not_reportsEveryNode _, gathered_not_reportsEveryNode _⟩

end MobilityMatters.Survey.SubgraphCountingAgents
