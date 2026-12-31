module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Graphs.Agents
public import MobilityMatters.Graphs.AgentsRound
public import MobilityMatters.Graphs.Dynamics
public import MobilityMatters.Problems.Exploration
public import MobilityMatters.Problems.Other
public import MobilityMatters.Specs.Graphs
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/Rendezvous/Models.lean`.
-/

/-!
# Rendezvous: the goal of the family, once

The survey's family `rendezvous` has eight variants.  Its goal is the same in all
of them -- **the two agents meet** -- and what changes from variant to variant is
the *environment*: the graph, the way the agents are woken up, whether they carry
identifiers, and whether they move in rounds or continuously.  So the goal has a
small number of *readings*, and the measures in which it is met are the same
everywhere.

This file fixes that goal, once, on top of the generic layers:

* `MobilityMatters.Common.Goals` gives the temporal vocabulary -- in particular
  `FirstTime`, the round at which a property holds for the first time, which is
  the *time measure* of the family;
* `MobilityMatters.Common.Round` gives the Look--Compute--Move engine
  (`System`, `Algorithm`, `Execution`), in which a run of two agents on a graph is
  an `Execution`; and
* `MobilityMatters.Common.Memory` gives the *memory measure*, `Common.bits`: the
  number of bits an agent needs for its internal state.

The specification predicate of the family is the one already written down in
`MobilityMatters.Specs` and tagged `-- problem: rendezvous`: `Specs.Meet`, "two
agents are at the same node in the same round".  The goal readings below are built
on that predicate, not on a second copy of it.

## The model

Two agents, `Fin 2`, move on the nodes of a graph; `pos t i` is the node of agent
`i` in round `t`.  A *meeting* is one of two things:

* **at a node**: `pos t 0 = pos t 1`.  This is the reading of the six
  *synchronous* variants of the family.
* **inside an edge**: the two agents traverse the same edge in opposite directions
  during the same round and pass each other inside it.  This is the extra reading
  the two *asynchronous* variants allow: [Pelc2019Survey], §2, "In the case of
  rendezvous in networks, meeting of the agents is defined as being at the same
  node in the same time or as being in the same point of an edge at the same time
  (we will further discuss submodels in which one or the other of these
  definitions is applied)".

The `start` axis of the family is realised by the round **schedule**: a
simultaneous start activates both agents in every round, and a delayed start
wakes the second agent at round `τ`; the delay `τ` is unknown to the agents
([Dessmark2006Deterministic], §1; [Pelc2019Survey], §2).

## The variants and their Lean components

| variant | its assumptions (from the JSON) | the Lean component for each |
|---|---|---|
| `labelled` | `direction = undirected`, `dynamics = static`, `graph-size = finite`, `ids = unique`, `timing = sync` | goal `MeetAtNode`; `direction` → `Graphs.Undirected`; `dynamics` → `Graphs.Static`; `graph-size` → `Problems.FiniteGraph`; `ids` → `Graphs.UniqueIds`; `timing` → `Schedule.IsFSync`; `topology` (implicit) → `Graphs.ArbitraryTopology`; the agents' Look–Compute–Move system → `Graphs.AgentsRound.agentSystem` (on `Graphs.AgentsRound.PortGraph`); the model of the variant → **PENDING** `MobilityMatters/Survey/Rendezvous/Labelled.lean` |
| `labelled-trees` | `direction = undirected`, `dynamics = static`, `graph-size = finite`, `ids = unique`, `timing = sync`, `topology = tree` | goal `MeetAtNode`; `topology` → `Graphs.IsTreeTopology`; the rest as in `labelled`; the model of the variant → **PENDING** `MobilityMatters/Survey/Rendezvous/LabelledTrees.lean` |
| `labelled-rings-simultaneous` | `direction = undirected`, `dynamics = static`, `graph-size = finite`, `ids = unique`, `start = simultaneous`, `timing = sync`, `topology = ring` | goal `MeetAtNode`; `topology` → `Graphs.IsRing`; `start` → `Problems.Simultaneous` and the schedule `simultaneousSchedule`; the rest as in `labelled`; the model of the variant → **PENDING** `MobilityMatters/Survey/Rendezvous/LabelledRingsSimultaneous.lean` |
| `infinite-degrees` | `direction = undirected`, `dynamics = static`, `ids = unique`, `timing = sync` | goal `MeetAtNode`; `graph-size` (implicit) → `Problems.CountableGraph`, the value whose degrees may be infinite; the rest as in `labelled`; the model of the variant → **PENDING** `MobilityMatters/Survey/Rendezvous/InfiniteDegrees.lean` |
| `anonymous` | `direction = undirected`, `dynamics = static`, `graph-size = finite`, `timing = sync` | goal `MeetAtNode`; `ids` (implicit) → `Graphs.Anonymous`; the memory measure → `Common.bits` (as `MemoryBits`) and `Problems.LogMemory`; the rest as in `labelled`; the view of a node (the *quotient graph* of [Czyzowicz2012Forget]) → **PENDING** `MobilityMatters/Survey/Rendezvous/Anonymous.lean` |
| `anonymous-trees-simultaneous` | `direction = undirected`, `dynamics = static`, `graph-size = finite`, `start = simultaneous`, `timing = sync`, `topology = tree` | goal `MeetAtNode`; `ids` (implicit) → `Graphs.Anonymous`; `topology` → `Graphs.IsTreeTopology`; `start` → `Problems.Simultaneous` and the schedule `simultaneousSchedule`; the rest as in `anonymous`; the model of the variant → **PENDING** `MobilityMatters/Survey/Rendezvous/AnonymousTreesSimultaneous.lean` |
| `async` | `direction = undirected`, `dynamics = static`, `graph-size = finite`, `ids = unique` | goal `Meet` (at a node *or* inside an edge); `timing` (implicit) → `Schedule.IsAsync`; the rest as in `labelled`; the bridge from an asynchronous schedule to a run → **PENDING** `MobilityMatters/Graphs/AgentsRound.lean`; the model of the variant → `Models/Async.lean` (`model_async`; D1 applied: a node meeting or a swap in one fair atomic round) |
| `async-anonymous` | `direction = undirected`, `dynamics = static`, `graph-size = finite` | goal `Meet`; `ids` (implicit) → `Graphs.Anonymous`; `timing` (implicit) → `Schedule.IsAsync`; the rest as in `async`; the model of the variant → `Models/AsyncAnonymous.lean` (`model_async_anonymous`; D1 applied as for `async`); the two-agent characterization uses `StartsFeasible` |

The JSON records, for each variant, the values of the axes that the variant
states explicitly: `dynamics`, `direction`, `graph-size`, `ids`, `start`, `timing`
and `topology`.  The values it leaves out are read off the title of the variant
and off the origin of the axis, and in this family each of them is the level-0
value of its axis: `graph-size = countable` (the variant `infinite-degrees`,
"graphs with infinite degrees"), `start = delay` (every variant but the two
`*-simultaneous` ones, whose bounds are stated "even with simultaneous start"),
`ids = anonymous` (the variants whose title says "Anonymous agents"), `timing =
async` (the variants whose title says "Asynchronous"), and `topology = arbitrary`
(the variants whose title says "arbitrary finite graphs").  Each of these values
is *already defined* in the layer it belongs to (`MobilityMatters.Problems` for
the family's own two axes `graph-size` and `start`, `MobilityMatters.Graphs` for
`ids`, `dynamics`, `direction` and `topology`, `MobilityMatters.Schedule` for
`timing`); this file does not redefine any of them.

The remaining axes of the model `mobile-agents-on-graphs` are not recorded for
any variant of the family.  For a rendezvous instance they read as follows, and
each of them is again a definition that already exists:

| axis | the value for a rendezvous instance | the Lean component |
|---|---|---|
| `count` | two agents | `Graphs.AnyCount` |
| `algorithm` | deterministic | `Graphs.DeterministicStep` |
| `communication` | none: an agent observes only the number of agents at its node -- which is exactly what lets it detect a meeting | `Graphs.silentView` |
| `faults` | none | `Graphs.NoFaults` |
| `node-memory` | none: no whiteboards | `Graphs.NoWhiteboard` |
| `node-ids` | anonymous: the nodes carry no names, only port numbers | `Graphs.PortNumbering` |

The claims of the family are stated over a model of it, in the namespace
`MobilityMatters.Formalization.Claims.rendezvous`.  The model of each variant is
to be written in a sibling file `MobilityMatters/Survey/Rendezvous/<Variant>.lean`,
and the status of every obligation is in `verify/survey/rendezvous.md`.

## What is proved here

* The goal readings are related to one another: a meeting at a node is a meeting,
  and the two readings coincide in a model in which the agents cannot cross inside
  an edge.
* The `start` axis is realised by the schedule: a simultaneous start is the delay
  `τ = 0`, and the delayed schedule is a legal one.
* The three toy executions of the file are legal runs of two agents on a graph
  (`Specs.MovesAlongEdges` on the two-node graph).
* **Sanity.**  Each goal is satisfiable on a trivial instance -- two agents that
  start on the same node have met in round `0`, and two agents that swap places
  have met inside the edge -- and none of them is trivially true: two agents that
  stand on different nodes and never move do not meet.
* A crossing on a run that moves along edges is a traversal of one edge in both directions
  (`crossInEdge_adj`).

## Task 309: the records of `async` and `async-anonymous`

The approved contract includes the D1, R1 and R7 generator changes applied on 27 Nov 2026.

| record | Lean | status |
|---|---|---|
| goal of both variants: meeting at a node or inside an edge (D1; DeMarco §1.2 p.316-317, Czyzowicz p.1-2) | `Meet`, `CrossInEdge`; generated goal `Family.Rendezvous.GoalAsync.meaning` | D1 applied: a node meeting or a swap in one fair atomic round |
| [DeMarco2006Asynchronous] Thm 4.1 p.324, known bound on the size | `obligation_DeMarco2006Asynchronous_async_0_at_model` | STATED ONLY at the canonical known-bound alias (R1) |
| [Czyzowicz2012Everywhere], finite | `obligation_Czyzowicz2012Everywhere_async_1` | STATED ONLY (R2: finite graphs only, with the D1 meeting goal) |
| [Dieudonne2015Polynomial], poly(n, log λ) | `obligation_Dieudonne2015Polynomial_async_2` | STATED ONLY as finite; the cost bound NOT STATED (R3, D3: cost is not epoch time) |
| optimality, memory, both variants | -- | no declaration (R4, R8: unrestricted memory) |
| optimality, time, both variants | -- | no declaration (R5, R9) |
| open question, optimal-cost asynchronous rendezvous ([Pelc2019Survey] §5 p.25) | `open_async_rendezvous_0` (a comment in the claims file) | NOT STATED: the question is about cost, which the model does not measure; its trivial discharge (`Proofs.lean`, `open_async_rendezvous_0`) settles nothing (R6) |
| [Guilbault2011Asynchronous] Thm 1 p.431, the characterisation | `obligation_Guilbault2011Asynchronous_async_anonymous_0_at_model`; `StartsFeasible` | STATED ONLY (R7 applied): `ClaimOn` for feasible starts and impossibility for infeasible starts, both with exactly two agents |
| sanity of both models | `AsyncSanity.lean` (#1422), `AsyncNodeOnly.lean` (#1423), `GuilbaultRing.lean` (#1424) | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous

open MobilityMatters.Common
open MobilityMatters.Goals (FirstTime FirstTime_spec FirstTime_eq_zero)
open MobilityMatters.Problems (CountableGraph LocallyFiniteGraph FiniteGraph Delay Simultaneous
  LogMemory)
open MobilityMatters.Graphs (Anonymous UniqueIds Static Undirected ArbitraryTopology IsRing
  IsTreeTopology)
open MobilityMatters.Schedule (IsFSync IsSSync RoundSchedule)

variable {V : Type*}

/-! ## The two agents and their run -/

/-- The **two agents** of a rendezvous instance.  The family is about two agents
meeting ([Pelc2019Survey], §2: "we will call it rendezvous also in this case"). -/
abbrev TwoAgents := Fin 2

/-- The **positions of the two agents**: the node of each agent in each round.
This is the shape the spec predicate `MobilityMatters.Specs.Meet` takes. -/
abbrev Positions (V : Type*) := ℕ → TwoAgents → V

/-- The **positions of the two agents in an execution** of the Look–Compute–Move
engine: the node each agent occupies at the beginning of each round. -/
def positions {sys : System TwoAgents} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) : ℕ → TwoAgents → sys.Pos :=
  fun t i => (e.conf t i).1.1

/-! ## The readings of the goal -/

/-- The two agents are at the same node in round `t`. -/
def AtSameNode {V : Type*} (pos : Positions V) (t : ℕ) : Prop :=
  pos t 0 = pos t 1

/-- **Meeting at a node** -- the goal of the six *synchronous* variants of the
family: the two agents are at the same node in the same round.  This is the spec
predicate `MobilityMatters.Specs.Meet` (tagged `-- problem: rendezvous`), read as
a property of a run; it is not a second copy of it. -/
def MeetAtNode {V : Type*} (pos : Positions V) : Prop :=
  MobilityMatters.Specs.Meet pos

/-- **Crossing inside an edge** -- the second way of meeting, which the two
*asynchronous* variants of the family allow: the two agents traverse the same
edge in opposite directions during the same round, and so pass each other inside
it ([Pelc2019Survey], §2).  The two agents are on *different* nodes in the round
`t`, so a crossing is not a meeting at a node. -/
def CrossInEdge {V : Type*} (pos : Positions V) (t : ℕ) : Prop :=
  ∃ u v, u ≠ v ∧ pos t 0 = u ∧ pos t 1 = v ∧ pos (t + 1) 0 = v ∧ pos (t + 1) 1 = u

/-- **Meeting** -- the goal of the family: the two agents meet, at a node or inside
an edge.  This is the goal of the two *asynchronous* variants; in the six
synchronous variants it is read as `MeetAtNode`. -/
def Meet {V : Type*} (pos : Positions V) : Prop :=
  MeetAtNode pos ∨ ∃ t, CrossInEdge pos t

/-- **A crossing is a traversal of one edge in both directions** (task 309, review of 25 Nov).
`CrossInEdge` is stated on positions alone; on a run whose agents move along edges or stay
(`Specs.MovesAlongEdges`), the two swapped nodes are adjacent in the graph of that round, so the
two agents traversed the edge `{u, v}` in opposite directions.  In a simple graph there is one
such edge.  In the graph-agent engine a port graph has no parallel edges either (distinct ports
of a node lead to distinct neighbours, `Graphs.AgentsRound.PortGraph.nbr_inj`) and every port is
below the degree bound (`PortGraph.degree_le`), so a swap in one round is a crossing inside one
edge. -/
theorem crossInEdge_adj {V : Type*} {G : ℕ → SimpleGraph V} {pos : Positions V}
    (hm : MobilityMatters.Specs.MovesAlongEdges G pos) {t : ℕ} (h : CrossInEdge pos t) :
    (G t).Adj (pos t 0) (pos t 1) ∧ (G t).Adj (pos t 1) (pos t 0) := by
  obtain ⟨u, v, huv, h0, h1, h0', h1'⟩ := h
  have a0 := hm t 0
  have a1 := hm t 1
  rw [h0, h0'] at a0
  rw [h1, h1'] at a1
  rw [h0, h1]
  exact ⟨a0.resolve_left (fun e => huv e.symm), a1.resolve_left huv⟩

/-- **Meeting with detection** -- the two agents meet *and both of them know it*.
`declares t i` says that agent `i` declares, in round `t`, that it has met the
other agent.  The survey's data records no detection axis for the family; this
definition makes explicit what the two readings above leave implicit, and it is
the shape a model of the family uses when the meeting has to be *reported* (as in
`MobilityMatters.Specs.GathersInGraph`, where the agents declare the gathering).
A meeting at a node is detected by both agents: the agents of a rendezvous
instance read only the number of agents at their own node (`Graphs.silentView`),
and that number is `2` exactly when the meeting happens. -/
def MeetDetected {V : Type*} (pos : Positions V)
    (declares : ℕ → TwoAgents → Prop) : Prop :=
  Meet pos ∧ ∃ t, declares t 0 ∧ declares t 1

/-- **Meeting at a node** is *some* round in which the two agents are at the same
node. -/
theorem meetAtNode_iff {V : Type*} (pos : Positions V) :
    MeetAtNode pos ↔ ∃ t, AtSameNode pos t := by
  simp [MeetAtNode, MobilityMatters.Specs.Meet, AtSameNode]

/-- The general goal of the family is *some* round in which the agents are at the
same node or cross inside an edge. -/
theorem meet_iff_exists {V : Type*} (pos : Positions V) :
    Meet pos ↔ ∃ t, AtSameNode pos t ∨ CrossInEdge pos t := by
  constructor
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · exact ⟨t, Or.inl ht⟩
    · exact ⟨t, Or.inr ht⟩
  · rintro ⟨t, ht | ht⟩
    · exact Or.inl ⟨t, ht⟩
    · exact Or.inr ⟨t, ht⟩

/-- **A meeting at a node is a meeting**: the node reading is the stronger one. -/
theorem meetAtNode_meet {V : Type*} (pos : Positions V) :
    MeetAtNode pos → Meet pos := fun h => Or.inl h

/-- **In a model in which the two agents cannot cross inside an edge, the two
readings of the goal coincide.**  This is the situation of the six *synchronous*
variants, where a meeting is by definition a meeting at a node. -/
theorem meetAtNode_iff_of_noCrossing {V : Type*} (pos : Positions V)
    (h : ∀ t, ¬ CrossInEdge pos t) : Meet pos ↔ MeetAtNode pos := by
  constructor
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · exact ⟨t, ht⟩
    · exact absurd ht (h t)
  · exact fun h' => meetAtNode_meet pos h'

/-! ## The measures -/

/-- The **time of the meeting**: the number of rounds until the two agents are at
the same node for the first time.  This is the `time` measure of the family: the
bounds of [Dessmark2006Deterministic] (`O(n + log λ)` rounds in trees, `Θ(d log λ)`
on a ring) and of [TaShma2014Deterministic] (`Õ(n⁵ log λ)`) are bounds on it. -/
noncomputable abbrev MeetTime {V : Type*} (pos : Positions V)
    (h : ∃ t, pos t 0 = pos t 1) : ℕ :=
  Measures.firstTime (P := fun t => pos t 0 = pos t 1) (c := fun t => t) h

/-- The time of the meeting is the round of the first success. -/
theorem meetTime_spec {V : Type*} (pos : Positions V)
    (h : ∃ t, pos t 0 = pos t 1) :
    pos (MeetTime pos h) 0 = pos (MeetTime pos h) 1 :=
  Measures.firstTime_spec (P := fun t => pos t 0 = pos t 1) (c := fun t => t) (h := h)

/-- The time of the meeting is `0` exactly when the agents are at the same node in
round `0`. -/
theorem meetTime_eq_zero {V : Type*} (pos : Positions V)
    (h : ∃ t, pos t 0 = pos t 1) :
    MeetTime pos h = 0 ↔ pos 0 0 = pos 0 1 :=
  Measures.firstTime_eq_zero_iff (P := fun t => pos t 0 = pos t 1) (c := fun t => t) (h := h)

/-- The **time of the meeting**, counting a crossing inside an edge as a meeting:
the first round in which the two agents meet, in either of the two readings. -/
noncomputable abbrev MeetingTime {V : Type*} (pos : Positions V) (h : Meet pos) : ℕ :=
  Measures.firstTime (P := fun t => AtSameNode pos t ∨ CrossInEdge pos t)
    (c := fun t => t) ((meet_iff_exists pos).1 h)

/-- The time of the meeting is the round of the first success. -/
theorem meetingTime_spec {V : Type*} (pos : Positions V) (h : Meet pos) :
    AtSameNode pos (MeetingTime pos h) ∨ CrossInEdge pos (MeetingTime pos h) :=
  Measures.firstTime_spec (P := fun t => AtSameNode pos t ∨ CrossInEdge pos t)
    (c := fun t => t) (h := (meet_iff_exists pos).1 h)

/-- The **memory measure** of the family: the number of bits an agent needs for its
internal state.  It is the measure of the layer `MobilityMatters.Common.Memory`,
`Common.bits`, instantiated at the state type of the agent.  This is the measure
the two *anonymous* variants of the family are about: `Θ(log n)` bits are necessary
and sufficient on a ring ([Czyzowicz2012Forget]), and `O(log ν + log log n)` bits
suffice in a tree with `ν` leaves when the agents start simultaneously
([Fraigniaud2013Delays]).  The shape of such a bound is `Problems.LogMemory`. -/
abbrev MemoryBits {S : Type*} [Fintype S] : ℕ := Common.bits (S := S)

/-- An agent with a single state needs no memory at all. -/
theorem memoryBits_unit : MemoryBits (S := Unit) = 0 := Common.bits_unit

/-- An agent with `c` states needs `⌈log₂ c⌉` bits. -/
theorem memoryBits_fin (c : ℕ) : MemoryBits (S := Fin c) = Nat.clog 2 c := Common.bits_fin c

/-- The memory measure grows with the number of states of the agent. -/
theorem memoryBits_mono {S S' : Type*} [Fintype S] [Fintype S']
    (h : Fintype.card S ≤ Fintype.card S') : MemoryBits (S := S) ≤ MemoryBits (S := S') := by
  have h2 : Fintype.card S' ≤ 2 ^ Common.bits (S := S') :=
    (Common.bits_le_iff (S := S') (k := Common.bits (S := S'))).mp le_rfl
  show Common.bits (S := S) ≤ Common.bits (S := S')
  exact (Common.bits_le_iff (S := S) (k := Common.bits (S := S'))).2 (le_trans h h2)

/-- **The shape of an `O(log n)` bound on the memory of the family**: an agent with
at most `2 ^ (c * log₂ n)` states needs at most `c * log₂ n` bits, and that is
`Problems.LogMemory c b n`. -/
theorem memoryBits_le_of_logMemory {S : Type*} [Fintype S] (c n : ℕ)
    (h : Fintype.card S ≤ 2 ^ (c * Nat.log 2 n)) : LogMemory c (MemoryBits (S := S)) n := by
  unfold LogMemory
  simp only [MemoryBits]
  exact (Common.bits_le_iff (S := S) (k := c * Nat.log 2 n)).2 h

/-! ## The `start` axis: the schedules -/

/-- The **schedule of a simultaneous start**: both agents act in every round.  This
is the `start = simultaneous` value of the family's `start` axis. -/
def simultaneousSchedule : RoundSchedule TwoAgents := fun _ => Set.univ

/-- The **schedule of a delayed start**: agent `0` acts from round `0` on, and
agent `1` is woken up at round `τ`; the delay `τ` is unknown to the agents
(`start = delay`, the level-0 value of the axis, which every variant of the
family but the two *simultaneous* ones leaves implicit). -/
def delayedSchedule (τ : ℕ) : RoundSchedule TwoAgents :=
  fun t => if t < τ then {0} else Set.univ

/-- The simultaneous schedule is fully synchronous. -/
theorem simultaneousSchedule_isFSync : IsFSync simultaneousSchedule := by
  intro t
  rfl

/-- **A simultaneous start is a delay of `0`.**  This is the relation between the
two values of the family's `start` axis. -/
theorem simultaneousSchedule_eq_delayed_zero :
    simultaneousSchedule = delayedSchedule 0 := rfl

/-- The delayed schedule is semi-synchronous: it activates at least one agent in
every round, and it activates every agent in infinitely many rounds.  So a
delayed start is a legal schedule of the Look–Compute–Move engine, and an
algorithm that meets under it meets under every delay. -/
theorem delayedSchedule_isSSync (τ : ℕ) : IsSSync (delayedSchedule τ) := by
  refine ⟨fun t => ?_, fun a t => ?_⟩
  · by_cases h : t < τ
    · have h' : delayedSchedule τ t = {0} := by simp [delayedSchedule, h]
      rw [h']
      exact Set.singleton_nonempty 0
    · have h' : delayedSchedule τ t = Set.univ := by simp [delayedSchedule, h]
      rw [h']
      exact Set.univ_nonempty
  · fin_cases a
    · exact ⟨t, le_rfl, by simp [delayedSchedule]⟩
    · refine ⟨max t τ, le_max_left _ _, ?_⟩
      have hle : τ ≤ max t τ := le_max_right t τ
      have hlt : ¬ (max t τ < τ) := by omega
      simp [delayedSchedule, hlt]

/-- The agent that is woken up late is the one the delay is about: the first
agent acts from round `0` on, and the second one only from round `τ` on. -/
theorem delayedSchedule_mem {τ : ℕ} (t : ℕ) :
    (1 : TwoAgents) ∈ delayedSchedule τ t ↔ τ ≤ t := by
  by_cases h : t < τ
  · simp [delayedSchedule, h, Set.mem_singleton_iff]
  · have hle : τ ≤ t := by omega
    simp [delayedSchedule, h, hle]

/-! ## A toy model: two agents on the two-node graph -/

/-- The **two-node graph**: `0` and `1` are joined by one edge.  It is the
smallest instance on which a rendezvous can be witnessed. -/
def twoNodeGraph : SimpleGraph (Fin 2) := ⊤

/-- A **toy rendezvous system**: two agents on the two-node graph, without lights.
An agent sees the node of both agents and its own index; its action is the node
to move to (`none` = stay put). -/
def toySystem : System TwoAgents where
  Pos := Fin 2
  Light := Unit
  Snap := (Fin 2 → Fin 2) × Fin 2
  Act := Option (Fin 2)
  Adv := Unit
  look := fun _ c i => (fun j => (c j).1, i)
  move := fun _ c i a => match a with
    | none => (c i).1
    | some v => v

/-- The **staying algorithm**: an agent never moves.  Under it, two agents that
start on different nodes never meet. -/
def toyStay : Algorithm toySystem Unit where
  init := ()
  initLight := ()
  compute := fun _ _ => ((), (), none)

/-- The **following algorithm**: an agent moves to the node the other agent is on.
On the two-node graph the two agents then swap places in every round, so they
cross inside the edge without ever being on the same node. -/
def toyFollow : Algorithm toySystem Unit where
  init := ()
  initLight := ()
  compute := fun _ (view, me) => ((), (), some (view me.rev))

/-- The configuration of the **staying execution**: agent `i` stands on node `i`. -/
def toyStayConf (_ : ℕ) : Configuration toySystem Unit :=
  fun i => ((((i : Fin 2) : toySystem.Pos), (() : toySystem.Light)), ())

/-- A fully synchronous execution in which the two agents never move: they start
on different nodes and stay there, so they never meet. -/
def toyStayExec : Execution toySystem toyStay where
  conf := toyStayConf
  sched := fun _ => Set.univ
  adv := fun _ => ()
  step_eq := by
    intro t
    funext i
    simp [step, toySystem, toyStay, toyStayConf]

/-- The configuration of the **meeting execution**: both agents stand on node `0`,
so they have met in round `0`. -/
def toyMeetConf (_ : ℕ) : Configuration toySystem Unit :=
  fun _ => ((((0 : Fin 2) : toySystem.Pos), (() : toySystem.Light)), ())

/-- A fully synchronous execution in which the two agents start on the same node
and stay there: they have met in round `0`. -/
def toyMeetExec : Execution toySystem toyStay where
  conf := toyMeetConf
  sched := fun _ => Set.univ
  adv := fun _ => ()
  step_eq := by
    intro t
    funext i
    simp [step, toySystem, toyStay, toyMeetConf]

/-- The positions of the two agents in the **crossing execution**: they start on
their own node and swap places in every round. -/
def swapPos : ℕ → Fin 2 → Fin 2
  | 0, i => i
  | t + 1, i => swapPos t i.rev

/-- The configuration of the **crossing execution**: the two agents swap places
in every round. -/
def toyCrossConf (t : ℕ) : Configuration toySystem Unit :=
  fun i => ((((swapPos t i : Fin 2) : toySystem.Pos), (() : toySystem.Light)), ())

/-- A fully synchronous execution in which the two agents swap places in every
round: they cross inside the edge in every round, and they are never on the same
node. -/
def toyCrossExec : Execution toySystem toyFollow where
  conf := toyCrossConf
  sched := fun _ => Set.univ
  adv := fun _ => ()
  step_eq := by
    intro t
    funext i
    simp [step, toySystem, toyFollow, toyCrossConf, swapPos]

/-- The **positions of the two agents** in the staying execution: agent `i` stands
on node `i`, for ever. -/
def stayPositions : ℕ → TwoAgents → Fin 2 := fun _ i => i

/-- The **positions of the two agents** in the meeting execution: both stand on
node `0`, for ever. -/
def meetPositions : ℕ → TwoAgents → Fin 2 := fun _ _ => 0

/-- The **positions of the two agents** in the crossing execution: they swap places
in every round. -/
def crossPositions : ℕ → TwoAgents → Fin 2 := swapPos

/-- The staying execution has the positions `stayPositions`. -/
theorem positions_toyStayExec : positions toyStayExec = stayPositions := by
  funext t i
  rfl

/-- The meeting execution has the positions `meetPositions`. -/
theorem positions_toyMeetExec : positions toyMeetExec = meetPositions := by
  funext t i
  rfl

/-- The crossing execution has the positions `crossPositions`. -/
theorem positions_toyCrossExec : positions toyCrossExec = crossPositions := by
  funext t i
  rfl

/-- In the crossing execution the two agents are on different nodes in every
round. -/
theorem swapPos_ne {t : ℕ} : swapPos t 0 ≠ swapPos t 1 := by
  induction t with
  | zero =>
      exact (by decide : (0 : Fin 2) ≠ 1)
  | succ t ih =>
      have h0 : swapPos (t + 1) 0 = swapPos t 1 := by
        simp [swapPos, (show (0 : Fin 2).rev = 1 from by decide)]
      have h1 : swapPos (t + 1) 1 = swapPos t 0 := by
        simp [swapPos, (show (1 : Fin 2).rev = 0 from by decide)]
      rw [h0, h1]
      exact Ne.symm ih

/-- `swapPos t` is a permutation of the two nodes: in every round the two agents
occupy the two different nodes, and they swap in the next one. -/
theorem swapPos_injective {t : ℕ} : Function.Injective (swapPos t) := by
  induction t with
  | zero => intro a b hab; exact hab
  | succ t ih =>
      intro a b hab
      have h1 : swapPos t a.rev = swapPos t b.rev := by simpa [swapPos] using hab
      have h2 : a.rev = b.rev := ih h1
      have h3 := congrArg Fin.rev h2
      simpa using h3

/-- On the two nodes, no node is the reverse of itself. -/
theorem rev_ne_self (a : Fin 2) : a.rev ≠ a := by
  fin_cases a <;> decide

/-- **The staying execution moves along the edges of the two-node graph**: it is a
legal run of two agents on a graph. -/
theorem toyStayExec_movesAlongEdges :
    MobilityMatters.Specs.MovesAlongEdges (fun _ => twoNodeGraph) (positions toyStayExec) := by
  intro t a
  exact Or.inl (by simp [positions_toyStayExec, stayPositions])

/-- **The meeting execution moves along the edges of the two-node graph.** -/
theorem toyMeetExec_movesAlongEdges :
    MobilityMatters.Specs.MovesAlongEdges (fun _ => twoNodeGraph) (positions toyMeetExec) := by
  intro t a
  exact Or.inl (by simp [positions_toyMeetExec, meetPositions])

/-- **The crossing execution moves along the edges of the two-node graph**: the two
agents swap places, and the two nodes are joined by an edge. -/
theorem toyCrossExec_movesAlongEdges :
    MobilityMatters.Specs.MovesAlongEdges (fun _ => twoNodeGraph) (positions toyCrossExec) := by
  intro t a
  refine Or.inr ?_
  have hne : swapPos t a ≠ swapPos t a.rev := by
    intro h
    exact rev_ne_self a (swapPos_injective h.symm)
  simp [positions_toyCrossExec, crossPositions, swapPos, twoNodeGraph, hne]

/-! ## Sanity: the goals can be met, and they are not met by every run -/

/-- **The node meeting is satisfiable**: two agents that start on the same node have
met in round `0`. -/
theorem meetAtNode_of_same_start {V : Type*} (v : V) :
    MeetAtNode (fun _ _ => v) := ⟨0, rfl⟩

/-- **The node meeting is satisfiable on a trivial instance**: the two agents of
the meeting execution stand on the same node from the beginning. -/
theorem meetPositions_meets : MeetAtNode meetPositions := ⟨0, rfl⟩

/-- **The node meeting is not trivially true**: the two agents of the staying
execution stand on different nodes and never move, so they never meet. -/
theorem stayPositions_not_meets : ¬ MeetAtNode stayPositions := by
  rintro ⟨t, ht⟩
  have h : (0 : Fin 2) = 1 := ht
  exact (by decide : (0 : Fin 2) ≠ 1) h

/-- **The family goal is satisfiable**: a meeting at a node is a meeting. -/
theorem meetPositions_meet : Meet meetPositions := Or.inl meetPositions_meets

/-- **The family goal is not trivially true**: the two agents of the staying
execution never meet, neither at a node nor inside an edge. -/
theorem stayPositions_not_meet : ¬ Meet stayPositions := by
  intro h
  rcases h with h | ⟨t, u, v, huv, h0, h1, h2, h3⟩
  · exact stayPositions_not_meets h
  · have h0' : (0 : Fin 2) = u := by simpa [stayPositions] using h0
    have h3' : (1 : Fin 2) = u := by simpa [stayPositions] using h3
    exact (by decide : (0 : Fin 2) ≠ 1) (h0'.trans h3'.symm)

/-- **A crossing inside an edge is a meeting**: in the crossing execution the two
agents cross in every round, so the family goal is met although the two agents
are never on the same node. -/
theorem crossPositions_meets : Meet crossPositions := by
  refine Or.inr ⟨0, (0 : Fin 2), 1, by decide, ?_, ?_, ?_, ?_⟩
  · simp [crossPositions, swapPos]
  · simp [crossPositions, swapPos]
  · simp [crossPositions, swapPos, (show (0 : Fin 2).rev = 1 from by decide)]
  · simp [crossPositions, swapPos, (show (1 : Fin 2).rev = 0 from by decide)]

/-- **A crossing is not a meeting at a node**: the two readings of the goal are
genuinely different. -/
theorem crossPositions_not_meetAtNode : ¬ MeetAtNode crossPositions := by
  rintro ⟨t, ht⟩
  exact swapPos_ne ht

/-- **Meeting with detection is satisfiable**: the two agents of the meeting
execution are on the same node, and each of them declares it. -/
theorem meetPositions_meets_detected :
    MeetDetected meetPositions (fun t _ => meetPositions t 0 = meetPositions t 1) := by
  refine ⟨meetPositions_meet, 0, ?_, ?_⟩
  · rfl
  · rfl

/-- **Meeting with detection is not trivially true**: the two agents of the
staying execution never meet, and so they never declare a meeting. -/
theorem stayPositions_not_meets_detected :
    ¬ MeetDetected stayPositions (fun t _ => stayPositions t 0 = stayPositions t 1) := by
  intro h
  exact stayPositions_not_meet h.1

/-- **The time measure of the node meeting**: the two agents of the meeting
execution have met in round `0`, so the meeting takes no time at all. -/
theorem meetPositions_meetTime : MeetTime meetPositions ⟨0, rfl⟩ = 0 := by
  rw [meetTime_eq_zero]
  rfl

/-- **The memory measure**: an agent with a single state needs no memory, and one
with `8` states needs `3` bits. -/
theorem memoryBits_sane : MemoryBits (S := Unit) = 0 ∧ MemoryBits (S := Fin 8) = 3 := by
  refine ⟨memoryBits_unit, ?_⟩
  rw [memoryBits_fin]
  decide

/-! ## When anonymous agents can meet asynchronously ([Guilbault2011Asynchronous], Theorem 1)

The source's characterisation, over a port-labelled graph `G` (`Graphs.AgentsRound.PortGraph`),
for the variant `async-anonymous` (task 309, R7).  [Guilbault2011Asynchronous] §2, p.426: "The
view from `v` is an infinite rooted tree `V(v)` with labeled ports"; two views are equal exactly
when every sequence of outgoing ports, followed from the two nodes, meets the same degrees and the
same entry ports (`SameView`).  p.430: "A finite path `r` in `G` is called a palindrome, if `r`
and `r̄` are induced by the same sequence of port numbers.  (An equivalent condition is that the
sequence of all ports met when traversing this path is identical to its reverse sequence"
(`PalindromePath`; the empty path joins a node to itself).  Theorem 1, p.431: "Deterministic
asynchronous rendezvous of anonymous agents is feasible if and only if the views from the initial
positions of the agents are different or the initial positions are connected by a path which is a
palindrome" (`AsyncAnonFeasible`).

| paper | Lean | status |
|---|---|---|
| view `V(v)`, §2 p.426 | `viewTrace`, `SameView` | DEFINED |
| palindrome, §2 p.430 | `portPath`, `PalindromePath` | DEFINED |
| the condition of Theorem 1, p.431 | `AsyncAnonFeasible` | DEFINED |
| equal starts are feasible | `asyncAnonFeasible_self` | PROVED |
-/

section Guilbault

open MobilityMatters.Graphs.AgentsRound (PortGraph)

variable {W : Type*} {D : ℕ}

/-- **What the view shows along a port sequence**: following the outgoing ports `ps` from `u`,
the degree of every node met and the entry port of every edge taken; the walk stops at the first
port that is not a port of its node. -/
def viewTrace (G : PortGraph W D) : W → List (Fin D) → List ℕ
  | u, [] => [G.degree u]
  | u, p :: ps =>
    if p.val < G.degree u then G.degree u :: (G.rev u p).val :: viewTrace G (G.nbr u p) ps
    else [G.degree u]

/-- **Equal views** ([Guilbault2011Asynchronous] §2, p.426): every port sequence shows the same
degrees and entry ports from `u` and from `v`. -/
def SameView (G : PortGraph W D) (u v : W) : Prop :=
  ∀ ps, viewTrace G u ps = viewTrace G v ps

/-- **The path induced by a port sequence**: the node it ends at and the sequence of all ports
met on the way (the outgoing port and the entry port of each edge), or `none` if some port is not
a port of its node. -/
def portPath (G : PortGraph W D) : W → List (Fin D) → Option (W × List ℕ)
  | u, [] => some (u, [])
  | u, p :: ps =>
    if p.val < G.degree u then
      (portPath G (G.nbr u p) ps).map fun r => (r.1, p.val :: (G.rev u p).val :: r.2)
    else none

/-- **`u` and `v` are joined by a palindrome** ([Guilbault2011Asynchronous] §2, p.430): a path
from `u` to `v` whose sequence of ports reads the same in both directions.  A path is a walk
given by its port sequence: nodes and edges may repeat, as in the source, whose routes are "a
(not necessarily simple) path in the graph" (§2, p.423).  The empty path joins a node to
itself. -/
def PalindromePath (G : PortGraph W D) (u v : W) : Prop :=
  ∃ ps tr, portPath G u ps = some (v, tr) ∧ tr.reverse = tr

/-- **The condition of Theorem 1** of [Guilbault2011Asynchronous] (p.431): the views from the
two starting nodes differ, or the two nodes are joined by a palindrome. -/
def AsyncAnonFeasible (G : PortGraph W D) (u v : W) : Prop :=
  ¬ SameView G u v ∨ PalindromePath G u v

theorem sameView_refl (G : PortGraph W D) (u : W) : SameView G u u := fun _ => rfl

/-- The empty path joins a node to itself and is a palindrome. -/
theorem palindromePath_refl (G : PortGraph W D) (u : W) : PalindromePath G u u :=
  ⟨[], [], rfl, rfl⟩

/-- **Two agents on the same node satisfy the condition** (they have met at once). -/
theorem asyncAnonFeasible_self (G : PortGraph W D) (u : W) : AsyncAnonFeasible G u u :=
  Or.inr (palindromePath_refl G u)

end Guilbault

/-- The first two starts satisfy the port-view or palindrome condition of Guilbault Thm 1. -/
def StartsFeasible (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) : Prop :=
  ∃ h : 2 ≤ w.team,
    AsyncAnonFeasible w.G (w.start ⟨0, by omega⟩) (w.start ⟨1, h⟩)

end MobilityMatters.Survey.Rendezvous
