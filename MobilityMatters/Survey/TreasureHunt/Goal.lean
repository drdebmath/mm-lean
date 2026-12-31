module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Round
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Graphs.Agents
public import MobilityMatters.Graphs.Dynamics
public import MobilityMatters.Problems.Other
public import MobilityMatters.Specs.Graphs
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/TreasureHunt/Models.lean`.
-/

/-!
# Treasure hunt: the goal and the measures of the family

The survey's family `treasure-hunt` (`data/problems/treasure-hunt.json`) is **graph
search for a hidden target by a single agent**: a **treasure** sits at an unknown
node `v*` of an unknown connected **graph** whose edges carry **ports**, and one
deterministic **agent** starts at a node `s` and must **reach** `v*`; it recognises
the treasure when it arrives ([TaShma2014Deterministic], §1.2: "a single robot is
supposed to locate a treasure placed in an unknown location in an unknown
environment, modeled again by a finite, connected, undirected graph").

What the family asks is *not* whether the task is solvable but **how much the cost
depends on how far the treasure is**: the cost of the hunt is measured against the
distance `d` from `s` to `v*`, against `e(d)` -- the number of edges with an
endpoint at distance below `d` from `s` -- or against the **weight** `w(s,v*)` of
the cheapest path *type* to the treasure ([Pattanayak2024Treasure], §1.3), and never
against the size of the graph.  The second **measure** of the family is the
**help** the agent receives before it starts: **bits of advice** from an oracle
that knows the instance ([Miller2015Tradeoffs]) or **pebbles** that the same oracle
places on the nodes ([Gorain2022Pebble]).

This file gives the goal of the family **once**, in the temporal vocabulary of
`MobilityMatters.Common.Goals`, over the Look--Compute--Move engine of
`MobilityMatters.Common.Round`, and it gives the measures and the defaults once.
The spec predicate of the family is the one already written down in
`MobilityMatters.Specs` and tagged `-- problem: treasure-hunt`:
`Specs.FindsTreasure`, "the agent reaches the treasure"; the goals below are
built on that predicate, not on a second copy of it.

## The model

An **instance** of the family is a connected graph `G`, the node `s` at which the
agent starts, and the node `v*` at which the treasure sits.  A **run** of the
family is the **walk** `w : ℕ → V` of the single agent: the node it occupies in
each round.  The goal is that the agent is at `v*` in some round; the *cost* is
the number of **edge traversals** it has made by then, and the *help* is what the
oracle gave it before it started.

The survey's model `mobile-agents-on-graphs` is a *round* model: the agent
traverses at most one edge per round, so a round is also a move.  The family
ignores the scheduler (`timing`), the faults (`faults`), the communication
(`communication`), the node memory (`node-memory`), the identifiers of the agents
(`ids`), the number of agents (`count`), the initial configuration (`initial`) and
the choice of the algorithm (`algorithm`); the values these axes take in a
treasure hunt are in the table below.  The family has **one** agent: the treasure
hunt is the variant of rendezvous "in which one of the robots is completely
passive" ([TaShma2014Deterministic], §1.2).

The two readings of the *placement* of the treasure are **not** two goals: the
survey distinguishes the case in which "the treasure is present in the graph when
the robot is activated" from the harder case in which "the robot starts roaming
the graph before the treasure is placed in the graph" ([TaShma2014Deterministic],
§1.2).  The round at which the oracle places the treasure is a **precondition** of
a result, not part of the model; the goal -- the agent reaches the treasure -- is
the same in both cases.

**What the generated models read (hub task 319, 23 Nov 2026).**  The model of the
variant `finite` (`Survey/TreasureHunt/Models/Finite.lean`) places the treasure
at round 0 (`appearance := .initial`); `start := .delay` delays the *agent*, not
the treasure, and the model has no regular-degree guard.  The family reader
(`Assemble/GraphAgents/Assumptions/Family/TreasureHunt/Goal.lean`: `treasureHuntRead` and
`Goal.meaning`) reads `treasureHuntRead e` in `holdsAt` and ignores the round `t`, and
`Specs.FindsTreasure` (hence `GoalFinite`) is **eventual reach**, `∃ s, w s = v*`.
So every algorithm that solves the variant meets `Compose.TimeBound` with
`t = 0`: a time bound stated over this model would be vacuous, and the
delayed-treasure results of [TaShma2014Deterministic], [Xin2007Faster] and
[Xin2026Faster] are NOT STATED until a delayed-target slot semantics for one
hunter exists.  The same reader ignores the termination meaning it is passed, so the
model's `termination := .return_` (`Termination.Return`, whose goal is `ExploreReturn`)
imposes no return to the start; and it tests only agent `0` of the program's team, so
`count := .any` and `team := .any` let a program field several agents of which one is the
hunter (the sources have one hunter).  The variant `advice` has no model: there is no advice interface
(an oracle that knows the port graph, the start and the treasure and hands the
hunter a binary string, charged by its length), and [Miller2015Tradeoffs] (§1,
pp. 1-2) also assumes that the nodes have distinct identities.

## The variants, their assumptions, and their Lean components

Every value of every axis is defined **once**, at the most general layer it makes
sense at, and the table below says where it lives.  `PENDING` means that the
component does not exist yet and names the layer file it will come from.

| variant | its assumptions (`data/problems/treasure-hunt.json`) | the Lean component of each |
|---|---|---|
| `finite` (the **standard** variant) | dynamics = static, direction = undirected, graph-size = finite; the axes the variant leaves out: node-ids = anonymous, help = none, topology = arbitrary | goal `GoalFinite`; `dynamics` → `Graphs.Static`; `direction` → `Graphs.Undirected`; `graph-size` → `Problems.FiniteGraph`; `node-ids` → `Graphs.PortNumbering`; `help` → `Problems.NoHelp`; `topology` → `Graphs.ArbitraryTopology`; the model → `MobilityMatters/Survey/TreasureHunt/Models/Finite.lean` (treasure present at round 0 only; see the model section); the agent's Look–Compute–Move system → **PENDING** `MobilityMatters/Graphs/AgentsRound.lean` |
| `infinite-degrees` | dynamics = static, direction = undirected; graph-size = countable (the value the variant leaves out) | goal `GoalInfiniteDegrees`; `graph-size` → `Problems.CountableGraph`; the rest as in `finite`; the model → **PENDING** `MobilityMatters/Survey/TreasureHunt/InfiniteDegrees.lean` |
| `labelled` | dynamics = static, direction = undirected, graph-size = locally-finite, node-ids = labelled | goal `GoalLabelled`; `graph-size` → `Problems.LocallyFiniteGraph`; `node-ids` → `Graphs.LabelledNodes`; the rest as in `finite`; the model → **PENDING** `MobilityMatters/Survey/TreasureHunt/Labelled.lean` |
| `advice` | dynamics = static, direction = undirected, graph-size = finite, help = advice | goal `GoalAdvice`; `help` → `Problems.WithAdvice`; the help measure → `AdviceBits`; the rest as in `finite`; the model → **PENDING**: it needs an advice interface (no `Models/Advice.lean`; hub task 319) |
| `pebbles` | dynamics = static, direction = undirected, graph-size = finite, help = pebbles | goal `GoalPebbles`; `help` → `Problems.WithPebbles`; the help measure → `PebbleCount`; the rest as in `finite`; the model → **PENDING** `MobilityMatters/Survey/TreasureHunt/Pebbles.lean` |

The assumptions that are *not* recorded by the JSON are the **defaults** of the
family, and the ones that the family **ignores** are read as follows; each of them
is again a definition that already exists, and this file does not redefine any of
them.

| axis | the value in a treasure hunt | the Lean component |
|---|---|---|
| `count` | one agent | the walk `AgentWalk` of this file; `Problems.SingleAgent` |
| `ids` | anonymous: the agent has no identifier | `Graphs.Anonymous` |
| `algorithm` | deterministic | `Graphs.DeterministicStep` |
| `faults` | none: the agent never fails | `Graphs.NoFaults` |
| `communication` | none: the agent is alone on the graph | `Graphs.silentView` |
| `timing` | synchronous rounds | `Schedule.IsFSync` |
| `initial` | arbitrary: the agent starts at `s` | `Graphs.ArbitraryStart` |
| `node-memory` | none: no whiteboards | `Graphs.NoWhiteboard` |
| `node-ids` (default) | anonymous: the nodes carry port numbers only | `Graphs.PortNumbering` |
| `help` (default) | none | `Problems.NoHelp` |
| `topology` (default) | arbitrary: any connected graph | `Graphs.ArbitraryTopology` |

The claims of the family are stated over a model of it, in the namespace
`MobilityMatters.Formalization.Claims.treasure_hunt`; the model of each variant is
to be written in a sibling file `MobilityMatters/Survey/TreasureHunt/<Variant>.lean`,
and the status of every obligation is in `verify/survey/treasure-hunt.md`.

## The measures

* the **cost** (the survey's `time` measure): the number of **edge traversals**
  until the treasure is reached -- `MoveCost` and `HuntCost`; the round at which
  the treasure is reached is `TreasureTime`;
* the **help** (the survey's `memory` measure): the number of **bits of advice**
  the oracle gives, `AdviceBits`, or the number of **pebbles** it places,
  `PebbleCount`; with no help the measure is `0`, which is what the survey
  records for the variants `finite`, `infinite-degrees` and `labelled` ("No help
  is used").

The parameters the cost is measured *against* are those of the instance: the
distance `d` from `s` to `v*` (`Instance.dist`), the number `e(d)` of edges with
an endpoint at distance below `d` from `s` (`edgesNear`), and the weight
`w(s,v*)` of the cheapest path *type* ([Pattanayak2024Treasure], §1.3), whose
value is `typeValue` here and whose definition needs **ports**: the weight
itself is **PENDING** `MobilityMatters/Graphs/Topology.lean`.

## What is proved here

* the five goals of the five variants are the spec predicate of the family, and
  they coincide (`GoalFinite_iff` and its siblings);
* the **cost** is the number of edge traversals up to the round in which the
  treasure is found, it does not grow with the later rounds of the walk, and it
  is `0` on the trivial instance;
* the **parameters** the cost is measured against: `e(d)` grows with `d`
  (`edgesNear_mono`), and the value of a path type is at least the length of the
  path (`typeValue_ge_length`);
* the **help** measure is bounded by the size of the advice and by the number of
  pebbles the assumption allows, and the two values of the `help` axis are
  related: **no help is advice of size `0`**, and advice of size `0` is no help;
* **sanity**: every goal is met on the trivial instance -- one node, the agent
  stands on it and the treasure is there -- and no goal is met by an agent that
  never moves, so none of them is trivially true; the same, on the
  Look–Compute–Move engine, in `toyExec_finds` and `toyStayExec_not_finds`.
-/

namespace MobilityMatters.Survey.TreasureHunt

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Problems
open MobilityMatters.Specs

variable {V : Type*}

/-! ## The instance of a hunt -/

/-- An **instance** of a treasure hunt: the graph `G` the agent walks on, the node
`s` at which it starts, and the node `v*` at which the treasure sits. -/
structure Instance (V : Type*) where
  /-- the graph the agent walks on -/
  graph : SimpleGraph V
  /-- the node at which the agent starts -/
  start : V
  /-- the node at which the treasure sits -/
  treasure : V

/-- The **distance** `d` from the start to the treasure: the parameter the cost of
the hunt is measured against in the variants `finite`, `labelled`, `advice` and
`pebbles` ([Bouchard2023Almost], §1). -/
noncomputable def Instance.dist (inst : Instance V) : ℕ :=
  inst.graph.dist inst.start inst.treasure

/-- The **distance of an edge** from `s`: the smaller of the distances of its two
ends. -/
noncomputable def edgeDist (G : SimpleGraph V) (s : V) (e : Sym2 V) : ℕ :=
  Quot.lift (fun p => min (G.dist s p.1) (G.dist s p.2))
    (by
      intro a b h
      rw [Sym2.rel_iff'] at h
      rcases h with rfl | rfl
      · rfl
      · exact min_comm _ _)
    e

/-- The edge `e` has an **endpoint at distance less than `d`** from `s`. -/
def edgeHasEndNear (G : SimpleGraph V) (s : V) (d : ℕ) (e : Sym2 V) : Prop :=
  edgeDist G s e < d

/-- The **edges** of the graph, as a finset: the edges of `G`, each of them once. -/
noncomputable def edgeFinsetOf [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset (Sym2 V) :=
  letI : Fintype G.edgeSet := Set.Finite.fintype G.edgeSet.toFinite
  G.edgeFinset

/-- `e(d)`: the number of edges with an endpoint at distance **less than** `d` from
`s` ([Bouchard2023Almost], §1: "Let `e(d)` be the number of edges whose at least
one extremity is at distance less than `d` from `s`").  This is the parameter the
cost of the variant `labelled` is measured against. -/
noncomputable def edgesNear [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s : V)
    (d : ℕ) : ℕ :=
  (Finset.filter (fun e => edgeHasEndNear G s d e) (edgeFinsetOf G)).card

/-- `e(d)` grows with `d`: a larger ball of the graph has more edges in it. -/
theorem edgesNear_mono [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s : V)
    {d d' : ℕ} (h : d ≤ d') : edgesNear G s d ≤ edgesNear G s d' := by
  have hsub : Finset.filter (fun e => edgeHasEndNear G s d e) (edgeFinsetOf G) ⊆
      Finset.filter (fun e => edgeHasEndNear G s d' e) (edgeFinsetOf G) := by
    intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨he1, lt_of_lt_of_le he2 h⟩
  exact Finset.card_le_card hsub

/-- `e(0) = 0`: no edge has an endpoint at distance below `0` from `s`. -/
theorem edgesNear_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s : V) :
    edgesNear G s 0 = 0 := by
  have hsub : Finset.filter (fun e => edgeHasEndNear G s 0 e) (edgeFinsetOf G) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 ?_
    intro e he
    exact fun h => Nat.not_lt_zero _ h
  simp [edgesNear, hsub]

/-! ## The walk of the hunter -/

/-- A **walk** of the hunting agent: the node it occupies in each round.  The
family `treasure-hunt` has a single agent, so a run of the family is a walk on the
graph. -/
abbrev AgentWalk (V : Type*) := ℕ → V

/-! ## The goals: one per variant -/

/-- **The goal of the family**: the agent reaches the treasure.  This is the spec
predicate `MobilityMatters.Specs.FindsTreasure` (tagged
`-- problem: treasure-hunt`) read as a property of a walk; it is not a second
copy of it. -/
def Goal (w : AgentWalk V) (treasure : V) : Prop := FindsTreasure w treasure

/-- **The goal of the variant `finite`**: the agent reaches the treasure
([TaShma2014Deterministic], §1.2; [Xin2007Faster]).  This is **eventual** reach,
`∃ s, w s = treasure`: it does not say when the treasure appeared, so it carries no
time bound; the delayed-treasure measure of the sources is not read here (hub
task 319). -/
def GoalFinite (w : AgentWalk V) (treasure : V) : Prop := FindsTreasure w treasure

/-- **The goal of the variant `infinite-degrees`**: the agent reaches the
treasure, in a graph whose nodes may have countably infinite degree
([Pattanayak2024Treasure], §1.2 and Theorem 2.1). -/
def GoalInfiniteDegrees (w : AgentWalk V) (treasure : V) : Prop := FindsTreasure w treasure

/-- **The goal of the variant `labelled`**: the agent reaches the treasure, in a
locally finite graph whose nodes carry labels ([Bouchard2023Almost], §1). -/
def GoalLabelled (w : AgentWalk V) (treasure : V) : Prop := FindsTreasure w treasure

/-- **The goal of the variant `advice`**: the agent reaches the treasure, helped by
the advice the oracle gave it ([Miller2015Tradeoffs]).  The advice is part of the
*instance*, not part of the goal: what the agent must achieve is to find the
treasure.  The variant has no model yet (no advice interface; hub task 319). -/
def GoalAdvice (w : AgentWalk V) (treasure : V) : Prop := FindsTreasure w treasure

/-- **The goal of the variant `pebbles`**: the agent reaches the treasure, guided
by the pebbles the oracle placed on the nodes ([Gorain2022Pebble]).  The pebbles
are part of the *instance*, not part of the goal. -/
def GoalPebbles (w : AgentWalk V) (treasure : V) : Prop := FindsTreasure w treasure

/-- The goal of the variant `finite` is the goal of the family. -/
theorem GoalFinite_iff {w : AgentWalk V} {treasure : V} :
    GoalFinite w treasure ↔ Goal w treasure := Iff.rfl

/-- The goal of the variant `infinite-degrees` is the goal of the family. -/
theorem GoalInfiniteDegrees_iff {w : AgentWalk V} {treasure : V} :
    GoalInfiniteDegrees w treasure ↔ Goal w treasure := Iff.rfl

/-- The goal of the variant `labelled` is the goal of the family. -/
theorem GoalLabelled_iff {w : AgentWalk V} {treasure : V} :
    GoalLabelled w treasure ↔ Goal w treasure := Iff.rfl

/-- The goal of the variant `advice` is the goal of the family. -/
theorem GoalAdvice_iff {w : AgentWalk V} {treasure : V} :
    GoalAdvice w treasure ↔ Goal w treasure := Iff.rfl

/-- The goal of the variant `pebbles` is the goal of the family. -/
theorem GoalPebbles_iff {w : AgentWalk V} {treasure : V} :
    GoalPebbles w treasure ↔ Goal w treasure := Iff.rfl

/-- The five goals of the five variants coincide: the *help* the agent gets and
the size of the graph change what the agent may do, not what it must achieve. -/
theorem goals_agree {w : AgentWalk V} {treasure : V} :
    GoalFinite w treasure ↔ GoalInfiniteDegrees w treasure ∧
      GoalLabelled w treasure ∧ GoalAdvice w treasure ∧ GoalPebbles w treasure := by
  constructor
  · intro h
    exact ⟨h, h, h, h⟩
  · intro h
    exact h.1

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The **walk** of the entity `i` in an execution of the Look–Compute–Move
engine: the node it occupies in each round. -/
def ExecutionWalk {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (i : ι) : ℕ → sys.Pos :=
  fun t => (e.conf t i).1.1

/-- **The goal of the family**, read on the walk of the single agent of an
execution of the Look–Compute–Move engine: the agent reaches the treasure. -/
def ExecutionFinds {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (i : ι) (treasure : sys.Pos) : Prop :=
  Goal (ExecutionWalk e i) treasure

/-! ## The measures -/

/-- The **cost** of a walk up to round `T`: the number of edges the agent
traverses.  A round in which the agent stays where it is costs nothing. -/
noncomputable def MoveCost (w : AgentWalk V) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, if w (t + 1) = w t then 0 else 1

/-- The **time of the hunt**: the round in which the agent reaches the treasure for
the first time.  This is the round measure of the engine; the survey's cost is
the number of *edge traversals*, which is `HuntCost`. -/
noncomputable abbrev TreasureTime (w : AgentWalk V) (treasure : V)
    (h : FindsTreasure w treasure) : ℕ :=
  Measures.firstTime (P := fun t => w t = treasure) (c := fun t => t) h

/-- In the round of the treasure time, the agent is at the treasure. -/
theorem treasureTime_spec {w : AgentWalk V} {treasure : V} {h : FindsTreasure w treasure} :
    w (TreasureTime w treasure h) = treasure :=
  Measures.firstTime_spec (P := fun t => w t = treasure) (c := fun t => t) (h := h)

/-- The treasure time is the *least* round in which the agent is at the treasure. -/
theorem treasureTime_min {w : AgentWalk V} {treasure : V} {h : FindsTreasure w treasure}
    {t : ℕ} (ht : w t = treasure) : TreasureTime w treasure h ≤ t :=
  Measures.firstTime_le (P := fun t => w t = treasure) (c := fun t => t) (h := h) ht

/-- The **cost of the hunt**: the number of edge traversals the agent makes before
it reaches the treasure.  This is the survey's `time` measure ("edge traversals
until the treasure is reached", `data/problems/treasure-hunt.json`, §measures). -/
noncomputable def HuntCost (w : AgentWalk V) (treasure : V) (h : FindsTreasure w treasure) : ℕ :=
  MoveCost w (TreasureTime w treasure h)

/-- The cost of the hunt is the cost of the walk up to the round in which the
treasure is found. -/
theorem huntCost_eq_moveCost {w : AgentWalk V} {treasure : V} {h : FindsTreasure w treasure} :
    HuntCost w treasure h = MoveCost w (TreasureTime w treasure h) := rfl

/-- The cost of the hunt does not depend on the *later* rounds of the walk: the
agent stops paying for the hunt once it has found the treasure. -/
theorem moveCost_mono {w : AgentWalk V} {T T' : ℕ} (h : T ≤ T') :
    MoveCost w T ≤ MoveCost w T' := by
  unfold MoveCost
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro t ht
    rw [Finset.mem_range] at ht ⊢
    omega
  · intro t ht hnot
    exact Nat.zero_le _

/-- **The help measure of the variant `advice`**: the number of **bits of advice**
the oracle hands out on the instance `i`.  This is the survey's `memory` measure
("bits of advice, or pebbles placed in advance by an oracle"). -/
def AdviceBits {Inst : Type*} (oracle : Inst → List Bool) (i : Inst) : ℕ :=
  (oracle i).length

/-- **The help measure of the variant `pebbles`**: the number of **pebbles** the
oracle places on the nodes of the graph of the instance `i`. -/
def PebbleCount {Inst V : Type*} (place : Inst → Finset V) (i : Inst) : ℕ :=
  (place i).card

/-- **The help measure when there is no help**: `0` bits of advice and `0` pebbles.
This is the value the survey records for the `memory` measure of the variants
`finite`, `infinite-degrees` and `labelled` ("No help is used"). -/
def NoHelpMeasure : ℕ := 0

/-- With no help, the help measure is exactly `0`: this is the value the survey
records for the `memory` measure of the variants `finite`, `infinite-degrees` and
`labelled` (`Bound.exact 0` in `Claims.treasure_hunt.obligation_optimal_memory_infinite_degrees`
and in `Claims.treasure_hunt.obligation_optimal_memory_labelled`). -/
theorem noHelpMeasure_eq_zero : NoHelpMeasure = 0 := rfl

/-- The advice the oracle gives on an instance is at most `size` bits long: the
help measure is bounded by the size of the advice that `Problems.WithAdvice`
allows. -/
theorem adviceBits_le {Inst : Type*} (oracle : Inst → List Bool) {size : ℕ}
    (h : ∀ i, (oracle i).length ≤ size) (i : Inst) : AdviceBits oracle i ≤ size := h i

/-- The number of pebbles the oracle places on an instance is at most `p`: the
help measure is bounded by the number of pebbles that `Problems.WithPebbles`
allows. -/
theorem pebbleCount_le {Inst V : Type*} (place : Inst → Finset V) {p : ℕ}
    (h : WithPebbles place p) (i : Inst) : PebbleCount place i ≤ p := h i

/-- The advice measure of an oracle that hands out the empty string is `0`. -/
theorem adviceBits_nil {Inst : Type*} (i : Inst) : AdviceBits (fun _ => []) i = 0 := rfl

/-- The pebble measure of an oracle that places no pebble at all is `0`. -/
theorem pebbleCount_zero {Inst V : Type*} (i : Inst) :
    PebbleCount (fun _ => (∅ : Finset V)) i = 0 := rfl

/-- **No help is advice of size `0`**: an agent whose program does not depend on
the instance may be handed the empty string ([Miller2015Tradeoffs] count advice in
bits, and the empty string is worth no bits). -/
theorem noHelp_withAdvice {Inst Prog : Type*} [Nonempty Inst] {alg : Inst → Prog}
    (h : NoHelp alg) : WithAdvice alg 0 := h.withAdvice

/-- **Advice of size `0` is no help**: if the oracle hands out only empty strings,
the program is the same for every instance.  This is the inclusion between the two
values of the family's `help` axis, in both directions. -/
theorem withAdvice_zero_noHelp {Inst Prog : Type*} {alg : Inst → Prog}
    (h : WithAdvice alg 0) : NoHelp alg := by
  obtain ⟨oracle, prog, horacle, hprog⟩ := h
  intro i j
  have hi : oracle i = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (horacle i))
  have hj : oracle j = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (horacle j))
  rw [hprog i, hprog j, hi, hj]

/-- **No pebbles** is the `p = 0` case of the pebble assumption: the oracle places
no pebble at all. -/
theorem withPebbles_zero {Inst V : Type*} (place : Inst → Finset V)
    (h : WithPebbles place 0) : ∀ i, place i = ∅ := by
  intro i
  have hi : (place i).card = 0 := Nat.eq_zero_of_le_zero (h i)
  exact Finset.card_eq_zero.mp hi

/-! ## The parameters the cost is measured against -/

/-- The **value of the type** `(q, ρ)` of a path: `ρ · 2^ρ · q^ρ`
([Pattanayak2024Treasure], §1.3: "The value `val(x,y)` of any pair `(x,y)` of
natural numbers is defined as `y 2^y x^y`").  The **weight** `w(s,v*)` of the
couple `(s,v*)` is the value of the cheapest path type, and it needs **ports**:
it is PENDING `MobilityMatters/Graphs/Topology.lean`. -/
def typeValue (q ρ : ℕ) : ℕ := ρ * 2 ^ ρ * q ^ ρ

/-- The value of a type of a path is at least the length of the path: the ports
of a path are numbered `1, 2, 3, ...`, so `q ≥ 1`
([Pattanayak2024Treasure], §1.3). -/
theorem typeValue_ge_length {q ρ : ℕ} (hq : 1 ≤ q) : ρ ≤ typeValue q ρ := by
  unfold typeValue
  have h1 : 1 ≤ 2 ^ ρ := Nat.one_le_pow ρ 2 (by norm_num)
  have h2 : 1 ≤ q ^ ρ := Nat.one_le_pow ρ q (by omega)
  have h3 : ρ * 2 ^ ρ ≤ q ^ ρ * (ρ * 2 ^ ρ) := by
    simpa using (Nat.mul_le_mul_right (ρ * 2 ^ ρ) h2)
  calc ρ = ρ * 1 := by simp
    _ ≤ ρ * 2 ^ ρ := Nat.mul_le_mul_left ρ h1
    _ ≤ q ^ ρ * (ρ * 2 ^ ρ) := h3
    _ = ρ * 2 ^ ρ * q ^ ρ := by ac_rfl

/-! ## The defaults of the family -/

/-- The **default assumptions** of the family `treasure-hunt`: the survey's
`standard` values -- those of the variant `finite`, which the survey marks
`standard` -- together with the values of the axes that no variant of the family
records (`node-ids = anonymous`, `help = none`, `topology = arbitrary`). -/
def defaultAssumptions : Formalization.Assumptions :=
  [("dynamics", "static"), ("direction", "undirected"), ("graph-size", "finite"),
    ("node-ids", "anonymous"), ("help", "none"), ("topology", "arbitrary")]

/-- The **ignored axes** of the family, with the value each of them takes in a
treasure hunt: the family has a single agent, with no identifier, running a
deterministic program, alone on a static undirected graph, with no whiteboards
and no faults. -/
def ignoredAxes : Formalization.Assumptions :=
  [("count", "any"), ("ids", "anonymous"), ("algorithm", "deterministic"),
    ("faults", "none"), ("communication", "none"), ("timing", "sync"),
    ("initial", "arbitrary"), ("node-memory", "none")]

/-! ## Sanity: the goals can be met -/

/-- The **trivial instance**: the graph with a single node, the agent standing on
it, and the treasure on it. -/
def trivialWalk : AgentWalk (Fin 1) := fun _ => 0

/-- The trivial instance meets the goal of the family. -/
theorem trivialGoal : Goal trivialWalk (0 : Fin 1) := ⟨0, rfl⟩

/-- The trivial instance meets the goal of the variant `finite`. -/
theorem trivialGoalFinite : GoalFinite trivialWalk (0 : Fin 1) := ⟨0, rfl⟩

/-- The trivial instance meets the goal of the variant `infinite-degrees`. -/
theorem trivialGoalInfiniteDegrees : GoalInfiniteDegrees trivialWalk (0 : Fin 1) := ⟨0, rfl⟩

/-- The trivial instance meets the goal of the variant `labelled`. -/
theorem trivialGoalLabelled : GoalLabelled trivialWalk (0 : Fin 1) := ⟨0, rfl⟩

/-- The trivial instance meets the goal of the variant `advice`. -/
theorem trivialGoalAdvice : GoalAdvice trivialWalk (0 : Fin 1) := ⟨0, rfl⟩

/-- The trivial instance meets the goal of the variant `pebbles`. -/
theorem trivialGoalPebbles : GoalPebbles trivialWalk (0 : Fin 1) := ⟨0, rfl⟩

/-- The trivial instance costs nothing: the agent never moves, and the treasure is
there from the start. -/
theorem trivialHuntCost : HuntCost trivialWalk (0 : Fin 1) trivialGoal = 0 := by
  have hT : TreasureTime trivialWalk (0 : Fin 1) trivialGoal = 0 := by
    have h := treasureTime_min (w := trivialWalk) (treasure := (0 : Fin 1))
      (h := trivialGoal) (t := 0) (by rfl)
    omega
  unfold HuntCost
  rw [hT]
  simp [MoveCost]

/-! ## Sanity: the goals are not trivially true -/

/-- The agent that never moves: it stands on the first of the two nodes of the
two-node graph for ever. -/
def stuckWalk : AgentWalk (Fin 2) := fun _ => 0

/-- The agent that never moves does not reach the treasure, which is on the other
node: the goal of the family is **not** trivially true. -/
theorem stuckWalk_not_goal : ¬ Goal stuckWalk (1 : Fin 2) := by
  rintro ⟨t, ht⟩
  have h : (0 : Fin 2) = 1 := ht
  exact (by decide : (0 : Fin 2) ≠ 1) h

/-- ... and neither is the goal of the variant `finite`. -/
theorem stuckWalk_not_goalFinite : ¬ GoalFinite stuckWalk (1 : Fin 2) := by
  rintro ⟨t, ht⟩
  have h : (0 : Fin 2) = 1 := ht
  exact (by decide : (0 : Fin 2) ≠ 1) h

/-- ... nor the goal of the variant `infinite-degrees`. -/
theorem stuckWalk_not_goalInfiniteDegrees :
    ¬ GoalInfiniteDegrees stuckWalk (1 : Fin 2) := by
  rintro ⟨t, ht⟩
  have h : (0 : Fin 2) = 1 := ht
  exact (by decide : (0 : Fin 2) ≠ 1) h

/-- ... nor the goal of the variant `labelled`. -/
theorem stuckWalk_not_goalLabelled : ¬ GoalLabelled stuckWalk (1 : Fin 2) := by
  rintro ⟨t, ht⟩
  have h : (0 : Fin 2) = 1 := ht
  exact (by decide : (0 : Fin 2) ≠ 1) h

/-- ... nor the goal of the variant `advice`. -/
theorem stuckWalk_not_goalAdvice : ¬ GoalAdvice stuckWalk (1 : Fin 2) := by
  rintro ⟨t, ht⟩
  have h : (0 : Fin 2) = 1 := ht
  exact (by decide : (0 : Fin 2) ≠ 1) h

/-- ... nor the goal of the variant `pebbles`. -/
theorem stuckWalk_not_goalPebbles : ¬ GoalPebbles stuckWalk (1 : Fin 2) := by
  rintro ⟨t, ht⟩
  have h : (0 : Fin 2) = 1 := ht
  exact (by decide : (0 : Fin 2) ≠ 1) h

/-- The goal of the family is not true of every walk. -/
theorem goal_not_trivial : ¬ (∀ w : AgentWalk (Fin 2), Goal w (1 : Fin 2)) :=
  fun h => stuckWalk_not_goal (h stuckWalk)

/-! ## The goal on the Look–Compute–Move engine -/

/-- A **toy system**: a single agent on the two-node graph, which is the complete
graph on two nodes, so every move the agent makes is along an edge.  The agent
sees the node it stands on, and its action is the node to move to. -/
def toySystem : System Unit where
  Pos := Fin 2
  Light := Unit
  Snap := Fin 2
  Act := Fin 2
  Adv := Unit
  look := fun _ c _ => (c ()).1
  move := fun _ _ _ a => a

/-- The **hunting algorithm**: the agent walks to the node `1`, where the treasure
is, and stays there. -/
def toyAlg : Algorithm toySystem Unit where
  init := ()
  initLight := ()
  compute := fun _ _ => ((), (), (1 : Fin 2))

/-- The **staying algorithm**: the agent never moves. -/
def toyStay : Algorithm toySystem Unit where
  init := ()
  initLight := ()
  compute := fun _ _ => ((), (), (0 : Fin 2))

/-- The node the agent of the hunting execution stands on in round `t`. -/
def toyPos (t : ℕ) : Fin 2 := if t = 0 then 0 else 1

/-- The configuration of the hunting execution: the agent stands on the node `0`
in round `0` and on the node `1` from then on. -/
def toyConf (t : ℕ) : Configuration toySystem Unit :=
  fun _ => (⟨(toyPos t : toySystem.Pos), (() : toySystem.Light)⟩, ())

/-- A fully synchronous execution in which the agent walks to the treasure in the
first round. -/
def toyExec : Execution toySystem toyAlg where
  conf := toyConf
  sched := fun _ => Set.univ
  adv := fun _ => ()
  step_eq := by
    intro t
    funext i
    simp [step, toySystem, toyAlg, toyConf, toyPos]

/-- The configuration of the staying execution: the agent stands on the node `0`
for ever. -/
def toyStayConf (_ : ℕ) : Configuration toySystem Unit :=
  fun _ => (⟨((0 : Fin 2) : toySystem.Pos), (() : toySystem.Light)⟩, ())

/-- A fully synchronous execution in which the agent never moves, and so never
reaches the treasure on the node `1`. -/
def toyStayExec : Execution toySystem toyStay where
  conf := toyStayConf
  sched := fun _ => Set.univ
  adv := fun _ => ()
  step_eq := by
    intro t
    funext i
    simp [step, toySystem, toyStay, toyStayConf]

/-- The hunting execution reaches the treasure, in round `1`. -/
theorem toyExec_finds : ExecutionFinds toyExec () (1 : Fin 2) := by
  refine ⟨1, ?_⟩
  simp [ExecutionWalk, toyExec, toyConf, toyPos]
  rfl

/-- The staying execution never reaches the treasure. -/
theorem toyStayExec_not_finds : ¬ ExecutionFinds toyStayExec () (1 : Fin 2) := by
  rintro ⟨t, ht⟩
  have h0 : (toyStayExec.conf t ()).1.1 = (0 : Fin 2) := rfl
  have hne : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  exact hne (h0.symm.trans ht)

end MobilityMatters.Survey.TreasureHunt
