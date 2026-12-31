module

public import MobilityMatters.Basic
public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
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
`MobilityMatters/Survey/DynamicExploration/Models.lean`.
-/

/-!
# Exploration of dynamic graphs by teams: the goal of the family

The survey's family `dynamic-exploration` (`data/problems/dynamic-exploration.json`) is
the exploration of a **dynamic graph** by a team of **agents**.  A *dynamic graph* is a
sequence of graphs `G_t = (V, E_t)` on one node set: an **adversary** chooses, in every
**round**, which **edges** are **missing**; the agents cross one **present** edge or
**wait**.  The **node** set does not change; only the edges do.

The variants of the family differ in the constraint the adversary obeys, and in
what the agents are asked for:

* `ring`: the graph is a **ring** of `n` nodes and every snapshot is connected
  (**1-interval connectivity**): on a ring, at most one edge is missing per round.
  The agents must explore the ring and **stop** (the "explicit termination" of
  [DiLuna2020Dynamic], §2.1); with a known upper bound `N ≥ n` two agents suffice
  ([DiLuna2020Dynamic], Theorem 3), and one agent never suffices
  ([DiLuna2020Dynamic], Observation 1 and Corollary 1);
* `1-interval` (Lean `v_1_interval`): the topology is arbitrary and every snapshot is
  connected (1-interval connectivity).  The agents must visit every node
  ([Dobrev2020Exploration], §2, p. 148: "make sure that every vertex of the graph is
  visited"), with no termination and no return;
* `temporal`: the graph is **temporally connected** -- from every node, at every
  time, there is a journey whose edges are present at non-decreasing times -- and the
  topology is arbitrary.  The agents must explore the graph **for ever**
  ([Gotoh2021Dynamic]).

The primary measure of the family is the **number of agents** -- how many agents are
needed at all -- and the secondary one is the **time**, in rounds.

This file gives the goal of the family **once**, in the temporal vocabulary of
`MobilityMatters.Common.Goals`, over the Look–Compute–Move engine of
`MobilityMatters.Common.Round`; it gives the measures once; and it records the
**defaults** of the family and the axes it **ignores**.

The **specification** of the family is in `MobilityMatters.Specs`: the predicate
`Specs.TeamExploresBy` -- tagged `-- problem: dynamic-exploration` -- says that every
node is visited by some agent by a given round, and `Specs.ExploresDynamic` puts the
two halves of the dynamic setting together: the agents cross only the edges that are
present, and together they visit every node.  This file *uses* those predicates; it
does not restate them.

## The goal of the family, one definition per goal variant

| variant | the reading of the task | the Lean definition |
|---|---|---|
| (the family goal) | the agents explore the dynamic graph | `Goal` (the specification `Specs.ExploresDynamic`) |
| `1-interval` | the agents visit every node ([Dobrev2020Exploration], p. 148); no termination, no return | `Goal`: the axis value `termination := .return_` of `axes_v_1_interval` selects the plain goal (`Assemble/GraphAgents/Assumptions/Family/Termination/Return.lean`, `sel := fun a _ _ => a`); the value's name is misleading |
| `ring` | the agents explore the dynamic graph **and stop for good** ("explicit termination", [DiLuna2020Dynamic], §2.1) | `TerminatingGoal` |
| `temporal` | the agents explore the dynamic graph **for ever**: every node is visited infinitely often ([Gotoh2021Dynamic]) | `PerpetualGoal` |

The two readings are *different requirements*: a team that has stopped for good
visits, from that round on, only the nodes it occupied when it stopped, so on a graph
with more nodes than agents it cannot explore the graph for ever
(`terminatingGoal_not_perpetual`, `perpetualGoal_not_terminating`).

## The variants, their assumptions and their Lean components

Every assumption of every variant is defined **once**, in the layer it belongs to;
the table below says which definition each assumption of each variant uses.
**PENDING** means that the component does not exist yet and names the file of the
layer it will come from.

| variant | its assumptions (`data/problems/dynamic-exploration.json`) | the Lean component of each |
|---|---|---|
| `ring` | `dynamics=1-interval`, `direction=undirected`, `timing=sync`, `topology=ring` | goal `TerminatingGoal`; dynamics: `Graphs.OneIntervalConnected` (`Graphs/Dynamics.lean`); direction: `Graphs.Undirected` (`Graphs/Dynamics.lean`); timing: `Schedule.AgentSync` (`Common/Schedule.lean`); topology: `Graphs.IsRing` (`Graphs/Dynamics.lean`); the **preconditions** of its results: a known bound `N ≥ n` ([DiLuna2020Dynamic]), `Problems.KnowsBoundN` (`Problems/Exploration.lean`); identifiers and no landmark ([Mandal2023Live]); identifiers, no landmark and no edge-crossing detection ([Das2022Landmark]); the model `model_ring = Assemble.DynamicRing.assemble ℕ` (`Survey/DynamicExploration/Models/Ring.lean`, its own engine `Assemble/DynamicRing.lean`, not the graph-agent engine): rings of `n + 3 ≥ 3` nodes with at most one edge missing per round, adaptive port arbitration, no chirality, arbitrary (possibly co-located) starts, stopped agents visible, time = `decisionTime`; every agent reads the known bound `N = n + 3 + boundSlack ≥ n` (so `axes_ring.knowledge := .none` is not read).  Audit #218 (19 Nov 2026): the rows of [DiLuna2020Dynamic] are faithful; the rows of [Mandal2023Live] and [Das2022Landmark] are NOT STATED (the model gives `N` and anonymous agents; the sources have identifiers of `k` bits, no bound and, for [Mandal2023Live], edge-crossing detection; [Das2022Landmark]'s terminated agents vanish), and so is the second precondition of the lower bound ([DiLuna2020Dynamic], Theorem 2: `n` unknown) |
| `1-interval` (`v_1_interval`) | `dynamics=1-interval`, `direction=undirected`, `timing=sync` | goal `Goal` (through `termination := .return_`); the model `model_v_1_interval = Assemble.GraphAgents.Compose.composeUDynGoalC axes_v_1_interval familyGoal (dynamicsReading .oneInterval) parts_v_1_interval DynGoal.exploration` (`Survey/DynamicExploration/Models/V1Interval.lean`, collision-aware dynamic builder `Assemble/GraphAgents/DynamicGoal.lean`, hub task 383): each round's graph is a connected spanning subgraph of the footprint chosen by the adversary, which also arbitrates every requested port before the edge test; agents see collision loss, an absent edge or their arrival port at the next activation, and the co-location counts; no sense of direction (GA-ports).  Rows: [Dobrev2020Exploration] Thm 1 (R8, arbitrary starts; weaker than the source for silent agents, since counts are visible) and Thm 2 (R10, the rooted initial class; weaker than the source: uniform question, weaker agents) STATED ONLY; R9 NOT STATED (vertex-based decisions, known `n`); the open question R13 is about Algorithm 1 with sense of direction and is unbound (no Lean implementation) |
| `temporal` | `direction=undirected`, `timing=sync` (the JSON records these two; the title of the variant adds `dynamics=temporal` and `topology=arbitrary`) | goal `PerpetualGoal`; dynamics: `Graphs.TemporallyConnected` (`Graphs/Dynamics.lean`); direction: `Graphs.Undirected` (`Graphs/Dynamics.lean`); timing: `Schedule.AgentSync` (`Common/Schedule.lean`); topology: `Graphs.ArbitraryTopology` (`Graphs/Dynamics.lean`); the **precondition** of its result: whiteboards of `O(log deg v)` bits at the node `v` ([Gotoh2021Dynamic]); the model `model_temporal : MobilityMatters.Formalization.Model` is PENDING (`Survey/DynamicExploration/temporal.lean`) |

Two further papers of the survey's `further` section bear on the family and are
read, but they are not obligations of any of its variants: [Bournat2017Perpetual]
(perpetual exploration of *connected-over-time* rings by anonymous FSYNC robots with
persistent memory and local weak multiplicity detection: three robots suffice for
`n > k`, two fail for `n > 3` and one for `n > 2`) and [Bournat2019Highly] (the
same for robots with distinct identifiers: three robots for rings of at least four
nodes, two are impossible for `n ≥ 4`).

### The defaults of the family, and the axes it ignores

The survey's **standard** variant of the family is `ring` (`"standard": true`), and
the family uses **four** axes: `dynamics`, `direction`, `timing` and `topology`.
Those are the **defaults** a variant inherits when it does not fix an axis itself:

| axis | the default value | the Lean component |
|---|---|---|
| `dynamics` | `1-interval` | `defaultDynamics` and `DefaultDynamics` here; the component itself is `Graphs.OneIntervalConnected` (`Graphs/Dynamics.lean`) |
| `direction` | `undirected` | `Graphs.Undirected` (`Graphs/Dynamics.lean`) |
| `timing` | `sync` | `Schedule.AgentSync` (`Common/Schedule.lean`) |
| `topology` | `ring` | `Graphs.IsRing` (`Graphs/Dynamics.lean`) |

The family **ignores** eight further axes of the model `mobile-agents-on-graphs`
(`"ignore_axes"`): `count`, `faults`, `communication`, `initial`, `node-memory`,
`node-ids`, `algorithm` and `ids`.  The model of the family fixes them once, at the
value that assumes least; the table below says which value it fixes and which
component carries it.  What a paper of the family needs *beyond* that is a
**precondition** of its obligation, not a different model: the results of
[Mandal2023Live] and [Das2022Landmark] need **identifiers**, and the result of
[Gotoh2021Dynamic] needs **whiteboards** of `O(log deg v)` bits at the node `v`.

| ignored axis | the value the model fixes | the Lean component |
|---|---|---|
| `count` | any number of agents: the number of agents is the *measure* | `Graphs.AnyCount` (`Graphs/Agents.lean`) |
| `faults` | none | `Graphs.NoFaults` (`Graphs/Agents.lean`) |
| `ids` | anonymous | `Graphs.Anonymous` (`Graphs/Agents.lean`) |
| `initial` | arbitrary | `Graphs.ArbitraryStart` (`Graphs/Agents.lean`) |
| `communication` | none: the agent reads only the number of agents at its node | `Graphs.silentView` (`Graphs/Agents.lean`) |
| `node-memory` | none | `Graphs.NoWhiteboard` (`Graphs/Agents.lean`) |
| `node-ids` | anonymous nodes with port numbers | `Graphs.PortNumbering` (`Graphs/Agents.lean`) |
| `algorithm` | deterministic | `Graphs.DeterministicStep` (`Graphs/Agents.lean`) |

### What is still missing (PENDING)

| what | why it is needed | the layer file it will come from |
|---|---|---|
| the Look–Compute–Move **system of the agents on a general dynamic graph** that reads the family goal: the agent's **view** and its **action**, with the **move** refused when the edge is missing in that round, port mutual exclusion and a collision notice ([Dobrev2020Exploration], p. 148) | DONE for `1-interval` (hub task 383): `composeUDynGoalC` reads the family goal with refused moves, port arbitration and collision reports; still missing: a sense-of-direction axis (R13, Algorithm 1) | `Assemble/GraphAgents/DynamicGoal.lean`; on the ring the dynamic system exists (`Assemble/DynamicRing.lean`) |
| a reading of `model_ring` with identifiers, no bound `N`, an edge-crossing flag and a terminated-agent visibility flag | the rows of [Mandal2023Live] and [Das2022Landmark], and [DiLuna2020Dynamic] Theorem 2 | follow-up F2 of audit #218 |
| the **model** of the variant `temporal` (`model_temporal`): the instances, the algorithms, the goal and the measures of `MobilityMatters.Formalization.Framework` | the obligation of [Gotoh2021Dynamic] is a statement over such a model | `MobilityMatters/Survey/DynamicExploration/Models/Temporal.lean` (generated; `model_ring` and `model_v_1_interval` exist) |
| the **whiteboards** of [Gotoh2021Dynamic] (`O(log deg v)` bits at the node `v`) | the `temporal` variant's result is about whiteboards | `MobilityMatters/Graphs/AgentsRound.lean` |

## The measures of the family

* the **number of agents** `numAgents` -- the primary measure: the number of agents
  *needed* to explore the dynamic graph;
* the **exploration time** `ExplorationTime` -- the first round by which every node
  has been visited, in rounds: the secondary measure;
* the **termination time** `TerminationTime` -- the first round in which every agent
  has stopped, which is the time of the terminating goal of the variant `ring`;
* `ringTimeBound` -- the bound `3N - 6` of [DiLuna2020Dynamic], Theorem 3.

## What is proved here

* the goal of the family **is** the survey's specification (`goal_iff`), and each
  reading of it is the corresponding predicate of `Common/Goals.lean` read on the run
  (`terminatingGoal_exploration`, `perpetualGoal_exploration`,
  `perpetualGoal_iff`);
* both readings **explore** the dynamic graph (`TerminatingGoal.explores`,
  `PerpetualGoal.explores`);
* the two readings are **different requirements** (`terminatingGoal_not_perpetual`,
  `perpetualGoal_not_terminating`);
* the goals are **satisfiable** on a trivial instance -- one agent on the one-node
  dynamic graph (`goal_trivial`, `terminatingGoal_trivial`, `perpetualGoal_trivial`) --
  and they are **not trivial**: a team that never moves does not explore the two-node
  dynamic graph (`goal_not_trivial`, `terminatingGoal_not_trivial`,
  `perpetualGoal_not_trivial`);
* the measures are measures: the exploration time is a round by which every node has
  been visited, and the least such round (`ExplorationTime_spec`,
  `ExplorationTime_min`), the first visit of a node is the least round at which it is
  visited (`firstVisit`), and the termination time is a round in which every agent
  has stopped (`TerminationTime_spec`);
* the **defaults** of the family: the default dynamics is 1-interval connectivity
  (`defaultDynamics_iff`), and it is *stronger* than the temporal connectivity of the
  variant `temporal` (`defaultDynamics_temporal`);
* the goals are read on the **trajectory of an execution** of the Look–Compute–Move
  engine (`ExecutionGoal`, `ExecutionTerminatingGoal`, `ExecutionPerpetualGoal`), and
  the trivial execution meets them (`oneNodeExec_goal`).

[DiLuna2020Dynamic]: https://arxiv.org/abs/1512.05306
[Gotoh2021Dynamic]: https://doi.org/10.1016/j.jcss.2021.04.003
[Mandal2023Live]: https://arxiv.org/abs/2001.04525
[Das2022Landmark]: https://arxiv.org/abs/2107.02769
[Dobrev2020Exploration]: SIROCCO 2020, LNCS 12156, pp. 146-162
[Bournat2017Perpetual]: https://inria.hal.science/hal-01548109
[Bournat2019Highly]: https://inria.hal.science/hal-02413327
-/

namespace MobilityMatters.Survey.DynamicExploration

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Schedule
open MobilityMatters.Specs

variable {V : Type*} {k : ℕ}

/-! ## The goal of the family: one definition per goal variant -/

-- problem: dynamic-exploration
/-- **Exploration of a dynamic graph** -- the goal of the family: the agents cross
only the **edges** that are present in the round they cross, and together they
**visit every node** of the dynamic graph.

This is the survey's own specification `MobilityMatters.Specs.ExploresDynamic`, which
puts together the two halves of the dynamic setting: the specification
`Specs.TeamExploresBy` -- the predicate tagged `-- problem: dynamic-exploration` in
`MobilityMatters/Specs/Graphs.lean` -- and the specification `Specs.MovesAlongEdges`.
It is *used* here, not restated. -/
def Goal (G : Graphs.TemporalGraph V) (pos : ℕ → Fin k → V) : Prop :=
  ExploresDynamic G pos

/-- The goal of the family **split into its two parts**: the agents cross only the
edges that are present, and they visit every node of the dynamic graph. -/
theorem goal_iff {G : Graphs.TemporalGraph V} {pos : ℕ → Fin k → V} :
    Goal G pos ↔ MovesAlongEdges G pos ∧ ∃ T, TeamExploresBy pos T := Iff.rfl

-- problem: dynamic-exploration
/-- **Terminating exploration of a dynamic graph** -- the goal of the variant `ring`:
the agents explore the dynamic graph and then **stop for good**.

This is the "explicit termination" of [DiLuna2020Dynamic], §2.1: "the exploration is
said to be with explicit termination if every agent executing the algorithm within
finite time enters a terminal state and no longer moves".  The agents stop from some
round on -- the `Terminating` predicate of `Common/Goals.lean` -- and the graph has
been explored before they stop. -/
def TerminatingGoal (G : Graphs.TemporalGraph V) (pos : ℕ → Fin k → V)
    (stopped : (Fin k → V) → Fin k → Prop) : Prop :=
  Goal G pos ∧ Terminating (fun t => pos t) stopped (fun _ => True)

-- problem: dynamic-exploration
/-- **Perpetual exploration of a dynamic graph** -- the goal of the variant
`temporal`: every node of the dynamic graph is visited **infinitely often**, by some
agent.

This is the exploration goal of [Gotoh2021Dynamic]: the agents keep exploring the
temporally connected graph for ever. -/
def PerpetualGoal (G : Graphs.TemporalGraph V) (pos : ℕ → Fin k → V) : Prop :=
  MovesAlongEdges G pos ∧ ∀ v t, ∃ t' ≥ t, ∃ a, pos t' a = v

/-- The terminating goal of the family, in the vocabulary of `Common/Goals.lean`. -/
theorem terminatingGoal_iff {G : Graphs.TemporalGraph V} {pos : ℕ → Fin k → V}
    {stopped : (Fin k → V) → Fin k → Prop} :
    TerminatingGoal G pos stopped ↔
      Goal G pos ∧ Terminating (fun t => pos t) stopped (fun _ => True) := Iff.rfl

/-- The perpetual goal of the family **is** the perpetual exploration goal of
`Common/Goals.lean`, read on the run of the agents. -/
theorem perpetualGoal_iff {G : Graphs.TemporalGraph V} {pos : ℕ → Fin k → V} :
    PerpetualGoal G pos ↔
      MovesAlongEdges G pos ∧
        PerpetualExploration (fun t => pos t) (fun cfg v => ∃ a, cfg a = v) := by
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun v t => ?_⟩
    obtain ⟨t', ht', ⟨a, ha⟩⟩ := h v t
    exact ⟨t', ht', ⟨a, ha⟩⟩
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    intro v t
    obtain ⟨t', ht', ⟨a, ha⟩⟩ := h v t
    exact ⟨t', ht', ⟨a, ha⟩⟩

/-- The terminating goal of the family visits every node of the dynamic graph: it is
the exploration goal of `Common/Goals.lean` read on the run of the agents. -/
theorem terminatingGoal_exploration {G : Graphs.TemporalGraph V} {pos : ℕ → Fin k → V}
    {stopped : (Fin k → V) → Fin k → Prop} (h : TerminatingGoal G pos stopped) :
    Exploration (fun t => pos t) (fun cfg v => ∃ a, cfg a = v) := by
  obtain ⟨⟨_, ⟨T, hT⟩⟩, _⟩ := h
  intro v
  obtain ⟨t, ht, ⟨a, ha⟩⟩ := hT v
  exact ⟨t, ⟨a, ha⟩⟩

/-- The terminating goal of the family **is** the goal of the family: a team that
explores the dynamic graph and stops for good has explored it. -/
theorem TerminatingGoal.explores {G : Graphs.TemporalGraph V} {pos : ℕ → Fin k → V}
    {stopped : (Fin k → V) → Fin k → Prop} (h : TerminatingGoal G pos stopped) :
    Goal G pos := h.1

/-- The **first round** in which the node `v` is visited, when it is visited at all.
It is the time of first success of `Common/Goals.lean`, read on the predicate "the
node `v` has been visited by now". -/
noncomputable abbrev firstVisit (pos : ℕ → Fin k → V) (v : V)
    (h : ∃ t, ∃ a, pos t a = v) : ℕ :=
  Measures.firstTime (P := fun n => ∃ a, pos n a = v) (c := fun n => n) h

/-- A perpetual exploration **is** an exploration: on a graph with `n` nodes, there is
a round by which every node has been visited.  (The instances of the family are
finite graphs.) -/
theorem PerpetualGoal.explores [Fintype V] {G : Graphs.TemporalGraph V}
    {pos : ℕ → Fin k → V} (h : PerpetualGoal G pos) : Goal G pos := by
  obtain ⟨hmov, hperp⟩ := h
  refine ⟨hmov, ?_⟩
  classical
  -- every node is visited at some round
  have hfirst : ∀ v : V, ∃ t, ∃ a, pos t a = v := by
    intro v
    obtain ⟨t, _, ⟨a, ha⟩⟩ := hperp v 0
    exact ⟨t, ⟨a, ha⟩⟩
  -- the round by which every node has been visited
  refine ⟨Finset.univ.sup (fun w => firstVisit pos w (hfirst w)), ?_⟩
  intro v
  -- the node `v` is visited at its first visit round
  have hspec : ∃ a, pos (firstVisit pos v (hfirst v)) a = v :=
    Measures.firstTime_spec (P := fun n => ∃ a, pos n a = v) (c := fun n => n) (h := hfirst v)
  obtain ⟨a, ha⟩ := hspec
  refine ⟨firstVisit pos v (hfirst v), ?_, ⟨a, ha⟩⟩
  exact Finset.le_sup (f := fun w => firstVisit pos w (hfirst w)) (s := Finset.univ)
    (Finset.mem_univ v)

/-- The perpetual goal of the family visits every node of the dynamic graph. -/
theorem perpetualGoal_exploration {G : Graphs.TemporalGraph V} {pos : ℕ → Fin k → V}
    (h : PerpetualGoal G pos) :
    Exploration (fun t => pos t) (fun cfg v => ∃ a, cfg a = v) := by
  intro v
  obtain ⟨t, _, ⟨a, ha⟩⟩ := h.2 v 0
  exact ⟨t, ⟨a, ha⟩⟩

/-! ## The two readings are different requirements -/

/-- **A team that stops for good does not explore for ever.**  From the round in
which the team stops, the agents do not move any more, so they visit only the nodes
they occupied when they stopped: on a graph with more nodes than agents, some node
is visited only finitely many times.

This is why the two variants of the family ask for two different things: the variant
`ring` asks for the terminating goal, the variant `temporal` for the perpetual one. -/
theorem terminatingGoal_not_perpetual [Fintype V] {G : Graphs.TemporalGraph V}
    {pos : ℕ → Fin k → V} {stopped : (Fin k → V) → Fin k → Prop}
    (hkV : k < Fintype.card V)
    (hstable : ∀ t a, stopped (pos t) a → ∀ t' ≥ t, pos t' a = pos t a)
    (h : TerminatingGoal G pos stopped) : ¬ PerpetualGoal G pos := by
  obtain ⟨_, ⟨T, hT, _⟩⟩ := h
  -- from round T on, the agents do not move any more
  have hfreeze : ∀ t ≥ T, ∀ a, pos t a = pos T a := by
    intro t ht a
    exact hstable T a (hT T le_rfl a) t ht
  rintro ⟨_, hperp⟩
  -- every node is occupied by some agent at round T
  have hsurj : Function.Surjective (pos T) := by
    intro v
    obtain ⟨t', ht', ⟨a, ha⟩⟩ := hperp v T
    exact ⟨a, (hfreeze t' ht' a).symm ▸ ha⟩
  -- so there are no more nodes than agents
  have hcard : Fintype.card V ≤ k := by
    have h := Fintype.card_le_of_surjective (pos T) hsurj
    simpa using h
  omega

/-- **A team that explores for ever does not stop for good**: the other way round of
`terminatingGoal_not_perpetual`. -/
theorem perpetualGoal_not_terminating [Fintype V] {G : Graphs.TemporalGraph V}
    {pos : ℕ → Fin k → V} {stopped : (Fin k → V) → Fin k → Prop}
    (hkV : k < Fintype.card V)
    (hstable : ∀ t a, stopped (pos t) a → ∀ t' ≥ t, pos t' a = pos t a)
    (h : PerpetualGoal G pos) : ¬ TerminatingGoal G pos stopped :=
  fun ht => terminatingGoal_not_perpetual hkV hstable ht h

/-! ## The measures of the family -/

/-- The **number of agents** of a team: the primary measure of the family -- the
survey counts the number of agents *needed* to explore the dynamic graph. -/
def numAgents (ι : Type*) [Fintype ι] : ℕ := Fintype.card ι

/-- A team of `k` agents has `k` agents. -/
theorem numAgents_fin (k : ℕ) : numAgents (Fin k) = k := by simp [numAgents]

/-- The **exploration time**: the first round by which every node of the dynamic
graph has been visited by some agent.

This is the time measure of the family, in rounds: the time of first success of
`Common/Goals.lean`, read on the predicate "every node has been visited by now".
The hypothesis is the promise that the graph is explored at some round. -/
noncomputable abbrev ExplorationTime (pos : ℕ → Fin k → V)
    (h : ∃ T, TeamExploresBy pos T) : ℕ :=
  Measures.firstTime (P := fun t => TeamExploresBy pos t) (c := fun t => t) h

/-- At the exploration time every node has been visited. -/
theorem ExplorationTime_spec {pos : ℕ → Fin k → V} {h : ∃ T, TeamExploresBy pos T} :
    TeamExploresBy pos (ExplorationTime pos h) := Measures.firstTime_spec (P := fun t => TeamExploresBy pos t) (c := fun t => t) (h := h)

/-- The exploration time is the *least* round by which every node has been visited. -/
theorem ExplorationTime_min {pos : ℕ → Fin k → V} {h : ∃ T, TeamExploresBy pos T} {t : ℕ}
    (ht : TeamExploresBy pos t) : ExplorationTime pos h ≤ t :=
  Measures.firstTime_le (P := fun t => TeamExploresBy pos t) (c := fun t => t) (h := h) ht

/-- The **termination time**: the first round in which every agent has stopped.  It
is the time measure of the terminating goal of the variant `ring`, and it is the
`StopTime` of `Common/Goals.lean`. -/
noncomputable abbrev TerminationTime (pos : ℕ → Fin k → V)
    (stopped : (Fin k → V) → Fin k → Prop) (h : ∃ t, ∀ a, stopped (pos t) a) : ℕ :=
  Measures.firstTime (P := fun cfg => ∀ a, stopped cfg a) (c := fun t => pos t) h

/-- At the termination time every agent has stopped. -/
theorem TerminationTime_spec {pos : ℕ → Fin k → V} {stopped : (Fin k → V) → Fin k → Prop}
    {h : ∃ t, ∀ a, stopped (pos t) a} :
    ∀ a, stopped (pos (TerminationTime pos stopped h)) a :=
  Measures.firstTime_spec (P := fun cfg => ∀ a, stopped cfg a) (c := fun t => pos t) (h := h)

/-- The **time bound** of the variant `ring`: two agents that know an upper bound
`N ≥ n` on the size of the ring explore it and stop within `3N - 6` rounds
([DiLuna2020Dynamic], Theorem 3). -/
def ringTimeBound (N : ℕ) : ℕ := 3 * N - 6

/-- The bound `3N - 6` is a number of rounds. -/
theorem ringTimeBound_nonneg (N : ℕ) : 0 ≤ ringTimeBound N := by
  rw [ringTimeBound]
  omega

/-- The agents of the variant `ring` know an upper bound `N` on the number of nodes
`n` of the ring ([DiLuna2020Dynamic], §3.1: "the agents know an upper-bound
`N ≥ n` on the ring size").  This is the shared predicate `Problems.KnowsBoundN`. -/
abbrev KnowsBoundOnSize [Fintype V] (N : ℕ) : Prop := Problems.KnowsBoundN (V := V) N

/-! ## The defaults of the family, and the axes it ignores -/

/-- The **default value of the `dynamics` axis**: the value of the survey's standard
variant `ring` -- **1-interval connectivity**. -/
def defaultDynamics : Graphs.Dynamics := .oneInterval

/-- The default dynamics of the family, read on a dynamic graph: every snapshot of
the graph is connected. -/
def DefaultDynamics (G : Graphs.TemporalGraph V) : Prop :=
  Graphs.Dynamics.holds defaultDynamics G

/-- The default dynamics of the family **is** 1-interval connectivity. -/
theorem defaultDynamics_iff {G : Graphs.TemporalGraph V} :
    DefaultDynamics G ↔ Graphs.OneIntervalConnected G := Iff.rfl

/-- The default dynamics of the family is **stronger** than the temporal
connectivity of the variant `temporal`: a graph that is 1-interval connected is
temporally connected ([DiLuna2020Dynamic], §1.1.2: the 1-interval-connected systems
are a subclass of the temporally connected ones).

This is the inclusion between the two values of the `dynamics` axis that the two
variants of the family use. -/
theorem defaultDynamics_temporal {G : Graphs.TemporalGraph V} (h : DefaultDynamics G) :
    Graphs.TemporallyConnected G := by
  rw [defaultDynamics_iff] at h
  exact h.temporallyConnected

/-- The **ignored axes** of the family: the eight axes of the model
`mobile-agents-on-graphs` that the two variants of `dynamic-exploration` do not vary
(`data/problems/dynamic-exploration.json`, `"ignore_axes"`).  The model of the family
fixes them once; `FixedAssumptions` says how. -/
def IgnoredAxes : List String :=
  ["count", "faults", "communication", "initial", "node-memory", "node-ids",
   "algorithm", "ids"]

/-- The **fixed assumptions** of the model of the family: the value of each ignored
axis that is a proposition on the instance.  The other ignored axes -- the
*communication* and the *node-memory* axes, which are parts of the agents' view, and
the *algorithm* axis, which is the determinism of the program -- are carried by
`Graphs.silentView`, `Graphs.NoWhiteboard` and `Graphs.DeterministicStep`
(`Graphs/Agents.lean`). -/
def FixedAssumptions (k n : ℕ) (id : Graphs.Labelling k ℕ) (Follows : ℕ → Fin k → Prop)
    (pos₀ : Fin k → V) : Prop :=
  Graphs.AnyCount k n ∧
  Graphs.NoFaults Follows ∧
  Graphs.Anonymous id ∧
  Graphs.ArbitraryStart pos₀

/-! ## The trivial instance: one agent on the one-node dynamic graph -/

/-- The **one-node graph**: the graph on the single node of `Fin 1`, with no edge. -/
def oneNodeGraph : SimpleGraph (Fin 1) := SimpleGraph.fromRel fun _ _ => False

/-- The **one-node dynamic graph**: the same graph in every round. -/
def oneNodeDynamic : Graphs.TemporalGraph (Fin 1) := fun _ => oneNodeGraph

/-- The **trivial run**: the single agent stands on the only node, for ever. -/
def trivialPos : ℕ → Fin 1 → Fin 1 := fun _ _ => 0

/-- The trivial run follows the edges of the round: the agent never moves. -/
theorem trivialPos_moves : MovesAlongEdges oneNodeDynamic trivialPos := by
  intro t a
  exact Or.inl rfl

/-- The trivial run visits every node. -/
theorem trivialPos_explores : ∃ T, TeamExploresBy trivialPos T := by
  refine ⟨0, ?_⟩
  intro v
  have hv : v = (0 : Fin 1) := Fin.ext (by omega)
  subst hv
  exact ⟨0, le_rfl, 0, rfl⟩

/-- **The goal of the family is satisfiable**: on the one-node dynamic graph the
single agent visits the only node. -/
theorem goal_trivial : Goal oneNodeDynamic trivialPos :=
  ⟨trivialPos_moves, trivialPos_explores⟩

/-- **The terminating goal of the family is satisfiable**: the agent visits the only
node and stops for good. -/
theorem terminatingGoal_trivial :
    TerminatingGoal oneNodeDynamic trivialPos (fun _ _ => True) :=
  ⟨goal_trivial, 0, fun _ _ _ => trivial, trivial⟩

/-- **The perpetual goal of the family is satisfiable**: the agent visits the only
node in every round. -/
theorem perpetualGoal_trivial : PerpetualGoal oneNodeDynamic trivialPos := by
  refine ⟨trivialPos_moves, ?_⟩
  intro v t
  have hv : v = (0 : Fin 1) := Fin.ext (by omega)
  subst hv
  exact ⟨t, le_rfl, 0, rfl⟩

/-! ## The goals are not trivial: a team that never moves -/

/-- The **two-node graph**: the two nodes are joined by an edge. -/
def twoNodeGraph : SimpleGraph (Fin 2) := SimpleGraph.fromRel fun x y => x ≠ y

/-- The **two-node dynamic graph**: the same graph in every round. -/
def twoNodeDynamic : Graphs.TemporalGraph (Fin 2) := fun _ => twoNodeGraph

/-- The **stuck run**: the single agent stands on the first node and never moves. -/
def stuckPos : ℕ → Fin 1 → Fin 2 := fun _ _ => 0

/-- The stuck run never visits the second node. -/
theorem stuckPos_not_explores : ¬ (∃ T, TeamExploresBy stuckPos T) := by
  rintro ⟨T, hT⟩
  obtain ⟨t, _, ⟨a, ha⟩⟩ := hT 1
  have h0 : stuckPos t a = (0 : Fin 2) := rfl
  rw [h0] at ha
  exact absurd ha (by decide)

/-- **The goal of the family is not trivial**: a team that never moves does not
explore the two-node dynamic graph. -/
theorem goal_not_trivial : ¬ Goal twoNodeDynamic stuckPos := by
  rintro ⟨_, ⟨T, hT⟩⟩
  exact stuckPos_not_explores ⟨T, hT⟩

/-- **The terminating goal of the family is not trivial**: a team that never moves
does not explore the two-node dynamic graph, whatever it does afterwards. -/
theorem terminatingGoal_not_trivial :
    ¬ TerminatingGoal twoNodeDynamic stuckPos (fun _ _ => True) := by
  rintro ⟨h, _, _⟩
  exact goal_not_trivial h

/-- **The perpetual goal of the family is not trivial**: a team that never moves does
not visit the second node again and again. -/
theorem perpetualGoal_not_trivial : ¬ PerpetualGoal twoNodeDynamic stuckPos := by
  rintro ⟨_, hv⟩
  obtain ⟨t, _, ⟨a, ha⟩⟩ := hv 1 0
  have h0 : stuckPos t a = (0 : Fin 2) := rfl
  rw [h0] at ha
  exact absurd ha (by decide)

/-- The goal of the family is **not** true of every run. -/
theorem goal_not_satisfied_by_all :
    ¬ (∀ (G : Graphs.TemporalGraph (Fin 2)) (pos : ℕ → Fin 1 → Fin 2), Goal G pos) :=
  fun h => goal_not_trivial (h _ _)

/-- The terminating goal of the family is **not** true of every run. -/
theorem terminatingGoal_not_satisfied_by_all :
    ¬ (∀ (G : Graphs.TemporalGraph (Fin 2)) (pos : ℕ → Fin 1 → Fin 2)
        (stopped : (Fin 1 → Fin 2) → Fin 1 → Prop), TerminatingGoal G pos stopped) :=
  fun h => terminatingGoal_not_trivial (h _ _ _)

/-- The perpetual goal of the family is **not** true of every run. -/
theorem perpetualGoal_not_satisfied_by_all :
    ¬ (∀ (G : Graphs.TemporalGraph (Fin 2)) (pos : ℕ → Fin 1 → Fin 2),
        PerpetualGoal G pos) :=
  fun h => perpetualGoal_not_trivial (h _ _)

/-! ## The goals on an execution of the Look–Compute–Move engine -/

/-- The **trajectory** of an execution: the node each agent occupies in each round.
It is the read of an execution that the goals above are stated on. -/
def trajectory {ι : Type*} {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) : ℕ → ι → sys.Pos :=
  fun t i => (e.conf t i).1.1

/-- The **goal of the family**, read on the trajectory of an execution: the agents of
the execution explore the dynamic graph `G`. -/
def ExecutionGoal {S : Type*} {sys : System (Fin k)} {alg : Algorithm sys S}
    (G : Graphs.TemporalGraph sys.Pos) (e : Execution sys alg) : Prop :=
  Goal G (trajectory e)

/-- The **terminating goal of the family**, read on the trajectory of an execution. -/
def ExecutionTerminatingGoal {S : Type*} {sys : System (Fin k)} {alg : Algorithm sys S}
    (G : Graphs.TemporalGraph sys.Pos) (e : Execution sys alg)
    (stopped : (Fin k → sys.Pos) → Fin k → Prop) : Prop :=
  TerminatingGoal G (trajectory e) stopped

/-- The **perpetual goal of the family**, read on the trajectory of an execution. -/
def ExecutionPerpetualGoal {S : Type*} {sys : System (Fin k)} {alg : Algorithm sys S}
    (G : Graphs.TemporalGraph sys.Pos) (e : Execution sys alg) : Prop :=
  PerpetualGoal G (trajectory e)

/-- A **toy system** for the sanity lemmas: one agent on the one-node graph.  The
adversary's choice in a round is the graph of that round, and the agent never moves. -/
def oneNodeSystem : System (Fin 1) where
  Pos := Fin 1
  Light := Unit
  Snap := Unit
  Act := Unit
  Adv := SimpleGraph (Fin 1)
  look := fun _ _ _ => ()
  move := fun _ c i _ => (c i).1

/-- The **toy algorithm**: the agent does nothing, in every round. -/
def oneNodeAlg : Algorithm oneNodeSystem Unit where
  init := ()
  initLight := ()
  compute := fun _ _ => ((), (), ())

/-- The **trivial execution**: the agent stands on the only node, in every round. -/
def oneNodeExec : Execution oneNodeSystem oneNodeAlg where
  conf := fun _ i => (((0 : Fin 1), ()), ())
  sched := fun _ => Set.univ
  adv := fun _ => oneNodeGraph
  step_eq := by
    intro t
    funext i
    simp [step, oneNodeSystem, oneNodeAlg, Set.mem_univ]

/-- The trivial execution is fully synchronous: the agent acts in every round. -/
theorem oneNodeExec_isFSync : ExecUnder IsFSync oneNodeExec := by
  simp [ExecUnder, oneNodeExec, IsFSync]

/-- In the trivial execution the agent stands on the only node in every round. -/
theorem oneNodeExec_trajectory (t : ℕ) (i : Fin 1) : trajectory oneNodeExec t i = (0 : Fin 1) :=
  rfl

/-- The trivial execution meets the goal of the family. -/
theorem oneNodeExec_goal : ExecutionGoal oneNodeDynamic oneNodeExec := by
  have h1 : MovesAlongEdges oneNodeDynamic (trajectory oneNodeExec) := by
    intro t a
    exact Or.inl ((oneNodeExec_trajectory (t + 1) a).trans (oneNodeExec_trajectory t a).symm)
  refine ⟨h1, ?_⟩
  refine ⟨0, ?_⟩
  intro v
  have hv : v = (0 : Fin 1) := Fin.ext (by omega)
  subst hv
  exact ⟨0, le_rfl, 0, rfl⟩

end MobilityMatters.Survey.DynamicExploration
