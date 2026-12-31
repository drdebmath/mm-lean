module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Round
public import MobilityMatters.Graphs.Agents
public import MobilityMatters.Graphs.Dynamics
public import MobilityMatters.Specs.Graphs
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
# Gathering in graphs: the goals and the measures

The survey's family `gathering-graphs` ("Gathering in graphs", model
`mobile-agents-on-graphs`) asks for `k ≥ 2` **agents** that start at different
**nodes** of an unknown connected **graph** to meet on one node, possibly in the
presence of **Byzantine** agents.  This file gives the family its **goals** and its
**measures**, once; the model of each variant -- the `Formalization.Model` that
carries the assumptions the survey records for it -- is in
`MobilityMatters/Survey/GatheringGraphs/Models/<Variant>.lean`, assembled from the
mobile-agents-on-graphs engine (`MobilityMatters.Assemble.GraphAgents`).

The two readings of the survey's *detection* are the two goals of the literature
([Dieudonne2016Anonymous], §1):

* **gathering**: in some round all the good agents are at the same node, possibly
  without knowing it -- the second universal algorithm of [Dieudonne2016Anonymous]
  gathers the agents "although they cannot tell if gathering is over";
* **gathering with detection**: in some round all the good agents are at the same
  node *and each of them declares that the gathering is accomplished*
  ([Dieudonne2016Anonymous], §1; [Molla2023Fast], §1: "once the robots gather, they
  must subsequently realize that gathering has occurred and then terminate").

The Byzantine variants add **termination**: "all good agents must eventually be in
the same node in the same round and simultaneously declare termination and stop"
([Dieudonne2014Mischief], §1.2).  So the family has four goals: meeting and
meeting with detection, each of them either terminating or not.

The **measures** of the family are the **time** -- "the number of rounds between
the wake-up of the first good agent and the stop of all good agents"
([Dieudonne2014Mischief], §1.2) -- and the **team**, "the number of good agents
that guarantees `f`-Byzantine gathering" ([Dieudonne2014Mischief], §1.2, Table I:
`f + 2` good agents when the size of the graph is unknown, `f + 1` against
strongly Byzantine agents when it is known).

The goals are stated on the **positions** of the agents, `pos : ℕ → Fin k → V`, and
they reuse the spec predicate of the family,
`MobilityMatters.Specs.GathersInGraph` (tagged `-- problem: gathering-graphs`):
the good agents are at one node in the same round, and (with detection) each of
them declares it.

## The variants, their assumptions, and the Lean component of each

The assumptions are the ones the survey records for each variant
(`data/problems/gathering-graphs.json`); `topology` is not recorded for any of
them, so it is the level-0 value of the axis, "any connected graph"
(`Graphs.ArbitraryTopology`).

| variant | its assumptions (the survey's JSON) | the Lean component of each |
|---|---|---|
| `anonymous` | dynamics = static, direction = undirected, timing = sync, faults = none (ids is not recorded: the level-0 value is `anonymous`) | `Graphs.Static`, `Graphs.Undirected`, `Schedule.AgentSync`, `Graphs.NoFaults`, `Graphs.Anonymous`; goals `Gathers`, `GathersWithDetection`, `TerminatingGathers`, `TerminatingGathersWithDetection`; measures `GatherTime`, `DetectionTime`, `StopGatherTime`, `Team.goodCount` |
| `labelled` | dynamics = static, direction = undirected, timing = sync, faults = none, ids = unique | `Graphs.Static`, `Graphs.Undirected`, `Schedule.AgentSync`, `Graphs.NoFaults`, `Graphs.UniqueIds`; the goals and the measures as above |
| `homonymous` | dynamics = static, direction = undirected, timing = sync, faults = none, ids = homonymous | `Graphs.Static`, `Graphs.Undirected`, `Schedule.AgentSync`, `Graphs.NoFaults`, `Graphs.Homonymous`; the goals and the measures as above |
| `weak-byzantine` | dynamics = static, direction = undirected, timing = sync, faults = weak-byzantine, ids = unique | `Graphs.Static`, `Graphs.Undirected`, `Schedule.AgentSync`, `Graphs.WeakByzantine`, `Graphs.UniqueIds`; the goals and the measures as above; the *team* is `Team.withFaulty` |
| `byzantine` | dynamics = static, direction = undirected, timing = sync, faults = strong-byzantine, ids = unique | `Graphs.Static`, `Graphs.Undirected`, `Schedule.AgentSync`, `Graphs.StrongByzantine`, `Graphs.UniqueIds`; the goals and the measures as above; the *team* is `Team.withFaulty` |

Where the rest now lives (the table above is the original plan; the assembled models
read the axes through the engine's assumption files):

* the model of each variant, `MobilityMatters/Survey/GatheringGraphs/Models/<Variant>.lean`
  (the `Formalization.Model` that carries the assumptions above), with the obligations
  in `MobilityMatters/Formalization/Claims/GatheringGraphs/` and their discharge in
  `MobilityMatters/Survey/GatheringGraphs/Proofs.lean`;
* the crash and Byzantine faults: `MobilityMatters/Common/Faults.lean`, and the
  readings of the `faults` axis the models use,
  `MobilityMatters/Assemble/GraphAgents/Assumptions/Model/Faults/`.

The model rests on two layer files: the agents'
Look–Compute–Move system on a **port-labelled** graph -- positions on a graph,
**ports**, and the **view** of an agent (the labels of the agents it meets) --
`MobilityMatters/Graphs/AgentsRound.lean`, and the port-labelled graphs themselves
(rings, paths, grids, tori, trees, hypercubes) and their distances,
`MobilityMatters/Graphs/Topology.lean`.  The goals of this file are read on the
executions of that system through `positions`, below.

[Dieudonne2014Mischief]: https://doi.org/10.1145/2629656
[Dieudonne2016Anonymous]: https://doi.org/10.1007/s00453-015-9982-0
[Molla2023Fast]: https://doi.org/10.1109/IPDPS54959.2023.00015
-/

namespace MobilityMatters.Survey.GatheringGraphs

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Schedule
open MobilityMatters.Specs

variable {k : ℕ} {V : Type*}

/-! ## The team

A **team** is the set of agents that play the gathering problem: the **good**
agents, which follow the algorithm and must gather, and the **faulty** ones, which
may move arbitrarily.  The survey's *team* measure is the number of good agents
([Dieudonne2014Mischief], §1.2: "We assume that up to `f` agents can be Byzantine.
All other agents are called good"; the *team* of the `weak-byzantine` and
`byzantine` variants is `f + 2` good agents when the size of the graph is unknown
and `f + 1` when it is known). -/

/-- A **team** of agents for the gathering problem: the good agents, which must
gather, and the faulty agents, which may move arbitrarily; the two sets partition
the agents. -/
structure Team (k : ℕ) where
  /-- the good agents: they must gather -/
  good : Finset (Fin k)
  /-- the faulty agents: they may do anything -/
  faulty : Finset (Fin k)
  /-- the good and the faulty agents are disjoint -/
  disjoint : Disjoint good faulty
  /-- every agent is either good or faulty -/
  cover : good ∪ faulty = Finset.univ

/-- The number of good agents of a team: the survey's *team* measure. -/
def Team.goodCount (t : Team k) : ℕ := t.good.card

/-- The number of faulty agents of a team. -/
def Team.faultyCount (t : Team k) : ℕ := t.faulty.card

/-- The good and the faulty agents together are all the agents. -/
theorem Team.card_add (t : Team k) : t.goodCount + t.faultyCount = k := by
  have h : (t.good ∪ t.faulty).card = t.good.card + t.faulty.card :=
    Finset.card_union_of_disjoint t.disjoint
  rw [t.cover, Finset.card_univ, Fintype.card_fin] at h
  show t.good.card + t.faulty.card = k
  exact h.symm

/-- The *team* measure is at most the number of agents. -/
theorem Team.goodCount_le (t : Team k) : t.goodCount ≤ k := by
  have h := Team.card_add t
  omega

/-- The first `f` agents of `k`: the faulty agents of a team with `f` faulty
agents. -/
def faultySet (k f : ℕ) (hf : f ≤ k) : Finset (Fin k) :=
  Finset.univ.map (Fin.castLEEmb hf)

/-- There are `f` of them. -/
theorem faultySet_card (k f : ℕ) (hf : f ≤ k) : (faultySet k f hf).card = f := by
  show (Finset.univ.map (Fin.castLEEmb hf) : Finset (Fin k)).card = f
  rw [Finset.card_map]
  simp

/-- The team of the **fault-free** variants: every agent is good. -/
def Team.noFaulty (k : ℕ) : Team k where
  good := Finset.univ
  faulty := ∅
  disjoint := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp at ha2
  cover := Finset.union_empty Finset.univ

/-- In the fault-free team every agent is good: the *team* measure is the number
of agents. -/
theorem Team.noFaulty_goodCount (k : ℕ) : (Team.noFaulty k).goodCount = k := by
  show (Finset.univ : Finset (Fin k)).card = k
  simp

/-- A team with `f` faulty agents: the first `f` agents are faulty, the others are
good.  Its *team* measure is `k - f`. -/
def Team.withFaulty (k f : ℕ) (hf : f ≤ k) : Team k where
  faulty := faultySet k f hf
  good := Finset.univ \ faultySet k f hf
  disjoint := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    exact (Finset.mem_sdiff.mp ha1).2 ha2
  cover := by
    refine Finset.eq_univ_of_forall fun a => ?_
    by_cases h : a ∈ faultySet k f hf
    · simp [h]
    · simp [h]

/-- The team measure of a team with `f` faulty agents: `k - f` good agents.  This
is the shape of the survey's *team* bounds, `f + 2` good agents against `f`
Byzantine ones when the size of the graph is unknown ([Dieudonne2014Mischief],
Theorem 3.11 for weakly Byzantine agents and Theorem 4.7 for strongly Byzantine
ones). -/
theorem Team.withFaulty_card (k f : ℕ) (hf : f ≤ k) :
    (Team.withFaulty k f hf).faultyCount = f ∧
      (Team.withFaulty k f hf).goodCount = k - f := by
  have hcard : (Team.withFaulty k f hf).faulty.card = f := by
    show (Finset.univ.map (Fin.castLEEmb hf) : Finset (Fin k)).card = f
    rw [Finset.card_map (s := (Finset.univ : Finset (Fin f))) (Fin.castLEEmb hf)]
    simp
  have hsum : (Team.withFaulty k f hf).good.card + (Team.withFaulty k f hf).faulty.card = k := by
    have h := Finset.card_sdiff_add_card_eq_card (s := (Team.withFaulty k f hf).faulty)
      (t := (Finset.univ : Finset (Fin k))) (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  constructor
  · show (Team.withFaulty k f hf).faulty.card = f
    exact hcard
  · show (Team.withFaulty k f hf).good.card = k - f
    rw [hcard] at hsum
    omega

/-! ## The goals

The configuration of the agents in a round is their position function
`cfg : Fin k → V`; a run is `pos : ℕ → Fin k → V`. -/

/-- The good agents are **gathered** in the configuration `cfg`: they stand on one
node.  This is the survey's "all agents must be at the same node at the same time"
(the statement of the family `gathering-graphs`). -/
def GatheredIn {k : ℕ} (good : Finset (Fin k)) (cfg : Fin k → V) : Prop :=
  ∃ v, ∀ a ∈ good, cfg a = v

/-- **Gathering**: in some round, all the good agents are at the same node.  This
is the goal *without* detection: the agents meet, but they may not know it
([Dieudonne2016Anonymous], §1). -/
def Gathers {k : ℕ} (good : Finset (Fin k)) (pos : ℕ → Fin k → V) : Prop :=
  GathersInGraph good pos (fun _ _ => True)

/-- **Gathering with detection**: in some round, all the good agents are at the
same node *and each of them declares that the gathering is accomplished*
([Dieudonne2016Anonymous], §1; [Molla2023Fast], §1). -/
def GathersWithDetection {k : ℕ} (good : Finset (Fin k)) (pos : ℕ → Fin k → V)
    (declares : ℕ → Fin k → Prop) : Prop :=
  GathersInGraph good pos declares

/-- The good agents are gathered in round `t` and each of them declares it: the
goal `GathersWithDetection` read in one round. -/
def GathersWithDetectionAt {k : ℕ} (good : Finset (Fin k)) (pos : ℕ → Fin k → V)
    (declares : ℕ → Fin k → Prop) (t : ℕ) : Prop :=
  ∃ v, (∀ a ∈ good, pos t a = v) ∧ (∀ a ∈ good, declares t a)

/-- **Terminating gathering**: from some round on, the good agents stay gathered
on one node -- they meet and stop for good.  This is the goal of the anonymous
variants without a bound on the size of the graph ([Dieudonne2016Anonymous], §1:
"all agents eventually get to one node and stop"), and it is what the Byzantine
variants require ([Dieudonne2014Mischief], §1.2: the good agents "simultaneously
declare termination and stop"). -/
def TerminatingGathers {k : ℕ} (good : Finset (Fin k)) (pos : ℕ → Fin k → V) : Prop :=
  ∃ v, EventuallyForever pos (fun cfg => ∀ a ∈ good, cfg a = v)

/-- **Terminating gathering with detection**: from some round on, the good agents
stay gathered on one node, and each of them declares that the gathering is
accomplished.  This is the goal of the Byzantine variants of the family. -/
def TerminatingGathersWithDetection {k : ℕ} (good : Finset (Fin k))
    (pos : ℕ → Fin k → V) (declares : ℕ → Fin k → Prop) : Prop :=
  ∃ T v, (∀ t ≥ T, ∀ a ∈ good, pos t a = v) ∧ (∀ a ∈ good, declares T a)

/-! ## The goals, read off the spec predicate

The spec predicate of the family, `MobilityMatters.Specs.GathersInGraph`, bundles
the two readings of *detection*; these are the two goals it stands for. -/

/-- The spec predicate of the family, read without detection: the good agents are
at one node in some round. -/
theorem gathers_iff_exists {k : ℕ} {good : Finset (Fin k)} {pos : ℕ → Fin k → V} :
    Gathers good pos ↔ ∃ t, GatheredIn good (pos t) := by
  constructor
  · rintro ⟨T, v, h⟩
    exact ⟨T, v, fun a ha => (h a ha).1⟩
  · rintro ⟨t, v, h⟩
    exact ⟨t, v, fun a ha => ⟨h a ha, trivial⟩⟩

/-- The spec predicate of the family, read with detection: the good agents are at
one node in some round, and each of them declares it. -/
theorem gathersWithDetection_iff_exists {k : ℕ} {good : Finset (Fin k)}
    {pos : ℕ → Fin k → V} {declares : ℕ → Fin k → Prop} :
    GathersWithDetection good pos declares ↔
      ∃ t, GathersWithDetectionAt good pos declares t := by
  constructor
  · rintro ⟨T, v, h⟩
    exact ⟨T, v, fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩
  · rintro ⟨t, v, h1, h2⟩
    exact ⟨t, v, fun a ha => ⟨h1 a ha, h2 a ha⟩⟩

/-! ## The measures -/

/-- The **time** measure of the family: the number of rounds until the good agents
meet.  ([Dieudonne2014Mischief], §1.2: "The time of a gathering algorithm is the
number of rounds between the wake-up of the first good agent and the stop of all
good agents".) -/
noncomputable abbrev GatherTime {k : ℕ} (good : Finset (Fin k)) (pos : ℕ → Fin k → V)
    (h : Gathers good pos) : ℕ :=
  Measures.firstTime (P := GatheredIn good) (c := pos) (gathers_iff_exists.mp h)

/-- The **time** of gathering *with detection*: the first round in which the good
agents are gathered and each of them declares it.  ([Dieudonne2016Anonymous], §1:
the time is "the number of rounds between the wake-up of the first agent and the
round when all agents declare that gathering is accomplished".) -/
noncomputable abbrev DetectionTime {k : ℕ} (good : Finset (Fin k)) (pos : ℕ → Fin k → V)
    (declares : ℕ → Fin k → Prop) (h : GathersWithDetection good pos declares) : ℕ :=
  Measures.firstTime (P := fun t => GathersWithDetectionAt good pos declares t)
    (c := fun t => t) (gathersWithDetection_iff_exists.mp h)

/-- The **time** of the terminating goal: the first round from which the good
agents stay gathered on one node. -/
noncomputable abbrev StopGatherTime {k : ℕ} (good : Finset (Fin k)) (pos : ℕ → Fin k → V)
    (h : TerminatingGathers good pos) : ℕ :=
  Measures.firstTime (P := fun t => ∃ v, ∀ t' ≥ t, ∀ a ∈ good, pos t' a = v)
    (c := fun t => t) (show ∃ t, ∃ v, ∀ t' ≥ t, ∀ a ∈ good, pos t' a = v from by
      obtain ⟨v, ⟨t₀, ht⟩⟩ := h
      exact ⟨t₀, v, fun t' ht' a ha => ht t' ht' a ha⟩)

/-- In the round of the gathering time, the good agents are gathered. -/
theorem GatherTime_spec {k : ℕ} {good : Finset (Fin k)} {pos : ℕ → Fin k → V}
    {h : Gathers good pos} : GatheredIn good (pos (GatherTime good pos h)) :=
  Measures.firstTime_spec (h := gathers_iff_exists.mp h)

/-- The gathering time is no later than any other round in which the good agents
meet. -/
theorem GatherTime_min {k : ℕ} {good : Finset (Fin k)} {pos : ℕ → Fin k → V}
    {h : Gathers good pos} {t : ℕ} (ht : GatheredIn good (pos t)) :
    GatherTime good pos h ≤ t :=
  Measures.firstTime_le (h := gathers_iff_exists.mp h) ht

/-- In the round of the detection time, the good agents are gathered and each of
them declares it. -/
theorem DetectionTime_spec {k : ℕ} {good : Finset (Fin k)} {pos : ℕ → Fin k → V}
    {declares : ℕ → Fin k → Prop} {h : GathersWithDetection good pos declares} :
    GathersWithDetectionAt good pos declares (DetectionTime good pos declares h) :=
  Measures.firstTime_spec (h := gathersWithDetection_iff_exists.mp h)

/-- The detection time is no later than any other round in which the good agents
are gathered and declare it. -/
theorem DetectionTime_min {k : ℕ} {good : Finset (Fin k)} {pos : ℕ → Fin k → V}
    {declares : ℕ → Fin k → Prop} {h : GathersWithDetection good pos declares}
    {t : ℕ} (ht : GathersWithDetectionAt good pos declares t) :
    DetectionTime good pos declares h ≤ t :=
  Measures.firstTime_le (h := gathersWithDetection_iff_exists.mp h) ht

/-! ## The goals on an execution

The Look–Compute–Move engine of `MobilityMatters/Common/Round.lean` produces the
runs the goals are read on: the positions of the entities of an execution are the
first component of their state. -/

/-- The **positions** of the entities of an execution of a Look–Compute–Move
system: the first component of their state.  The gathering goals are stated on
such a position function; when the agents' system exists
(`MobilityMatters/Graphs/AgentsRound.lean`) they are read on the
positions of the agents. -/
def positions {ι : Type*} {sys : System ι} {S : Type*}
    (alg : Algorithm sys S) (e : Execution sys alg) : ℕ → ι → sys.Pos :=
  fun t i => (e.conf t i).1.1

/-! ## The variants and their assumptions

The readings of the assumptions the survey records for each variant, in the
definitions of the layers 0 and 1. -/

/-- The assumptions of the variant `anonymous`: a static undirected graph,
synchronous rounds, anonymous agents, and no faults. -/
def AnonymousAssumptions {k : ℕ} {V : Type*} (G : Graphs.TemporalGraph V)
    (σ : Schedule.RoundSchedule (Fin k)) (Follows : ℕ → Fin k → Prop) : Prop :=
  Graphs.Static G ∧ Graphs.Undirected (Graphs.toDigraph (G 0)) ∧
    Schedule.AgentSync σ ∧ Graphs.Anonymous (fun _ : Fin k => ()) ∧
    Graphs.NoFaults Follows

/-- The assumptions of the variant `labelled`: the same, with distinct
identifiers. -/
def LabelledAssumptions {k : ℕ} {V L : Type*} (G : Graphs.TemporalGraph V)
    (σ : Schedule.RoundSchedule (Fin k)) (id : Graphs.Labelling k L)
    (Follows : ℕ → Fin k → Prop) : Prop :=
  Graphs.Static G ∧ Graphs.Undirected (Graphs.toDigraph (G 0)) ∧
    Schedule.AgentSync σ ∧ Graphs.UniqueIds id ∧ Graphs.NoFaults Follows

/-- The assumptions of the variant `homonymous`: the same, with identifiers that
need not be distinct. -/
def HomonymousAssumptions {k : ℕ} {V L : Type*} (G : Graphs.TemporalGraph V)
    (σ : Schedule.RoundSchedule (Fin k)) (id : Graphs.Labelling k L)
    (Follows : ℕ → Fin k → Prop) : Prop :=
  Graphs.Static G ∧ Graphs.Undirected (Graphs.toDigraph (G 0)) ∧
    Schedule.AgentSync σ ∧ Graphs.Homonymous id ∧ Graphs.NoFaults Follows

/-- The assumptions of the variant `weak-byzantine`: the same, with distinct
identifiers and up to `f` weakly Byzantine agents, which report their true
identifier. -/
def WeakByzantineAssumptions {k : ℕ} {V L : Type*} (f : ℕ) (G : Graphs.TemporalGraph V)
    (σ : Schedule.RoundSchedule (Fin k)) (id : Graphs.Labelling k L)
    (Follows : ℕ → Fin k → Prop) (E : Graphs.Execution k V L) : Prop :=
  Graphs.Static G ∧ Graphs.Undirected (Graphs.toDigraph (G 0)) ∧
    Schedule.AgentSync σ ∧ Graphs.UniqueIds id ∧
    Graphs.WeakByzantine f id Follows E

/-- The assumptions of the variant `byzantine`: the same, with up to `f` strongly
Byzantine agents, which may forge identifiers. -/
def ByzantineAssumptions {k : ℕ} {V L : Type*} (f : ℕ) (G : Graphs.TemporalGraph V)
    (σ : Schedule.RoundSchedule (Fin k)) (id : Graphs.Labelling k L)
    (Follows : ℕ → Fin k → Prop) (E : Graphs.Execution k V L) : Prop :=
  Graphs.Static G ∧ Graphs.Undirected (Graphs.toDigraph (G 0)) ∧
    Schedule.AgentSync σ ∧ Graphs.UniqueIds id ∧
    Graphs.StrongByzantine f id Follows E

/-- The reading of the assumptions of the variant `anonymous` is satisfiable: the
one-node graph is static and undirected, the fully synchronous schedule is
synchronous, the agents are anonymous, and there are no faults. -/
theorem anonymousAssumptions_satisfiable :
    ∃ (G : Graphs.TemporalGraph (Fin 1)) (σ : Schedule.RoundSchedule (Fin 2))
      (Follows : ℕ → Fin 2 → Prop),
      AnonymousAssumptions G σ Follows := by
  refine ⟨fun _ => (⊥ : SimpleGraph (Fin 1)), fun _ => Set.univ, fun _ _ => True, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rfl
  · intro u v huv
    exact absurd huv (fun h => (SimpleGraph.bot_adj u v).mp h)
  · intro t
    rfl
  · intro a b
    rfl
  · intro t a
    trivial

/-! ## The inclusions between the goals

Detection is extra information about a meeting, and termination is extra
information about a meeting: the goals grow in that order. -/

/-- **Gathering with detection implies gathering**: the declaration is extra
information about a meeting that has already taken place. -/
theorem gathersWithDetection_imp_gathers {k : ℕ} {good : Finset (Fin k)}
    {pos : ℕ → Fin k → V} {declares : ℕ → Fin k → Prop}
    (h : GathersWithDetection good pos declares) : Gathers good pos := by
  obtain ⟨T, v, hv⟩ := h
  exact ⟨T, v, fun a ha => ⟨(hv a ha).1, trivial⟩⟩

/-- **Terminating gathering implies gathering**. -/
theorem terminatingGathers_imp_gathers {k : ℕ} {good : Finset (Fin k)}
    {pos : ℕ → Fin k → V} (h : TerminatingGathers good pos) : Gathers good pos := by
  obtain ⟨v, ⟨t₀, ht⟩⟩ := h
  exact ⟨t₀, v, fun a ha => ⟨ht t₀ le_rfl a ha, trivial⟩⟩

/-- **Terminating gathering with detection implies terminating gathering**. -/
theorem terminatingGathersWithDetection_imp_terminatingGathers {k : ℕ}
    {good : Finset (Fin k)} {pos : ℕ → Fin k → V} {declares : ℕ → Fin k → Prop}
    (h : TerminatingGathersWithDetection good pos declares) :
    TerminatingGathers good pos := by
  obtain ⟨T, v, hstay, -⟩ := h
  exact ⟨v, T, fun t ht a ha => hstay t ht a ha⟩

/-- **Terminating gathering with detection implies gathering with detection**. -/
theorem terminatingGathersWithDetection_imp_gathersWithDetection {k : ℕ}
    {good : Finset (Fin k)} {pos : ℕ → Fin k → V} {declares : ℕ → Fin k → Prop}
    (h : TerminatingGathersWithDetection good pos declares) :
    GathersWithDetection good pos declares := by
  obtain ⟨T, v, hstay, hdecl⟩ := h
  exact ⟨T, v, fun a ha => ⟨hstay T le_rfl a ha, hdecl a ha⟩⟩

/-- **Terminating gathering with detection implies gathering**, the composition
of the two inclusions above. -/
theorem terminatingGathersWithDetection_imp_gathers {k : ℕ}
    {good : Finset (Fin k)} {pos : ℕ → Fin k → V} {declares : ℕ → Fin k → Prop}
    (h : TerminatingGathersWithDetection good pos declares) : Gathers good pos := by
  apply gathersWithDetection_imp_gathers
  exact terminatingGathersWithDetection_imp_gathersWithDetection h

/-! ## Sanity: the goals can be met

The **trivial instance**: a graph with a single node, and all the agents on it. -/

/-- The trivial instance of the family: one node, and every agent on it. -/
def trivialPos (k : ℕ) : ℕ → Fin k → Fin 1 := fun _ _ => 0

/-- The trivial instance meets the goal of gathering. -/
theorem trivial_gathers (k : ℕ) : Gathers (Finset.univ : Finset (Fin k)) (trivialPos k) := by
  refine ⟨0, 0, ?_⟩
  intro a ha
  exact ⟨rfl, trivial⟩

/-- The trivial instance meets the goal of gathering with detection. -/
theorem trivial_gathersWithDetection (k : ℕ) :
    GathersWithDetection (Finset.univ : Finset (Fin k)) (trivialPos k) (fun _ _ => True) := by
  refine ⟨0, 0, ?_⟩
  intro a ha
  exact ⟨rfl, trivial⟩

/-- The trivial instance meets the goal of terminating gathering. -/
theorem trivial_terminatingGathers (k : ℕ) :
    TerminatingGathers (Finset.univ : Finset (Fin k)) (trivialPos k) := by
  refine ⟨0, 0, ?_⟩
  intro t ht a ha
  rfl

/-- The trivial instance meets the goal of terminating gathering with detection. -/
theorem trivial_terminatingGathersWithDetection (k : ℕ) :
    TerminatingGathersWithDetection (Finset.univ : Finset (Fin k)) (trivialPos k)
      (fun _ _ => True) := by
  refine ⟨0, 0, ?_, ?_⟩
  · intro t ht a ha
    rfl
  · intro a ha
    trivial

/-- The goal is met in the Look–Compute–Move engine itself: the two robots of the
toy execution of `MobilityMatters/Common/Round.lean` walk together on the line,
so they are on the same node in every round. -/
theorem lineExec_gathers :
    Gathers (V := ℕ) (Finset.univ : Finset (Fin 2)) (positions lineAlg lineExec) := by
  refine ⟨0, 0, ?_⟩
  intro a ha
  exact ⟨rfl, trivial⟩

/-- The **time** measure is `0` on the trivial instance: the agents have already
met in the first round. -/
theorem trivial_gatherTime (k : ℕ) :
    GatherTime (Finset.univ : Finset (Fin k)) (trivialPos k) (trivial_gathers k) = 0 :=
  (Measures.firstTime_eq_zero_iff (P := GatheredIn (Finset.univ : Finset (Fin k)))
    (c := trivialPos k) (h := gathers_iff_exists.mp (trivial_gathers k))).2
    ⟨0, fun a ha => rfl⟩

/-! ## Sanity: the goals are not trivial

Two agents that stand on two different nodes and never move: the symmetric
starting configuration, which no algorithm can gather ([Dieudonne2016Anonymous],
§1: the agents of a symmetric configuration always see the same thing, and keep
their distance). -/

/-- Two agents standing on two different nodes and never moving. -/
def stuckPos : ℕ → Fin 2 → Fin 2 := fun _ a => a

/-- The agent `a` of the symmetric configuration stands on the node `a`. -/
theorem stuckPos_eq (t : ℕ) (a : Fin 2) : stuckPos t a = a := rfl

/-- The two nodes of a two-node graph are different. -/
theorem zero_ne_one_of_Fin2 : ¬ ((0 : Fin 2) = (1 : Fin 2)) := by
  intro h
  have hval := congrArg Fin.val h
  simp at hval

/-- The two agents of the symmetric configuration never meet, so the goal of
gathering is not met. -/
theorem not_gathers_of_stuck : ¬ Gathers (Finset.univ : Finset (Fin 2)) stuckPos := by
  rintro ⟨T, v, h⟩
  have h0 := (h 0 (Finset.mem_univ 0)).1
  have h1 := (h 1 (Finset.mem_univ 1)).1
  have hne : (0 : Fin 2) = (1 : Fin 2) := by
    have hne' : stuckPos T 0 = stuckPos T 1 := h0.trans h1.symm
    rw [stuckPos_eq, stuckPos_eq] at hne'
    exact hne'
  exact zero_ne_one_of_Fin2 hne

/-- The goal of gathering *with detection* is not met either. -/
theorem not_gathersWithDetection_of_stuck :
    ¬ GathersWithDetection (Finset.univ : Finset (Fin 2)) stuckPos (fun _ _ => True) := by
  rintro ⟨T, v, h⟩
  have h0 := (h 0 (Finset.mem_univ 0)).1
  have h1 := (h 1 (Finset.mem_univ 1)).1
  have hne : (0 : Fin 2) = (1 : Fin 2) := by
    have hne' : stuckPos T 0 = stuckPos T 1 := h0.trans h1.symm
    rw [stuckPos_eq, stuckPos_eq] at hne'
    exact hne'
  exact zero_ne_one_of_Fin2 hne

/-- The goal of terminating gathering is not met either. -/
theorem not_terminatingGathers_of_stuck :
    ¬ TerminatingGathers (Finset.univ : Finset (Fin 2)) stuckPos := by
  rintro ⟨v, ⟨t₀, ht⟩⟩
  have h0 := ht t₀ le_rfl 0 (Finset.mem_univ 0)
  have h1 := ht t₀ le_rfl 1 (Finset.mem_univ 1)
  have hne : (0 : Fin 2) = (1 : Fin 2) := by
    have hne' : stuckPos t₀ 0 = stuckPos t₀ 1 := h0.trans h1.symm
    rw [stuckPos_eq, stuckPos_eq] at hne'
    exact hne'
  exact zero_ne_one_of_Fin2 hne

/-- The goal of terminating gathering with detection is not met either. -/
theorem not_terminatingGathersWithDetection_of_stuck :
    ¬ TerminatingGathersWithDetection (Finset.univ : Finset (Fin 2)) stuckPos
      (fun _ _ => True) := by
  rintro ⟨T, v, hstay, -⟩
  have h0 := hstay T le_rfl 0 (Finset.mem_univ 0)
  have h1 := hstay T le_rfl 1 (Finset.mem_univ 1)
  have hne : (0 : Fin 2) = (1 : Fin 2) := by
    have hne' : stuckPos T 0 = stuckPos T 1 := h0.trans h1.symm
    rw [stuckPos_eq, stuckPos_eq] at hne'
    exact hne'
  exact zero_ne_one_of_Fin2 hne

/-- The agents meet in round `0` and never again, and never declare anything: the
agents meet, but they do not know that they have met.  This is the situation of
the second universal algorithm of [Dieudonne2016Anonymous], §1: it gathers the
agents "although they cannot tell if gathering is over". -/
def meetOncePos : ℕ → Fin 2 → Fin 2 := fun t a => if t = 0 then 0 else a

/-- The first agent of this run is always on the node `0`. -/
theorem meetOncePos_zero (t : ℕ) : meetOncePos t 0 = 0 := by
  simp [meetOncePos]

/-- The second agent of this run is on the node `1` as soon as the round is not
the first one. -/
theorem meetOncePos_one {t : ℕ} (ht : t ≠ 0) : meetOncePos t 1 = 1 := by
  simp [meetOncePos, ht]

/-- The agents of this run do meet. -/
theorem meetOnce_gathers : Gathers (Finset.univ : Finset (Fin 2)) meetOncePos := by
  refine ⟨0, 0, ?_⟩
  intro a ha
  exact ⟨by simp [meetOncePos], trivial⟩

/-- ... but they do not know it, so the goal of gathering *with detection* is not
met: **gathering is strictly weaker than gathering with detection**. -/
theorem meetOnce_not_gathersWithDetection :
    ¬ GathersWithDetection (Finset.univ : Finset (Fin 2)) meetOncePos (fun _ _ => False) := by
  rintro ⟨T, v, h⟩
  exact (h 0 (Finset.mem_univ 0)).2

/-- ... and they do not stay together, so the goal of terminating gathering is not
met either. -/
theorem meetOnce_not_terminatingGathers :
    ¬ TerminatingGathers (Finset.univ : Finset (Fin 2)) meetOncePos := by
  rintro ⟨v, ⟨t₀, ht⟩⟩
  have h0 := ht (t₀ + 1) (Nat.le_succ t₀) 0 (Finset.mem_univ 0)
  have h1 := ht (t₀ + 1) (Nat.le_succ t₀) 1 (Finset.mem_univ 1)
  have hne : (0 : Fin 2) = (1 : Fin 2) := by
    have hne' : meetOncePos (t₀ + 1) 0 = meetOncePos (t₀ + 1) 1 := h0.trans h1.symm
    rw [meetOncePos_zero, meetOncePos_one (by omega)] at hne'
    exact hne'
  exact zero_ne_one_of_Fin2 hne

/-- The agents meet in round `3` and never again: the **time** measure is not
always `0`. -/
def meetAt3Pos : ℕ → Fin 2 → Fin 2 := fun t a => if t = 3 then 0 else a

/-- The first agent of this run is always on the node `0`. -/
theorem meetAt3Pos_zero (t : ℕ) : meetAt3Pos t 0 = 0 := by
  simp [meetAt3Pos]

/-- The second agent of this run is on the node `1` in every round but the third. -/
theorem meetAt3Pos_one {t : ℕ} (ht : t ≠ 3) : meetAt3Pos t 1 = 1 := by
  simp [meetAt3Pos, ht]

/-- The agents of this run do meet, in round `3`. -/
theorem meetAt3_gathers : Gathers (Finset.univ : Finset (Fin 2)) meetAt3Pos := by
  refine ⟨3, 0, ?_⟩
  intro a ha
  exact ⟨by simp [meetAt3Pos], trivial⟩

/-- The **time** measure of this run is `3`: the round in which the agents first
meet. -/
theorem meetAt3_gatherTime :
    GatherTime (Finset.univ : Finset (Fin 2)) meetAt3Pos (meetAt3_gathers) = 3 := by
  unfold GatherTime Measures.firstTime
  apply (Nat.find_eq_iff (m := 3) _).2
  constructor
  · exact ⟨0, by simp [meetAt3Pos]⟩
  · intro n hn
    rintro ⟨v, hv⟩
    have h0 := hv 0 (Finset.mem_univ 0)
    have h1 := hv 1 (Finset.mem_univ 1)
    have hne : (0 : Fin 2) = (1 : Fin 2) := by
      have hne' : meetAt3Pos n 0 = meetAt3Pos n 1 := h0.trans h1.symm
      rw [meetAt3Pos_zero, meetAt3Pos_one (by omega)] at hne'
      exact hne'
    exact zero_ne_one_of_Fin2 hne

end MobilityMatters.Survey.GatheringGraphs
