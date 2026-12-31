module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Round
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Matter.Amoebots
public import MobilityMatters.Matter.LCM
public import MobilityMatters.Problems.Other
public import MobilityMatters.Specs.Matter
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/LeaderElectionAmoebots/Models.lean`.
-/

/-!
# Leader election in programmable matter: the goal of the family, its measures and its
# defaults

The survey's family `leader-election-amoebots` ("Leader election in programmable
matter", model `programmable-matter`) asks for **leader election among particles**:

> A connected **configuration** (the set of nodes occupied by particles) of `n`
> anonymous particles (initially contracted) must reach a state in which exactly one
> particle is the leader and all others know they are not.

The particles live on the **triangular lattice** (`Matter.Node`, `Matter.lattice` in
`MobilityMatters/Matter/Amoebots.lean`); a particle occupies one node when it is
**contracted** and two neighbouring nodes when it is **expanded**
(`Matter.Amp`, in `MobilityMatters/Matter/LCM.lean`).  The family was posed with
[Derakhshandeh2015Leader] (§2) at DNA 21 (2015), and it is the first task of
programmable matter, because most shape-formation algorithms need a leader first.

This file gives the family its **goal**, its **measures** and its **defaults**, once.
It is built on

* `MobilityMatters.Common.Goals`, the temporal vocabulary shared by every model
  (`EventuallyForever`, `FirstTime`, `Terminating`);
* `MobilityMatters.Common.Round`, the Look–Compute–Move engine, whose executions are
  the runs the goal is read on;
* the **specification** of the family, `Specs.ElectsParticleLeader`
  (`MobilityMatters/Specs/Matter.lean`, tagged `-- problem: leader-election-amoebots`),
  which is **reused** rather than restated.

## The model

* the **particles** are anonymous, with **constant memory** and local communication
  (they read and write the memory of their neighbours), and they run one and the same
  program;
* a **configuration** is the set of nodes the particles occupy; it is **connected**,
  and it may have **holes** (empty regions enclosed by particles);
* the particles may **move** by expanding and contracting (the `movement` axis of the
  family) or be **stationary** (they only change state);
* an **adversary** (the `scheduler` axis) decides when each particle is **activated**:
  one activation is one step of a particle, and a **round** is a stretch of time in
  which every particle is activated at least once;
* the particles may agree on a **common chirality** (the sense of *clockwise*), on a
  **common direction**, or on nothing at all (the `orientation` axis);
* the **leader** is the one particle that ends in state *leader*; every other particle
  ends knowing that it is not the leader.

## The goal, once

The family has one goal in three readings; the readings differ in how many leaders
they ask for, and the variants that ask for more than one use the weaker reading.

| reading | the survey's words | the Lean definition | the variants that use it |
|---|---|---|---|
| the goal of the family | "exactly one particle is the leader and all others know they are not" | `Goal` (the specification `Specs.ElectsParticleLeader`) | `deterministic-chirality`, `randomized-chirality`, `deterministic-none`, `chirality-no-holes`, `stationary-direction`, `asynchronous`, `oblivious-direction`, `sequential-stationary`, `self-stabilising` |
| at most `k` leaders | "Up to six leaders may be elected" ([Bazzi2019Stationary]) | `GoalAtMost k` | `stationary-chirality` (`k = 6`) |
| the **SILBOT** goal | "exactly one, two, or three mutually adjacent particles that are LEADER and all particles are either LEADER or NON-LEADER" ([DAngelo2020Silent], Definition 1) | `GoalSilbotLeaders` | `silbot`, `silbot-holes` |

The goal of the family is the **specification** of the family, and it is reused, not
restated.  The readings are ordered: the SILBOT goal implies that the leaders are
at most three, and `Goal` (a unique leader) implies the reading "at most `k` leaders"
for every `k ≥ 1`.

## The measures

The survey records **two** measures for this family
(`data/problems/leader-election-amoebots.json`, §measures):

* the **time**: "asynchronous rounds" -- `ElectionTime`, the first round from which
  the election holds with the **same** leader;
* the **moves**: "total expansions and contractions (work)" -- `MovesIn` and
  `MovesTotal`.  A particle that changes its **shape** performs one move -- an
  **expansion** when it becomes expanded, a **contraction** when it becomes contracted
  -- and a particle that keeps its shape performs none.  This is exact when a particle
  performs at most one action between two rounds, which is the case under the
  *sequential* scheduler (one activation per round) and, under the *strong* scheduler,
  when every particle is activated at most once per round; under the *weak* scheduler
  a particle may expand and contract within one round, and the count then misses the
  two moves.

The parameters `L_out` (the length of the outer boundary), `L_max` (the length of the
longest boundary) and `D` (the diameter of the configuration) are **not** measures of
the family but **parameters of the instances**; `diameter` below computes the `D`.

## The defaults of the family

The survey marks the variant `deterministic-chirality` as the **standard** one
(`"standard": true` in `data/problems/leader-election-amoebots.json`): constant
memory, a strong scheduler, a common chirality, particles that may move, and a system
that may disconnect temporarily.  The two axes that this variant does not record take
the **level-0** value of the axis: `algorithm = deterministic` and `shape = holes`.

The **ignored axes** of the family are the survey's `ignore_axes` for
`data/problems/leader-election-amoebots.json`: the list is **empty**, the family
records every axis of the model in at least one variant.

## The variants, their assumptions, and their Lean components

The second column is what the survey's data records for the variant; the axes it does
not mention take the level-0 value of the axis.  The last column gives, for every
axis, the Lean component that realises the value: an existing definition of `Matter`,
`Problems` or `Specs`, or **PENDING** with the layer file it will come from.

| variant | assumptions recorded by the survey | goal | Lean components |
|---|---|---|---|
| `deterministic-chirality` (**standard**) | connectivity=may-disconnect; memory=constant; movement=moving; orientation=chirality; scheduler=strong | `GoalDeterministicChirality` | connectivity=may-disconnect→`Matter.ConnectedAtEnds`; memory=constant→`Matter.ConstantMemoryRule`; movement=moving→`Problems.Moving`; orientation=chirality→`Matter.CommonChirality`; scheduler=strong→`Matter.StrongScheduler`; the axes it does not record: algorithm→`Matter.DeterministicRule` (level 0), shape→`Matter.ConnectedShape` (level 0); the **model** → **PENDING** `MobilityMatters/Survey/LeaderElectionAmoebots/DeterministicChirality.lean` |
| `randomized-chirality` | algorithm=randomized; memory=constant; movement=moving; orientation=chirality; scheduler=strong | `GoalRandomizedChirality` | algorithm=randomized→`Matter.RandomizedRule`; the rest as in `deterministic-chirality` (with shape→`Matter.ConnectedShape`); the **model** → **PENDING** `MobilityMatters/Survey/LeaderElectionAmoebots/RandomizedChirality.lean` |
| `deterministic-none` | memory=constant; movement=moving; scheduler=strong | `GoalDeterministicNone` | memory=constant→`Matter.ConstantMemoryRule`; movement=moving→`Problems.Moving`; scheduler=strong→`Matter.StrongScheduler`; the axes it does not record: algorithm→`Matter.DeterministicRule` (level 0), orientation→`Matter.NoOrientation` (level 0), shape→`Matter.ConnectedShape` (level 0), connectivity→`Matter.StaysConnected` (level 0); the **model** → **PENDING** `MobilityMatters/Survey/LeaderElectionAmoebots/DeterministicNone.lean` |
| `silbot` | memory=oblivious; movement=moving; scheduler=weak; shape=simply-connected | `GoalSilbot` | memory=oblivious→`Matter.ObliviousRule`; movement=moving→`Problems.Moving`; scheduler=weak→`Matter.WeakScheduler`; shape=simply-connected→`Matter.SimplyConnectedShape`; the axes it does not record: algorithm→`Matter.DeterministicRule` (level 0), orientation→`Matter.NoOrientation` (level 0), connectivity→`Matter.StaysConnected` (level 0); the **model** → **PENDING** `MobilityMatters/Survey/LeaderElectionAmoebots/Silbot.lean` |
| `silbot-holes` | memory=oblivious; movement=moving; scheduler=weak | `GoalSilbotHoles` | memory=oblivious→`Matter.ObliviousRule`; movement=moving→`Problems.Moving`; scheduler=weak→`Matter.WeakScheduler`; the axes it does not record: algorithm→`Matter.DeterministicRule` (level 0), orientation→`Matter.NoOrientation` (level 0), shape→`Matter.ConnectedShape` (level 0), connectivity→`Matter.StaysConnected` (level 0); the **model** → **PENDING** `MobilityMatters/Survey/LeaderElectionAmoebots/SilbotHoles.lean` |
| `chirality-no-holes` | memory=constant; movement=stationary; orientation=chirality; scheduler=strong; shape=simply-connected | `GoalChiralityNoHoles` | memory=constant→`Matter.ConstantMemoryRule`; movement=stationary→`Problems.Stationary`; orientation=chirality→`Matter.CommonChirality`; scheduler=strong→`Matter.StrongScheduler`; shape=simply-connected→`Matter.SimplyConnectedShape`; the axes it does not record: algorithm→`Matter.DeterministicRule` (level 0), connectivity→`Matter.StaysConnected` (level 0); the **model** → **PENDING** `MobilityMatters/Survey/LeaderElectionAmoebots/ChiralityNoHoles.lean` |
| `stationary-chirality` | memory=constant; movement=stationary; orientation=chirality; scheduler=weak | `GoalStationaryChirality` | memory=constant→`Matter.ConstantMemoryRule`; movement=stationary→`Problems.Stationary`; orientation=chirality→`Matter.CommonChirality`; scheduler=weak→`Matter.WeakScheduler`; the axes it does not record: algorithm→`Matter.DeterministicRule` (level 0), shape→`Matter.ConnectedShape` (level 0), connectivity→`Matter.StaysConnected` (level 0); the **model** → **PENDING** `MobilityMatters/Survey/LeaderElectionAmoebots/StationaryChirality.lean` |
| `stationary-direction` | memory=constant; movement=stationary; orientation=direction; scheduler=strong | `GoalStationaryDirection` | memory=constant→`Matter.ConstantMemoryRule`; movement=stationary→`Problems.Stationary`; orientation=direction→`Matter.CommonDirection`; scheduler=strong→`Matter.StrongScheduler`; the axes it does not record: algorithm→`Matter.DeterministicRule` (level 0), shape→`Matter.ConnectedShape` (level 0), connectivity→`Matter.StaysConnected` (level 0); the **model** → **PENDING** `MobilityMatters/Survey/LeaderElectionAmoebots/StationaryDirection.lean` |
| `asynchronous` | memory=constant; movement=stationary; scheduler=weak; shape=simply-connected | `GoalAsynchronous` | memory=constant→`Matter.ConstantMemoryRule`; movement=stationary→`Problems.Stationary`; scheduler=weak→`Matter.WeakScheduler`; shape=simply-connected→`Matter.SimplyConnectedShape`; the axes it does not record: algorithm→`Matter.DeterministicRule` (level 0), orientation→`Matter.NoOrientation` (level 0), connectivity→`Matter.StaysConnected` (level 0); the **model** → **PENDING** `MobilityMatters/Survey/LeaderElectionAmoebots/Asynchronous.lean` |
| `oblivious-direction` | memory=oblivious; movement=moving; orientation=full; scheduler=sequential | `GoalObliviousDirection` | memory=oblivious→`Matter.ObliviousRule`; movement=moving→`Problems.Moving`; orientation=full→`Matter.FullOrientation`; scheduler=sequential→`Matter.SequentialScheduler`; the axes it does not record: algorithm→`Matter.DeterministicRule` (level 0), shape→`Matter.ConnectedShape` (level 0), connectivity→`Matter.StaysConnected` (level 0); the **model** → **PENDING** `MobilityMatters/Survey/LeaderElectionAmoebots/ObliviousDirection.lean` |
| `sequential-stationary` | memory=constant; movement=stationary; scheduler=sequential; shape=simply-connected | `GoalSequentialStationary` | memory=constant→`Matter.ConstantMemoryRule`; movement=stationary→`Problems.Stationary`; scheduler=sequential→`Matter.SequentialScheduler`; shape=simply-connected→`Matter.SimplyConnectedShape`; the axes it does not record: algorithm→`Matter.DeterministicRule` (level 0), orientation→`Matter.NoOrientation` (level 0), connectivity→`Matter.StaysConnected` (level 0); the **model** → **PENDING** `MobilityMatters/Survey/LeaderElectionAmoebots/SequentialStationary.lean` |
| `self-stabilising` | memory=constant; movement=stationary; scheduler=strong; shape=simply-connected | `GoalSelfStabilising` | memory=constant→`Matter.ConstantMemoryRule`; movement=stationary→`Problems.Stationary`; scheduler=strong→`Matter.StrongScheduler`; shape=simply-connected→`Matter.SimplyConnectedShape`; the axes it does not record: algorithm→`Matter.DeterministicRule` (level 0), orientation→`Matter.NoOrientation` (level 0), connectivity→`Matter.StaysConnected` (level 0); the **model** → **PENDING** `MobilityMatters/Survey/LeaderElectionAmoebots/SelfStabilising.lean` |

**PENDING** -- the parts that do not exist yet:

* the **model** of each variant, `model_<variant> : MobilityMatters.Formalization.Model`,
  in `MobilityMatters/Survey/LeaderElectionAmoebots/<Variant>.lean` (layer 2): the
  obligations of the family (`Claims.leader_election_amoebots`) are statements over
  such a model;
* the **assembler** of the model *programmable matter*,
  `assemble : <axis values> → Formalization.Model`, in
  `MobilityMatters/Assemble/Matter.lean` (the only assemblers that exist are
  `MobilityMatters/Assemble/GraphRobots.lean` and
  `MobilityMatters/Assemble/Search.lean`);
* the **rounds of the amoebot model**: the survey's round is "an interval of time in
  which every particle is activated at least once", and the relation between those
  rounds and the rounds of the Look–Compute–Move engine is the business of the
  domain layer (`MobilityMatters/Matter/LCM.lean`);
* the **randomized engine**: the coins of the particles and the probability semantics
  of the guarantees of [Derakhshandeh2015Leader] and [Daymude2017Improved] ("with
  probability 1 or in expectation"), in `MobilityMatters/Common/Round.lean`;
* the **boundaries** of a configuration -- the **outer boundary** of length `L_out`,
  the boundary of a **hole**, and the longest boundary `L_max` -- in
  `MobilityMatters/Matter/Amoebots.lean`;
* the **self-stabilising** requirement of the variant `self-stabilising` ("any initial
  memory") and the **explicit termination** of the variant `stationary-direction`:
  both are **preconditions** of the results of the family, not axis values of it.

## What is proved here

* the goal of the family **is** the specification of the family (`goal_iff_spec`), and
  it is the temporal goal of `Common.Goals` -- the election holds for ever with the
  same leader (`goal_iff_goalForever`);
* the readings are ordered: a unique leader gives at most `k` leaders for every
  `k ≥ 1` (`goal_imp_goalAtMost`), and the SILBOT goal gives at most three leaders
  (`goalSilbot_imp_goalAtMost`);
* the goal on an **execution** of the Look–Compute–Move engine: `amoebaRun` and
  `ExecutionGoal` read the belief of the particles off the internal state of the
  amoebot system, and `executionGoal_of_flag` shows that an execution whose particles
  carry the leader flag elects a leader;
* the **measures**: the election time is the first round from which the election holds
  with a fixed leader (`electionTime_spec`, `electionTime_min`,
  `electionTime_le_iff`), and the moves of a **stationary** run are none
  (`movesTotal_eq_zero_of_stationary`), which is the sense in which the survey
  records the measure `moves` as *tight* with the value "no moves" for the stationary
  variants;
* the **defaults** agree with the survey: the standard assumptions contain the
  assumptions the survey records for the standard variant `deterministic-chirality`
  (`standardAssumptions_agrees`), and no assumption of the family records one of the
  axes the family ignores (`defaults_no_ignored_axis`, `ignoredAxes_empty`);
* **sanity**: each goal of each variant is met on a **trivial instance** -- a single
  particle, which is the leader from the first round on (`trivial_electsLeader`,
  `trivial_goalAtMost` and the twelve lemmas that follow them) -- and **none** of them
  is met by every run: a run in which every particle claims the leadership fails
  (`not_goal_allLeader`), a run in which no particle claims it fails
  (`not_goal_noLeader`), and the readings that allow several leaders fail when there
  are too many of them (`not_goalSilbot_fourLeaders`,
  `not_goalStationaryChirality_sevenLeaders`);
* the **symmetry obstruction** (`not_goal_of_agreeing`): if all the particles believe
  the same thing, they all claim the leadership at once, and so the goal cannot hold.
  This is the argument of the survey's second idea for the family: "Each particle sees
  the same picture: two neighbours, one to its left and one to its right.  They start
  in the same state, so in their first activation they compute the same thing and
  write the same thing.  After that activation they are again in identical states with
  identical views, and so on for ever.  Whatever a deterministic algorithm does,
  either all three become leader or none does" ([Chalopin2026Stationary]).

[Derakhshandeh2014Amoebot]: https://doi.org/10.1145/2612669.2612712
[Derakhshandeh2015Leader]: https://arxiv.org/abs/1503.07991
[Daymude2017Improved]: https://arxiv.org/abs/1701.03616
[Emek2019Deterministic]: https://arxiv.org/abs/1905.00580
[DAngelo2020Silent]: https://doi.org/10.1109/ACCESS.2020.3038174
[Dufoulon2021Efficient]: https://arxiv.org/abs/2106.01108
[Bazzi2019Stationary]: https://doi.org/10.1007/978-3-030-34992-9_3
[Gastineau2019Leader]: https://arxiv.org/abs/1807.10461
[Briones2023Asynchronous]: https://arxiv.org/abs/2205.15412
[Chalopin2025SelfStab]: https://arxiv.org/abs/2408.08775
[Chalopin2026Stationary]: https://arxiv.org/abs/2402.10582
[Chalopin2026Holes]: https://arxiv.org/abs/2507.20201
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots

open Classical
open MobilityMatters.Common (System Algorithm Execution)
open MobilityMatters.Goals
open MobilityMatters.Specs
open MobilityMatters.Formalization (Assumptions)

variable {ι : Type*}

/-! ## The run of a leader election -/

/-- A **run of a leader election** among the particles of a configuration.

* `leader t p` says that in the round `t` the particle `p` believes that it is the
  leader -- the survey's requirement is that "the one particle that ends in state
  leader" and that "every other particle ends knowing that it is not the leader";
* `shape t p` is the **shape** of the particle `p` in the round `t`: it occupies one
  node when it is **contracted** and two neighbouring nodes when it is **expanded**
  ([Derakhshandeh2014Amoebot], §2). -/
structure ElectionRun (ι : Type*) where
  /-- the belief of the particles, round by round -/
  leader : ℕ → ι → Prop
  /-- the shape of the particles, round by round -/
  shape : ℕ → ι → Matter.Amp

/-- The **configuration** of a run: the nodes the particles occupy, round by round.
The survey's *configuration* is "the set of nodes occupied by the particles". -/
def ElectionRun.occupied {ι : Type*} (r : ElectionRun ι) (t : ℕ) : Set Matter.Node :=
  {x | ∃ p, x ∈ (r.shape t p).occupied}

/-! ## The goal of the family, once -/

/-- **Leader election** among the particles: from some round on, exactly one particle
-- the **same** one -- is the leader, and every other particle knows that it is not.

This is the **specification** of the family, `MobilityMatters.Specs.ElectsParticleLeader`
(`MobilityMatters/Specs/Matter.lean`, tagged `-- problem: leader-election-amoebots`),
which is *reused* here and not restated. -/
def Goal {ι : Type*} (r : ElectionRun ι) : Prop :=
  ElectsParticleLeader r.leader

/-- The goal of the family **is** the specification of the family. -/
theorem goal_iff_spec {ι : Type*} (r : ElectionRun ι) :
    Goal r ↔ ElectsParticleLeader r.leader := Iff.rfl

/-- The goal of the family, read in the temporal vocabulary of `Common.Goals`: from
some round on, exactly one particle -- the same one -- is the leader, and every other
particle knows that it is not. -/
def GoalForever {ι : Type*} (r : ElectionRun ι) : Prop :=
  ∃ p, EventuallyForever (fun t => t) (fun t => ∀ q, r.leader t q ↔ q = p)

/-- The goal of the family **is** the election holding for ever with the same
leader. -/
theorem goal_iff_goalForever {ι : Type*} (r : ElectionRun ι) :
    Goal r ↔ GoalForever r := by
  constructor
  · rintro ⟨T, p, h⟩
    exact ⟨p, ⟨T, fun t ht => h t ht⟩⟩
  · rintro ⟨p, ⟨T, h⟩⟩
    exact ⟨T, p, fun t ht => h t ht⟩

/-- The goal holds from some round on, with a **fixed** leader. -/
theorem goal_stable {ι : Type*} {r : ElectionRun ι} (h : Goal r) :
    ∃ T p, ∀ t ≥ T, ∀ q, r.leader t q ↔ q = p := h

/-! ## The reading "at most `k` leaders" -/

/-- **At most `k` leaders**: from some round on, the particles that believe they are
the leader are exactly the particles of a set of at most `k` of them, and there is at
least one.  Every other particle knows that it is not the leader.

This is the reading of the variants that cannot promise a **unique** leader: the
stationary particles with a common chirality elect **up to six** leaders
([Bazzi2019Stationary]), and the SILBOT particles elect **up to three**
([DAngelo2020Silent], Definition 1). -/
def GoalAtMost (k : ℕ) {ι : Type*} (r : ElectionRun ι) : Prop :=
  ∃ T, ∀ t ≥ T, ∃ (L : Finset ι), 0 < L.card ∧ L.card ≤ k ∧
    (∀ p, r.leader t p ↔ p ∈ L)

/-- A **unique** leader is a leader, and there is at most one of it: the goal of the
family implies the reading "at most `k` leaders" for every `k ≥ 1`. -/
theorem goal_imp_goalAtMost {ι : Type*} {r : ElectionRun ι} (h : Goal r) {k : ℕ}
    (hk : 1 ≤ k) : GoalAtMost k r := by
  obtain ⟨T, p, hT⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  refine ⟨{p}, Finset.card_pos.mpr ⟨p, Finset.mem_singleton_self p⟩, hk, ?_⟩
  intro q
  rw [Finset.mem_singleton]
  exact hT t ht q

/-! ## The reading of the SILBOT variants -/

/-- The **leaders are mutually adjacent**: two distinct particles that believe they
are the leader stand on neighbouring nodes of the triangular lattice.  This is the
condition of the SILBOT goal: "exactly one, two, or three mutually adjacent particles
that are LEADER" ([DAngelo2020Silent], Definition 1). -/
def LeadersAdjacent {ι : Type*} (r : ElectionRun ι) (t : ℕ) : Prop :=
  ∀ p q, p ≠ q → r.leader t p → r.leader t q →
    Matter.lattice.Adj (r.shape t p).head (r.shape t q).head

/-- The **SILBOT** goal: from some round on there are one, two or three mutually
adjacent **contracted** particles that are the leaders, every other particle is
**expanded** -- that is, it recognises itself as a NON-LEADER -- and the configuration
stays **connected** throughout.

This is the goal of the variants `silbot` and `silbot-holes` of the family
([DAngelo2020Silent], Definition 1 and Theorem 1: "Starting from a deeply simply
connected configuration, Algorithm LESC terminates after `O(n)` rounds"; Theorem 3 for
the variant with holes). -/
def GoalSilbotLeaders {ι : Type*} (r : ElectionRun ι) : Prop :=
  GoalAtMost 3 r ∧
    (∃ T, ∀ t ≥ T, LeadersAdjacent r t ∧
      (∀ p, r.leader t p → (r.shape t p).contracted) ∧
      (∀ p, ¬ r.leader t p → (r.shape t p).expanded)) ∧
    (∀ t, Matter.ConnectedShape (r.occupied t))

/-- The SILBOT goal gives at most three leaders. -/
theorem goalSilbot_imp_goalAtMost {ι : Type*} {r : ElectionRun ι}
    (h : GoalSilbotLeaders r) : GoalAtMost 3 r := h.1

/-! ## The irrevocable reading (hub task 272)

[Briones2023Asynchronous] (§4, p. 7) asks more than the goal of the family: "eventually a
single amoebot irreversibly declares itself the system's leader and no other amoebot ever
does so".  The goal of the family (`Goal`) admits transient false leaders before the
election stabilises; the irrevocable reading forbids them.  [Gastineau2019Leader]'s
Algorithm 1 also meets it: its states `L` and `N` are terminal (p. 7). -/

/-- **Irrevocable leader election** ([Briones2023Asynchronous], §4, p. 7): some particle
`a` is the leader from some round on, and **no** other particle is ever the leader, in
any round. -/
def GoalIrrevocable {ι : Type*} (r : ElectionRun ι) : Prop :=
  ∃ a T, (∀ t ≥ T, r.leader t a) ∧ ∀ t q, r.leader t q → q = a

/-- The irrevocable reading implies the goal of the family. -/
theorem goalIrrevocable_imp_goal {ι : Type*} {r : ElectionRun ι} (h : GoalIrrevocable r) :
    Goal r := by
  obtain ⟨a, T, hlead, honly⟩ := h
  refine ⟨T, a, fun t ht q => ⟨honly t q, ?_⟩⟩
  rintro rfl
  exact hlead t ht

/-! ## The initial configuration is contracted (hub task 272)

The family asks for "anonymous particles (initially contracted)"; [Briones2023Asynchronous]
(§4, p. 7) starts from "initially contracted amoebots" and [Gastineau2019Leader] (p. 4) from
particles that each occupy one vertex.  The engine admits expanded starts
(`MatterInstance.PhysicallyValid`, engine finding E3); the predicate below is the input the
family goal should read (`InitiallyContracted w.init` of a `MatterInstance` `w`).  It is
**not** yet read by `Assumptions/Goal/LeaderElectionAmoebots.lean` (whose `input` is `True`):
that change is family-wide and belongs to the engine follow-up. -/

/-- **Every particle starts contracted**: the initial shape of every particle has no tail. -/
def InitiallyContracted {n : ℕ} (init : Fin n → Matter.Amp) : Prop :=
  ∀ i, (init i).tail = none

/-- A start is contracted exactly when every particle is `Matter.Amp.contracted`. -/
theorem initiallyContracted_iff {n : ℕ} (init : Fin n → Matter.Amp) :
    InitiallyContracted init ↔ ∀ i, (init i).contracted := Iff.rfl

/-! ## Engine readings (hub task 272, pilot audit of the `matter` engine)

The generated models of the family run on the amoebot engine
(`MobilityMatters/Assemble/Matter/Amoebot`).  The pilot audit (hub task 272, coordinator
rulings of 20 Nov 2026) recorded these readings of the engine; they hold for every family on
it and are listed in the hub's engine findings.

* **E1, no communication.** `MatterProgram.toAlgorithm` (`Assemble/Matter/Amoebot/Base.lean`)
  passes `fun _ => none` as the neighbours' flags and drops the flags a particle writes; the
  view `AmpView` is occupancy only and the lights are `Unit` (`Matter/LCM.lean`).  The papers
  let particles read their neighbours (Gastineau p. 4, Briones p. 3).  Consequence, checked in
  the scratch file `ownscratch/lane3/t272/Sanity.lean` (`T272.rows_false`): no program solves
  the admitted start of two contracted particles at `(0,0)` and `(1,0)` in the stationary
  models `asynchronous` and `chirality-no-holes`, so their result rows are false over the
  generated models by E1 alone.
* **E2, orientations are not persistent.** `Adv := ι → LocalOrientation` is chosen anew every
  round (`Matter/LCM.lean`); the papers fix each particle's port labelling.
* **E3, expanded starts are admitted** (`MatterInstance.PhysicallyValid`); the family's start is
  contracted (`InitiallyContracted` above).
* **E4, the weak scheduler has no Lock.** `Weak.meaning.run = MatterAsync.holdsRun` admits every
  fair round schedule, synchronous rounds included, with no isolation of concurrent actions,
  which [Briones2023Asynchronous] Corollary 6 uses (§7, p. 15).  It is also fair, so on that
  point it admits fewer runs than Briones' unfair adversary.
* **E5, the time unit.** A `MatterEpoch` needs every particle activated once; this matches
  Gastineau's round (p. 5), not the canonical-model round of Briones (p. 4).
* **E6, one goal per family.** Every generated model reads
  `Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning`, whose `task` is
  `ExecutionGoal`, the goal of the family; the per-variant goals below (`Variant.goal`, e.g.
  `GoalAsynchronous`, `GoalStationaryChirality`) are the documented targets and are not yet
  read by a model. -/

/-! ## The goals of the variants, one definition each -/

/-- The goal of the variant `deterministic-chirality` -- the **standard** variant of
the family: a unique leader, elected deterministically, with a common chirality, by
particles that may move, in `O(L_out + D)` rounds ([Dufoulon2021Efficient]). -/
def GoalDeterministicChirality {ι : Type*} (r : ElectionRun ι) : Prop :=
  Goal r

/-- The goal of the variant `randomized-chirality`: a unique leader, elected by
randomised algorithms, in `O(L_max)` rounds in expectation ([Derakhshandeh2015Leader])
and in `O(n)` rounds with high probability ([Daymude2017Improved]). -/
def GoalRandomizedChirality {ι : Type*} (r : ElectionRun ι) : Prop :=
  Goal r

/-- The goal of the variant `deterministic-none`: a unique leader, elected
deterministically without any common orientation, with the particles allowed to move
([Emek2019Deterministic]). -/
def GoalDeterministicNone {ι : Type*} (r : ElectionRun ι) : Prop :=
  Goal r

/-- The goal of the variant `silbot`: one, two or three mutually adjacent leaders, in
`O(n)` rounds, from a hole-free configuration ([DAngelo2020Silent], Theorem 1). -/
def GoalSilbot {ι : Type*} (r : ElectionRun ι) : Prop :=
  GoalSilbotLeaders r

/-- The goal of the variant `silbot-holes`: the same, from a configuration that may
have holes ([DAngelo2020Silent], Theorem 3). -/
def GoalSilbotHoles {ι : Type*} (r : ElectionRun ι) : Prop :=
  GoalSilbotLeaders r

/-- The goal of the variant `chirality-no-holes`: a unique leader, elected by
stationary particles with a common chirality, from a hole-free configuration, in
`O(n)` rounds ([Gastineau2019Leader]). -/
def GoalChiralityNoHoles {ι : Type*} (r : ElectionRun ι) : Prop :=
  Goal r

/-- The goal of the variant `stationary-chirality`: **up to six** leaders, elected by
stationary particles with a common chirality ([Bazzi2019Stationary]). -/
def GoalStationaryChirality {ι : Type*} (r : ElectionRun ι) : Prop :=
  GoalAtMost 6 r

/-- The goal of the variant `stationary-direction`: a unique leader, elected by
stationary particles that agree on one lattice direction, with obstacles allowed
([Chalopin2026Stationary], Section 6).  The result of that paper has only *implicit*
termination; the *explicit* termination is what the survey records as impossible for
deterministic algorithms (their Theorem 1), and it is a **precondition** of the
obligation, not part of the goal. -/
def GoalStationaryDirection {ι : Type*} (r : ElectionRun ι) : Prop :=
  Goal r

/-- The goal of the variant `asynchronous`: a unique leader, elected **irrevocably**
by stationary particles with no common orientation under an unfair asynchronous adversary
([Briones2023Asynchronous], Corollary 6; the goal is stated in §4, p. 7: "eventually a
single amoebot irreversibly declares itself the system's leader and no other amoebot ever
does so").  It is the irrevocable reading `GoalIrrevocable` (hub task 272), which implies
the goal of the family. -/
def GoalAsynchronous {ι : Type*} (r : ElectionRun ι) : Prop :=
  GoalIrrevocable r

/-- The goal of the variant `oblivious-direction`: a unique leader, elected by
oblivious particles that agree on all the directions, in a self-stabilising way
([Chalopin2026Holes]). -/
def GoalObliviousDirection {ι : Type*} (r : ElectionRun ι) : Prop :=
  Goal r

/-- The goal of the variant `sequential-stationary`: a unique leader, elected by
stationary particles with no common orientation under an unfair sequential adversary
([Briones2023Asynchronous], Theorem 3). -/
def GoalSequentialStationary {ι : Type*} (r : ElectionRun ι) : Prop :=
  Goal r

/-- The goal of the variant `self-stabilising`: a unique leader, elected by stationary
particles with no common orientation, in a self-stabilising way -- from **any** initial
memory ([Chalopin2025SelfStab]).  The self-stabilising requirement is stronger than
the goal of the family and has no axis of its own; it is a **precondition** of the
obligation. -/
def GoalSelfStabilising {ι : Type*} (r : ElectionRun ι) : Prop :=
  Goal r

/-! ## The variants of the family -/

/-- The **variants** of the survey's family `leader-election-amoebots`
(`data/problems/leader-election-amoebots.json`). -/
inductive Variant where
  /-- "Deterministic, with chirality" -- the **standard** variant. -/
  | deterministicChirality : Variant
  /-- "Randomized, with chirality". -/
  | randomizedChirality : Variant
  /-- "Deterministic, no orientation". -/
  | deterministicNone : Variant
  /-- "Silent oblivious particles (SILBOT)". -/
  | silbot : Variant
  /-- "SILBOT with holes". -/
  | silbotHoles : Variant
  /-- "Stationary, chirality, no holes". -/
  | chiralityNoHoles : Variant
  /-- "Stationary, chirality, weak scheduler". -/
  | stationaryChirality : Variant
  /-- "Stationary, common direction, no chirality". -/
  | stationaryDirection : Variant
  /-- "Stationary, asynchronous, no orientation, no holes". -/
  | asynchronous : Variant
  /-- "Oblivious, common compass, holes allowed". -/
  | obliviousDirection : Variant
  /-- "Stationary, sequential, no orientation, no holes". -/
  | sequentialStationary : Variant
  /-- "Stationary, fair scheduler, no orientation, no holes". -/
  | selfStabilising : Variant
  deriving DecidableEq, Repr

/-- The **id** of a variant, as the survey's data records it. -/
def Variant.id : Variant → String
  | .deterministicChirality => "deterministic-chirality"
  | .randomizedChirality => "randomized-chirality"
  | .deterministicNone => "deterministic-none"
  | .silbot => "silbot"
  | .silbotHoles => "silbot-holes"
  | .chiralityNoHoles => "chirality-no-holes"
  | .stationaryChirality => "stationary-chirality"
  | .stationaryDirection => "stationary-direction"
  | .asynchronous => "asynchronous"
  | .obliviousDirection => "oblivious-direction"
  | .sequentialStationary => "sequential-stationary"
  | .selfStabilising => "self-stabilising"

/-- The **goal** of a variant of the family: one definition per goal variant. -/
def Variant.goal {ι : Type*} : Variant → ElectionRun ι → Prop
  | .deterministicChirality => GoalDeterministicChirality
  | .randomizedChirality => GoalRandomizedChirality
  | .deterministicNone => GoalDeterministicNone
  | .silbot => GoalSilbot
  | .silbotHoles => GoalSilbotHoles
  | .chiralityNoHoles => GoalChiralityNoHoles
  | .stationaryChirality => GoalStationaryChirality
  | .stationaryDirection => GoalStationaryDirection
  | .asynchronous => GoalAsynchronous
  | .obliviousDirection => GoalObliviousDirection
  | .sequentialStationary => GoalSequentialStationary
  | .selfStabilising => GoalSelfStabilising

/-- The **standard variant** of the family is `deterministic-chirality`. -/
def standardVariant : Variant := .deterministicChirality

/-- The **id** of the standard variant is the one the survey's data records. -/
theorem standardVariant_id : standardVariant.id = "deterministic-chirality" := rfl

/-- The goal of the standard variant is the goal of the family. -/
theorem standardVariant_goal {ι : Type*} (r : ElectionRun ι) :
    standardVariant.goal r ↔ Goal r := Iff.rfl

/-- The goal of the variant `silbot` is the SILBOT reading of the family. -/
theorem variantGoal_silbot_iff {ι : Type*} (r : ElectionRun ι) :
    Variant.silbot.goal r ↔ GoalSilbot r := Iff.rfl

/-- The goal of the variant `silbot-holes` is the SILBOT reading of the family. -/
theorem variantGoal_silbotHoles_iff {ι : Type*} (r : ElectionRun ι) :
    Variant.silbotHoles.goal r ↔ GoalSilbotHoles r := Iff.rfl

/-- The goal of the variant `stationary-chirality` is the reading "at most six
leaders". -/
theorem variantGoal_stationaryChirality_iff {ι : Type*} (r : ElectionRun ι) :
    Variant.stationaryChirality.goal r ↔ GoalStationaryChirality r := Iff.rfl

/-- The goal of the variant `asynchronous` is the irrevocable reading. -/
theorem variantGoal_asynchronous_iff {ι : Type*} (r : ElectionRun ι) :
    Variant.asynchronous.goal r ↔ GoalIrrevocable r := Iff.rfl

/-- The goal of every **other** variant of the family is the goal of the family: a
unique leader. -/
theorem variantGoal_of_other {ι : Type*} (r : ElectionRun ι) (v : Variant)
    (hv : v ≠ .silbot) (hv2 : v ≠ .silbotHoles) (hv3 : v ≠ .stationaryChirality)
    (hv4 : v ≠ .asynchronous) :
    v.goal r ↔ Goal r := by
  cases v <;> first | rfl | simp_all

/-- The goal of the variant `silbot` is the SILBOT reading of the family. -/
theorem goalSilbot_iff_silbotLeaders {ι : Type*} (r : ElectionRun ι) :
    GoalSilbot r ↔ GoalSilbotLeaders r := Iff.rfl

/-! ## The measures -/

/-- The **time** of the election: the first round from which the election holds with
the **same** leader.  This is the survey's `time` measure for the family: "asynchronous
rounds" (`data/problems/leader-election-amoebots.json`, §measures). -/
noncomputable abbrev ElectionTime {ι : Type*} (r : ElectionRun ι) (h : Goal r) : ℕ :=
  Measures.firstTime (P := fun T => ∃ p, ∀ t ≥ T, ∀ q, r.leader t q ↔ q = p)
    (c := fun t => t) (goal_stable h)

/-- From the election time on, the election holds, with the same leader in every
round. -/
theorem electionTime_spec {ι : Type*} {r : ElectionRun ι} {h : Goal r} :
    ∃ p, ∀ t ≥ ElectionTime r h, ∀ q, r.leader t q ↔ q = p :=
  Measures.firstTime_spec (P := fun T => ∃ p, ∀ t ≥ T, ∀ q, r.leader t q ↔ q = p)
    (c := fun t => t) (h := goal_stable h)

/-- The election time is no later than any round from which the election holds with a
fixed leader. -/
theorem electionTime_min {ι : Type*} {r : ElectionRun ι} {h : Goal r} {t : ℕ}
    (ht : ∃ p, ∀ t' ≥ t, ∀ q, r.leader t' q ↔ q = p) : ElectionTime r h ≤ t :=
  Measures.firstTime_le (P := fun T => ∃ p, ∀ t ≥ T, ∀ q, r.leader t q ↔ q = p)
    (c := fun t => t) (h := goal_stable h) ht

/-- The election time is the least round from which the election holds with a fixed
leader. -/
theorem electionTime_le_iff {ι : Type*} {r : ElectionRun ι} {h : Goal r} (t : ℕ) :
    ElectionTime r h ≤ t ↔
      ∃ s ≤ t, ∃ p, ∀ t' ≥ s, ∀ q, r.leader t' q ↔ q = p :=
  Measures.firstTime_le_iff (P := fun T => ∃ p, ∀ t ≥ T, ∀ q, r.leader t q ↔ q = p)
    (c := fun t => t) (h := goal_stable h) t

/-- The **moves** the particles perform between the rounds `t` and `t+1`: a particle
that changes its shape performs one move -- an **expansion** when it becomes
expanded, a **contraction** when it becomes contracted -- and a particle that keeps
its shape performs none.

This is the survey's `moves` measure: "total expansions and contractions (work)"
(`data/problems/leader-election-amoebots.json`, §measures). -/
noncomputable def MovesIn {ι : Type*} [Fintype ι] (r : ElectionRun ι) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun p => r.shape (t + 1) p ≠ r.shape t p).card

/-- The **total number of moves** the particles perform up to and including the round
`t`.  This is the measure the bounds of the family are written in: "no moves" for the
stationary variants, `O(n)` moves for the others. -/
noncomputable def MovesTotal {ι : Type*} [Fintype ι] (r : ElectionRun ι) (t : ℕ) : ℕ :=
  Finset.sum (Finset.range (t + 1)) (MovesIn r)

/-- A **stationary** run performs **no move**: the particles never change their
shape, so they never expand and never contract.  This is the sense in which the
survey records the measure `moves` as *tight* with the value "no moves" for the
stationary variants of the family (`chirality-no-holes`, `stationary-chirality`,
`stationary-direction`, `asynchronous`, `sequential-stationary`, `self-stabilising`).

The hypothesis is the **movement** assumption of the family, `Problems.Stationary`
(`MobilityMatters/Problems/Other.lean`, tagged
`-- atlas: leader-election-amoebots/movement/stationary`). -/
theorem movesTotal_eq_zero_of_stationary {ι : Type*} [Fintype ι] {r : ElectionRun ι}
    (h : Problems.Stationary r.shape) : MovesTotal r t = 0 := by
  have hzero : ∀ s, MovesIn r s = 0 := by
    intro s
    have hempty : (Finset.univ.filter fun p => r.shape (s + 1) p ≠ r.shape s p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _
      exact fun hne => hne ((h (s + 1) p).trans (h s p).symm)
    simp [MovesIn, hempty]
  have hsum : Finset.sum (Finset.range (t + 1)) (MovesIn r) = 0 :=
    Finset.sum_eq_zero (fun s _ => hzero s)
  simp [MovesTotal, hsum]

/-- The **diameter** `D` of a configuration of particles: the largest lattice distance
between two of the nodes it occupies.  This is the `D` of the survey's statement ("`D`
the diameter of the configuration") and the parameter in which the `O(L_out + D)`
bound of [Dufoulon2021Efficient] is written.  Their distance is measured *within* the
shape ("the length of the shortest path (within `S`) between two of its points"), so
the `D` of that paper is at least the one computed here. -/
noncomputable def diameter (nodes : Finset Matter.Node) : ℕ :=
  nodes.sup fun x => nodes.sup fun y => Matter.lattice.dist x y

/-- Every distance between two nodes of a configuration is at most its **diameter**. -/
theorem le_diameter {nodes : Finset Matter.Node} {x y : Matter.Node}
    (hx : x ∈ nodes) (hy : y ∈ nodes) : Matter.lattice.dist x y ≤ diameter nodes := by
  unfold diameter
  have hinner : Matter.lattice.dist x y ≤ nodes.sup (fun z => Matter.lattice.dist x z) :=
    Finset.le_sup (s := nodes) (f := fun z => Matter.lattice.dist x z) hy
  have houter : nodes.sup (fun w => Matter.lattice.dist x w)
      ≤ nodes.sup (fun z => nodes.sup (fun w => Matter.lattice.dist z w)) := by
    show (fun z => nodes.sup (fun w => Matter.lattice.dist z w)) x
      ≤ nodes.sup (fun z => nodes.sup (fun w => Matter.lattice.dist z w))
    exact Finset.le_sup (s := nodes)
      (f := fun z => nodes.sup (fun w => Matter.lattice.dist z w)) hx
  exact hinner.trans houter

/-! ## The defaults of the family -/

/-- The **axes the family ignores**: the survey's `ignore_axes` for
`data/problems/leader-election-amoebots.json` -- the **empty list**: the family
records every axis of the model *programmable matter* in at least one variant. -/
def ignoredAxes : List String := []

/-- The **defaults** of the family: the value of each axis that a variant of the
family does not record, at the level-0 value of the axis.

* `algorithm = deterministic`: no random choices;
* `shape = holes`: the configuration is connected, and it may have holes.

The other five axes of the model *programmable matter* (`orientation`, `scheduler`,
`memory`, `connectivity`) and the axis of the family itself (`movement`) are recorded
by at least one variant of the family. -/
def defaults : Assumptions :=
  [("algorithm", "deterministic"), ("shape", "holes")]

/-- The defaults of the family record **no** ignored axis: the family ignores no axis,
so the defaults are the values of the axes that a variant does not record. -/
theorem defaults_no_ignored_axis : ∀ p ∈ defaults, p.1 ∉ ignoredAxes := by
  simp [defaults, ignoredAxes]

/-- The family ignores **no** axis: the survey records no ignored axis for it. -/
theorem ignoredAxes_empty : ignoredAxes = [] := rfl

/-! ## The trivial instances -/

/-- The shape of the single particle of the **trivial instance**: contracted at the node
`(0,0)`. -/
def trivialShape : Matter.Amp := ⟨(0, 0), none⟩

/-- The **trivial instance** of the family: a single particle, contracted at the node
`(0,0)`, which believes from the first round on that it is the leader.  A
configuration of one particle is connected, so this is an instance of the family. -/
def trivialRun : ElectionRun (Fin 1) where
  leader := fun _ _ => True
  shape := fun _ _ => trivialShape

/-- The run in which **every** particle believes it is the leader: two leaders are
too many. -/
def allLeaderRun : ElectionRun (Fin 2) where
  leader := fun _ _ => True
  shape := fun _ _ => ⟨(0, 0), none⟩

/-- The run in which **no** particle believes it is the leader: the goal asks for a
leader, not only for the absence of two. -/
def noLeaderRun : ElectionRun (Fin 2) where
  leader := fun _ _ => False
  shape := fun _ _ => ⟨(0, 0), none⟩

/-- The run in which the first `k` particles believe they are the leader. -/
def someLeaderRun (k : ℕ) : ElectionRun (Fin (k + 1)) where
  leader := fun _ p => p.val < k
  shape := fun _ _ => ⟨(0, 0), none⟩

/-! ## Sanity: the goals can be met -/

/-- A single node of the lattice is a **connected** configuration. -/
theorem connected_single (x : Matter.Node) : Matter.ConnectedShape {x} := by
  have hne : Nonempty ({x} : Set Matter.Node) := ⟨⟨x, Set.mem_singleton_iff.mpr rfl⟩⟩
  refine SimpleGraph.Connected.mk (preconnected := ?_) (nonempty := hne)
  intro u v
  have huv : u = v := by
    have hu : u.1 = x := Set.mem_singleton_iff.mp u.2
    have hv : v.1 = x := Set.mem_singleton_iff.mp v.2
    exact Subtype.ext (hu.trans hv.symm)
  subst huv
  exact SimpleGraph.Reachable.refl u

/-- The **configuration** of the trivial instance: the single node `(0,0)`. -/
theorem trivialRun_occupied (t : ℕ) :
    (trivialRun : ElectionRun (Fin 1)).occupied t = {(0, 0)} := by
  ext x
  constructor
  · rintro ⟨p, hp⟩
    have hp0 : p = 0 := by
      apply Fin.ext
      exact Nat.lt_one_iff.mp p.isLt
    have hshape : (trivialRun : ElectionRun (Fin 1)).shape t p = trivialShape := by
      subst hp0
      rfl
    rw [hshape] at hp
    simp only [trivialShape, Matter.Amp.occupied, Finset.mem_singleton] at hp
    exact hp ▸ Set.mem_singleton_iff.mpr rfl
  · intro hx
    refine ⟨⟨0, by decide⟩, ?_⟩
    have hx' : x = (0, 0) := Set.mem_singleton_iff.mp hx
    subst hx'
    simp [trivialRun, trivialShape, Matter.Amp.occupied]

/-- **Leader election is satisfiable**: in the trivial instance the single particle is
the leader from the first round on, and there is no other particle. -/
theorem trivial_electsLeader : Goal trivialRun := by
  refine ⟨0, 0, fun t _ q => ?_⟩
  constructor
  · intro _
    apply Fin.ext
    exact Nat.lt_one_iff.mp q.isLt
  · intro _
    trivial

/-- **At most `k` leaders** is satisfiable on the trivial instance: the single
particle of the instance is the only leader. -/
theorem trivial_goalAtMost (k : ℕ) (hk : 1 ≤ k) : GoalAtMost k trivialRun := by
  refine ⟨0, fun t _ => ?_⟩
  refine ⟨{0}, Finset.card_pos.mpr ⟨0, Finset.mem_singleton_self 0⟩, hk, ?_⟩
  intro q
  constructor
  · intro _
    exact Finset.mem_singleton.mpr (by
      apply Fin.ext
      exact Nat.lt_one_iff.mp q.isLt)
  · intro _
    trivial

/-- The goal of the variant `deterministic-chirality` is satisfiable. -/
theorem trivial_goalDeterministicChirality : GoalDeterministicChirality trivialRun :=
  trivial_electsLeader

/-- The goal of the variant `randomized-chirality` is satisfiable. -/
theorem trivial_goalRandomizedChirality : GoalRandomizedChirality trivialRun :=
  trivial_electsLeader

/-- The goal of the variant `deterministic-none` is satisfiable. -/
theorem trivial_goalDeterministicNone : GoalDeterministicNone trivialRun :=
  trivial_electsLeader

/-- The goal of the variant `chirality-no-holes` is satisfiable. -/
theorem trivial_goalChiralityNoHoles : GoalChiralityNoHoles trivialRun :=
  trivial_electsLeader

/-- The goal of the variant `stationary-direction` is satisfiable. -/
theorem trivial_goalStationaryDirection : GoalStationaryDirection trivialRun :=
  trivial_electsLeader

/-- The irrevocable reading is satisfiable: the single particle of the trivial instance
is the leader in every round, and there is no other particle. -/
theorem trivial_goalIrrevocable : GoalIrrevocable trivialRun :=
  ⟨0, 0, fun _ _ => trivial, fun _ q _ => Fin.ext (Nat.lt_one_iff.mp q.isLt)⟩

/-- The goal of the variant `asynchronous` is satisfiable. -/
theorem trivial_goalAsynchronous : GoalAsynchronous trivialRun :=
  trivial_goalIrrevocable

/-- The start of the trivial instance is contracted. -/
theorem trivial_initiallyContracted : InitiallyContracted (fun _ : Fin 1 => trivialShape) :=
  fun _ => rfl

/-- The goal of the variant `oblivious-direction` is satisfiable. -/
theorem trivial_goalObliviousDirection : GoalObliviousDirection trivialRun :=
  trivial_electsLeader

/-- The goal of the variant `sequential-stationary` is satisfiable. -/
theorem trivial_goalSequentialStationary : GoalSequentialStationary trivialRun :=
  trivial_electsLeader

/-- The goal of the variant `self-stabilising` is satisfiable. -/
theorem trivial_goalSelfStabilising : GoalSelfStabilising trivialRun :=
  trivial_electsLeader

/-- The goal of the variant `stationary-chirality` is satisfiable: the single particle
of the trivial instance is the (only) leader, and there is at most six of them. -/
theorem trivial_goalStationaryChirality : GoalStationaryChirality trivialRun :=
  trivial_goalAtMost 6 (by omega)

/-- The goal of the variant `silbot` is satisfiable: the single particle of the
trivial instance is a **contracted** leader, there is no other particle, and the
configuration -- one node -- is connected. -/
theorem trivial_goalSilbot : GoalSilbot trivialRun := by
  refine ⟨trivial_goalAtMost 3 (by omega), ?_, ?_⟩
  · refine ⟨0, fun t _ => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p q hne _ _
      have hpq : p = q := by
        apply Fin.ext
        have hp' := Nat.lt_one_iff.mp p.isLt
        have hq' := Nat.lt_one_iff.mp q.isLt
        omega
      exact (hne hpq).elim
    · intro p _
      rfl
    · intro p h
      exact (h (by simp [trivialRun])).elim
  · intro t
    rw [trivialRun_occupied t]
    exact connected_single (0, 0)

/-- The goal of the variant `silbot-holes` is satisfiable. -/
theorem trivial_goalSilbotHoles : GoalSilbotHoles trivialRun :=
  trivial_goalSilbot

/-! ## Sanity: the goals are not trivial -/

/-- **Every particle claiming the leadership does not elect a leader**: two leaders
are too many. -/
theorem not_goal_allLeader : ¬ Goal allLeaderRun := by
  rintro ⟨T, p, hT⟩
  have h0 : (0 : Fin 2) = p := by
    have := (hT T le_rfl 0).1 trivial
    simpa [allLeaderRun] using this
  have h1 : (1 : Fin 2) = p := by
    have := (hT T le_rfl 1).1 trivial
    simpa [allLeaderRun] using this
  exact (by decide : (0 : Fin 2) ≠ 1) (h0.trans h1.symm)

/-- **No particle claiming the leadership does not elect a leader either**: the goal
asks for a leader, not only for the absence of two. -/
theorem not_goal_noLeader : ¬ Goal noLeaderRun := by
  rintro ⟨T, p, hT⟩
  exact (hT T le_rfl p).2 rfl

/-- **Too many leaders**: if more than `k` particles believe they are the leader in
every round, then the goal "at most `k` leaders" cannot hold. -/
theorem not_goalAtMost_of_tooMany {k : ℕ} {ι : Type*} {r : ElectionRun ι}
    (L : Finset ι) (hcard : k < L.card) (hleaders : ∀ p ∈ L, ∀ t, r.leader t p) :
    ¬ GoalAtMost k r := by
  rintro ⟨T, hT⟩
  obtain ⟨L', hpos, hcard', hmem⟩ := hT T le_rfl
  have hsub : L ⊆ L' := by
    intro p hp
    exact (hmem p).1 (hleaders p hp T)
  have hle : L.card ≤ L'.card := Finset.card_le_card hsub
  omega

/-- The **SILBOT** goal is not trivial: four particles that all believe they are the
leader break it, because it asks for at most three. -/
theorem not_goalSilbot_fourLeaders : ¬ GoalSilbot (someLeaderRun 4) := by
  intro h
  refine not_goalAtMost_of_tooMany (L := ({0, 1, 2, 3} : Finset (Fin 5))) (by simp) ?_ h.1
  intro p hp t
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [someLeaderRun]

/-- The goal of the variant `stationary-chirality` is not trivial: seven particles
that all believe they are the leader break it, because it asks for at most six. -/
theorem not_goalStationaryChirality_sevenLeaders :
    ¬ GoalStationaryChirality (someLeaderRun 7) := by
  refine not_goalAtMost_of_tooMany (L := ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 8))) (by simp) ?_
  intro p hp t
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [someLeaderRun]

/-- The goal of the family is **not** true of every run. -/
theorem goal_not_trivial : ¬ (∀ r : ElectionRun (Fin 2), Goal r) :=
  fun h => not_goal_allLeader (h allLeaderRun)

/-- The goal of the variant `deterministic-chirality` is **not** true of every run. -/
theorem goalDeterministicChirality_not_trivial :
    ¬ (∀ r : ElectionRun (Fin 2), GoalDeterministicChirality r) :=
  fun h => not_goal_allLeader (h allLeaderRun)

/-- The goal of the variant `randomized-chirality` is **not** true of every run. -/
theorem goalRandomizedChirality_not_trivial :
    ¬ (∀ r : ElectionRun (Fin 2), GoalRandomizedChirality r) :=
  fun h => not_goal_allLeader (h allLeaderRun)

/-- The goal of the variant `deterministic-none` is **not** true of every run. -/
theorem goalDeterministicNone_not_trivial :
    ¬ (∀ r : ElectionRun (Fin 2), GoalDeterministicNone r) :=
  fun h => not_goal_allLeader (h allLeaderRun)

/-- The goal of the variant `silbot` is **not** true of every run. -/
theorem goalSilbot_not_trivial :
    ¬ (∀ r : ElectionRun (Fin 5), GoalSilbot r) :=
  fun h => not_goalSilbot_fourLeaders (h (someLeaderRun 4))

/-- The goal of the variant `silbot-holes` is **not** true of every run. -/
theorem goalSilbotHoles_not_trivial :
    ¬ (∀ r : ElectionRun (Fin 5), GoalSilbotHoles r) :=
  fun h => not_goalSilbot_fourLeaders (h (someLeaderRun 4))

/-- The goal of the variant `chirality-no-holes` is **not** true of every run. -/
theorem goalChiralityNoHoles_not_trivial :
    ¬ (∀ r : ElectionRun (Fin 2), GoalChiralityNoHoles r) :=
  fun h => not_goal_allLeader (h allLeaderRun)

/-- The goal of the variant `stationary-chirality` is **not** true of every run. -/
theorem goalStationaryChirality_not_trivial :
    ¬ (∀ r : ElectionRun (Fin 8), GoalStationaryChirality r) :=
  fun h => not_goalStationaryChirality_sevenLeaders (h (someLeaderRun 7))

/-- The goal of the variant `stationary-direction` is **not** true of every run. -/
theorem goalStationaryDirection_not_trivial :
    ¬ (∀ r : ElectionRun (Fin 2), GoalStationaryDirection r) :=
  fun h => not_goal_allLeader (h allLeaderRun)

/-- The irrevocable reading is **not** true of every run. -/
theorem goalIrrevocable_not_trivial :
    ¬ (∀ r : ElectionRun (Fin 2), GoalIrrevocable r) :=
  fun h => not_goal_allLeader (goalIrrevocable_imp_goal (h allLeaderRun))

/-- The goal of the variant `asynchronous` is **not** true of every run. -/
theorem goalAsynchronous_not_trivial :
    ¬ (∀ r : ElectionRun (Fin 2), GoalAsynchronous r) :=
  goalIrrevocable_not_trivial

/-- The run in which the particle `1` is a **transient** leader in the round `0` and the
particle `0` is the leader in every round. -/
def transientLeaderRun : ElectionRun (Fin 2) where
  leader := fun t p => p = 0 ∨ (t = 0 ∧ p = 1)
  shape := fun _ _ => ⟨(0, 0), none⟩

/-- The run with a transient leader meets the goal of the family (from the round `1`). -/
theorem goal_transientLeaderRun : Goal transientLeaderRun := by
  refine ⟨1, 0, fun t ht q => ?_⟩
  have ht0 : t ≠ 0 := by omega
  simp [transientLeaderRun, ht0]

/-- The run with a transient leader does **not** meet the irrevocable reading: the
irrevocable reading is strictly stronger than the goal of the family. -/
theorem not_goalIrrevocable_transientLeaderRun : ¬ GoalIrrevocable transientLeaderRun := by
  rintro ⟨a, T, hlead, honly⟩
  have h0 : (0 : Fin 2) = a := honly T 0 (Or.inl rfl)
  have h1 : (1 : Fin 2) = a := honly 0 1 (Or.inr ⟨rfl, rfl⟩)
  exact (by decide : (0 : Fin 2) ≠ 1) (h0.trans h1.symm)

/-- An expanded start is **not** contracted: the predicate `InitiallyContracted` is not
trivial. -/
theorem not_initiallyContracted_expanded :
    ¬ InitiallyContracted (fun _ : Fin 1 => (⟨(0, 0), some (1, 0)⟩ : Matter.Amp)) :=
  fun h => by simpa using h 0

/-- The goal of the variant `oblivious-direction` is **not** true of every run. -/
theorem goalObliviousDirection_not_trivial :
    ¬ (∀ r : ElectionRun (Fin 2), GoalObliviousDirection r) :=
  fun h => not_goal_allLeader (h allLeaderRun)

/-- The goal of the variant `sequential-stationary` is **not** true of every run. -/
theorem goalSequentialStationary_not_trivial :
    ¬ (∀ r : ElectionRun (Fin 2), GoalSequentialStationary r) :=
  fun h => not_goal_allLeader (h allLeaderRun)

/-- The goal of the variant `self-stabilising` is **not** true of every run. -/
theorem goalSelfStabilising_not_trivial :
    ¬ (∀ r : ElectionRun (Fin 2), GoalSelfStabilising r) :=
  fun h => not_goal_allLeader (h allLeaderRun)

/-- The **symmetry obstruction**: if all the particles believe the same thing -- which
is what happens when they all see the same picture and run the same program -- then
the goal cannot hold: they all claim the leadership at once, or none of them does.

This is the argument of the survey's second idea for the family: "Each particle sees
the same picture: two neighbours, one to its left and one to its right.  They start in
the same state, so in their first activation they compute the same thing and write the
same thing.  After that activation they are again in identical states with identical
views, and so on for ever.  Whatever a deterministic algorithm does, either all three
become leader or none does" ([Chalopin2026Stationary]). -/
theorem not_goal_of_agreeing {ι : Type*} [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {r : ElectionRun ι} (h : ∀ t p q, r.leader t p = r.leader t q) : ¬ Goal r := by
  rintro ⟨T, p, hT⟩
  have hne : ∃ q : ι, q ≠ p := by
    refine Fintype.exists_ne_of_one_lt_card (a := p) ?_
    omega
  obtain ⟨q, hq⟩ := hne
  have hp : r.leader T p := (hT T le_rfl p).2 rfl
  have hq' : r.leader T q := by
    have hEq : r.leader T q = r.leader T p := h T q p
    exact hEq ▸ hp
  exact hq ((hT T le_rfl q).1 hq')

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The **run** of an execution of the amoebot system: the belief of every particle
and the shape it has, round by round.  The Look–Compute–Move system of the amoebot
model is `Matter.amoebaSystem` (`MobilityMatters/Matter/LCM.lean`): the entities are
the particles, a position is the shape of a particle, the view is the state of the six
neighbouring nodes, and the actions are the expansion, the contraction, the handover
and staying put. -/
def amoebaRun {ι : Type*} {S : Type*} {alg : Algorithm (Matter.amoebaSystem ι) S}
    (e : Execution (Matter.amoebaSystem ι) alg) (believes : S → Prop) : ElectionRun ι where
  leader := fun t p => believes (e.conf t p).2
  shape := fun t p => (e.conf t p).1.1

/-- The goal of the family, read on an execution of the amoebot Look–Compute–Move
system: the particles of the execution elect exactly one leader. -/
def ExecutionGoal {ι : Type*} {S : Type*} {alg : Algorithm (Matter.amoebaSystem ι) S}
    (e : Execution (Matter.amoebaSystem ι) alg) (believes : S → Prop) : Prop :=
  Goal (amoebaRun e believes)

/-- An execution whose particles carry the leader flag elects a leader: the particle
`a` holds the flag in every round, and no other particle does, so from the first round
on exactly one particle is the leader and every other particle knows that it is not. -/
theorem executionGoal_of_flag {ι : Type*} {S : Type*}
    {alg : Algorithm (Matter.amoebaSystem ι) S} (e : Execution (Matter.amoebaSystem ι) alg)
    (a : ι) (believes : S → Prop) (hflag : ∀ t b, believes ((e.conf t b).2) ↔ b = a) :
    ExecutionGoal e believes := by
  refine ⟨0, a, fun t _ q => ?_⟩
  exact hflag t q

/-! ## The readings of the family are distinct -/

/-- The run in which the **first** particle believes it is the leader and the second
one does not: the two particles share the node `(0,0)` and both are **contracted**. -/
def oneLeaderRun : ElectionRun (Fin 2) where
  leader := fun _ p => p = 0
  shape := fun _ _ => ⟨(0, 0), none⟩

/-- The first particle of that run is the leader from the first round on, and the
second one knows that it is not. -/
theorem goal_oneLeaderRun : Goal oneLeaderRun := by
  refine ⟨0, 0, fun t _ q => ?_⟩
  rfl

/-- **The SILBOT reading is not implied by the goal of the family**: it asks for more
than the number of leaders -- every particle that is not the leader must be
**expanded** -- and a contracted non-leader breaks it.

The two readings are therefore not comparable: the SILBOT reading allows two or three
leaders where the goal of the family allows one, and it asks for more about the
**shapes** of the particles than the goal of the family does. -/
theorem not_goalSilbotLeaders_of_oneLeader : ¬ GoalSilbotLeaders oneLeaderRun := by
  rintro ⟨_, ⟨T, hT⟩, _⟩
  have hnot : ¬ (oneLeaderRun : ElectionRun (Fin 2)).leader T (1 : Fin 2) := by
    simp [oneLeaderRun]
  have hexp := (hT T le_rfl).2.2 (1 : Fin 2) hnot
  simp [oneLeaderRun, Matter.Amp.expanded] at hexp

/-- Two particles that believe they are the leader do not elect a leader: the goal of
the family asks for **exactly one**. -/
theorem not_goal_twoLeaders : ¬ Goal (someLeaderRun 2) := by
  rintro ⟨T, p, hT⟩
  have h0 : (0 : Fin 3) = p := by
    have hclaim : (someLeaderRun 2).leader T (0 : Fin 3) := by simp [someLeaderRun]
    exact (hT T le_rfl (0 : Fin 3)).1 hclaim
  have h1 : (1 : Fin 3) = p := by
    have hclaim : (someLeaderRun 2).leader T (1 : Fin 3) := by simp [someLeaderRun]
    exact (hT T le_rfl (1 : Fin 3)).1 hclaim
  exact (by decide : (0 : Fin 3) ≠ 1) (h0.trans h1.symm)

/-- The run in which two particles believe they are the leader meets the reading "at
most two leaders". -/
theorem someLeaderRun_two_goalAtMost : GoalAtMost 2 (someLeaderRun 2) := by
  refine ⟨0, fun t _ => ?_⟩
  refine ⟨({0, 1} : Finset (Fin 3)), Finset.card_pos.mpr ⟨0, by simp⟩, by simp, ?_⟩
  intro p
  fin_cases p <;> simp [someLeaderRun]

/-- **The reading "at most `k` leaders" does not imply the goal of the family**: two
leaders are allowed by the first and not by the second.

Together with `goal_imp_goalAtMost`, this says that the reading "at most `k` leaders"
is *strictly weaker* than the goal of the family, for every `k ≥ 2`. -/
theorem not_goalAtMost_imp_goal :
    ¬ (∀ (k : ℕ) (r : ElectionRun (Fin 3)), GoalAtMost k r → Goal r) := by
  intro h
  exact not_goal_twoLeaders (h 2 (someLeaderRun 2) someLeaderRun_two_goalAtMost)

/-- **The symmetry obstruction for the reading "at most `k` leaders"**: if all the
particles believe the same thing -- which is what happens when they all see the same
picture and run the same program -- then they all claim the leadership at once, or none
of them does; so with more than `k` particles the reading cannot hold either.

This is the reason why the results of the literature say "**at most** three" or "**at
most** six" leaders ([Chalopin2026Stationary]). -/
theorem not_goalAtMost_of_agreeing {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : k < Fintype.card ι) {r : ElectionRun ι}
    (h : ∀ t p q, r.leader t p = r.leader t q) : ¬ GoalAtMost k r := by
  rintro ⟨T, hT⟩
  obtain ⟨L, hpos, hle, hL⟩ := hT T le_rfl
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let p0 : ι := Classical.choice hne
  by_cases hcase : r.leader T p0
  · -- every particle claims the leadership
    have hall : ∀ q, r.leader T q := by
      intro q
      have hEq : r.leader T q = r.leader T p0 := h T q p0
      rw [hEq]
      exact hcase
    have huniv : L = Finset.univ := by
      ext q
      constructor
      · intro _
        exact Finset.mem_univ q
      · intro _
        exact (hL q).mp (hall q)
    have hcard : L.card = Fintype.card ι := by simp [huniv]
    omega
  · -- no particle claims the leadership
    have hnone : ∀ q, ¬ r.leader T q := by
      intro q
      have hEq : r.leader T q = r.leader T p0 := h T q p0
      rw [hEq]
      exact hcase
    have hempty : L = ∅ := by
      ext q
      constructor
      · intro hq
        exact absurd ((hL q).mpr hq) (hnone q)
      · intro hq
        exact absurd hq (by simp)
    have hcard : L.card = 0 := by simp [hempty]
    omega

end MobilityMatters.Survey.LeaderElectionAmoebots
