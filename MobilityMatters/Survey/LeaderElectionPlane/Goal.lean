module

public import MobilityMatters.Basic
public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Multiplicity
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.Claims.LeaderElectionPlane
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Plane.Lights
public import MobilityMatters.Plane.Robots
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are the
files `*Model.lean` in `MobilityMatters/Survey/LeaderElectionPlane/`.
-/

/-!
# Leader election in the plane: the goal of the family, and its measures

The survey's family `leader-election-plane` (`data/problems/leader-election-plane.json`,
model `mobile-robots-in-the-plane`) asks for **leader election among robots in the
plane**.  Its statement is: "$n$ **anonymous** robots (identical, with no names) at
distinct points must agree on a single robot (the **leader**), each deciding from its
own snapshot."

The family was posed at OPODIS 2007 for **disoriented** robots (Dieudonné and Petit)
and characterised in [Dieudonne2013Geoleader]; the fat-robot reading was characterised
in [GanChaudhuri2015Leader].  It matters because **leader election is equivalent to
arbitrary pattern formation**: with a common chirality and `n ≥ 4` the two are
equivalent ([Dieudonne2010Leader]; [Cicerone2019Asynchronous]).

This file gives the family its **goal**, its **measures** and its **defaults**, once.
It is built on

* `MobilityMatters.Common.Goals`, the temporal vocabulary shared by every model
  (`EventuallyForever`, `FirstTime`);
* `MobilityMatters.Common.Round`, the Look–Compute–Move engine, whose executions are
  the runs the goal is read on;
* the **spec predicate** of the family, `Specs.ElectsPlaneLeader`
  (`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: leader-election-plane`),
  which is **reused** rather than restated.

## The model

* the **robots** are `n` points of the plane, at **distinct** points; they are
  **anonymous** ("identical, with no names") and they run one and the same program;
* each robot has its own **local coordinate system**: its own origin, its own axes,
  its own unit of length and its own handedness; the **adversary** chooses these
  local coordinate systems, and with them the **frames** of the `frames` axis;
* a robot takes a **snapshot** -- the positions of all the robots, written in its own
  local coordinate system -- and decides from it, alone, whether it is the **leader**;
* the task is a **static decision**: the robots do not move (true of the sensors of
  [Dieudonne2013Geoleader]; the `fat-transparent` election moves robots, see G2 of the
  audit below).  This is why the survey
  records the time of the family as "finite" and notes that "Leader election here is
  a static decision" (`data/problems/leader-election-plane.json`, `optimality.time`).

## The goal

The goal of the family is `Specs.ElectsPlaneLeader`: **exactly one** robot declares
itself the leader, and every other robot declares that it is not.  The file below
gives it

* the name `Goal`, and one name per **variant** of the family (`GoalDisoriented`,
  `GoalFatTransparent`), each of which *is* the spec predicate;
* a reading in the vocabulary of `Common.Goals` (`GoalForever`: the election holds
  for ever, with the same leader), and the bridge between the static decision and
  that reading (`goal_iff_goalForever_of_decisionRun`);
* a reading on an **execution** of the Look–Compute–Move engine
  (`ExecutionDecision`, `ExecutionGoal`).

## The measures

* the **time**: "rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task is done;
  'finite' when only solvability is known" -- it is `ElectionTime`, the time of first
  success of `Common/Goals.lean`; for the static decision of this family it is `0`
  (`electionTime_of_decisionRun`);
* the **colours**: "colours of the light per robot (0 for oblivious robots)" -- it is
  `Colours`, which reads the light model of the plane and the general measure
  `Common.colours` of `Common/Memory.lean`.  Every variant of the family is
  **oblivious**, so the survey records "0 colours" for both of its results.

## The defaults of the family

The survey marks the variant `disoriented` as the **standard** one
(`"standard": true` in `data/problems/leader-election-plane.json`): the
**point** robots, with **unlimited visibility**, **transparent** to one another and
**no faults**.  The axes that this variant does not record take the **level-0**
value of the axis of the model `mobile-robots-in-the-plane`; the family itself fixes
the **identifiers** (`anonymous`) and the **algorithm** (`deterministic`), because
its own statement says that the robots are anonymous and its glossary defines the
program of the family as deterministic.

The **ignored axes** of the family are the survey's `ignore_axes` for
`data/problems/leader-election-plane.json`: the list is **empty**, the family records
every axis of the model in at least one variant.

## The variants, their assumptions, and the Lean component of each

The second column is what the survey's data records for the variant; the axes it
does not mention take the level-0 value of the axis.  The last column gives, for
every axis, the Lean component that realises the value: an existing definition of
`Common`, `Plane` or `Specs`, or PENDING with the layer file it will come from.

| variant | assumptions recorded by the survey | goal | Lean components |
|---|---|---|---|
| `disoriented` (**standard**) | body=point; faults=none; opacity=transparent; visibility=unlimited | `GoalDisoriented` | body=point→`Plane.PointConfig`; faults=none→`Plane.PlaneNoFaults`; opacity=transparent→`Plane.SeesTransparent`; visibility=unlimited→`Plane.SeesUnlimited`; scheduler=async→`Schedule.IsAsync`; memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; the **model** → **PENDING** `MobilityMatters/Survey/LeaderElectionPlane/Disoriented.lean` |
| `fat-transparent` | body=fat; opacity=transparent; visibility=unlimited | `GoalFatTransparent` | body=fat→`Plane.FatConfig`; opacity=transparent→`Plane.SeesTransparent`; visibility=unlimited→`Plane.SeesUnlimited`; scheduler=async→`Schedule.IsAsync`; memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; faults=byzantine→`Plane.PlaneByzantine` (f) -- the level-0 value of the axis, which this variant does not record (the source has no faults: survey-data correction `faults = none` pending, G1 of the audit below); the **model** → **PENDING** `MobilityMatters/Survey/LeaderElectionPlane/FatTransparent.lean` |

**PENDING** -- the parts that do not exist yet:

* the **model** of each variant, `model_<variant> : MobilityMatters.Formalization.Model`,
  in `MobilityMatters/Survey/LeaderElectionPlane/<Variant>.lean` (layer 2): the
  obligations of the family (`Claims.leader_election_plane`) are statements over such
  a model;
* the **symmetry of a configuration** -- the rotation about the centre of the
  **smallest enclosing circle** that maps the configuration onto itself, and the
  **word** that the rays of that circle are read into -- together with the
  **Lyndon word** of [Dieudonne2013Geoleader], §2.2: the lower bound of the family
  ("impossible", with the precondition "symmetric configurations") and the
  characterisation of the paper are stated in those terms.  This belongs to the plane
  layer, `MobilityMatters/Plane/Robots.lean`;
* the **epoch measure** -- the number of epochs of an asynchronous execution --
  next to `FirstTime` and `StopTime` in `MobilityMatters/Common/Goals.lean`.

The **Look–Compute–Move system of the plane** is `Plane.planeSystem`
(`MobilityMatters/Plane/LCM.lean`): its snapshot is the configuration in the local
coordinate system of the robot, which is what the decision of the family is read
from.  The goal layer does **not** depend on it -- it reads the run of the generic
engine (`ExecutionDecision`, `ExecutionGoal`) -- and it carries a small **toy**
system of its own (`toySystem`, below) to exhibit the goal on an execution.

## What is proved here

* the goal of the family **is** the spec predicate of the family
  (`goal_iff_spec`, `goalDisoriented_iff_spec`, `goalFatTransparent_iff_spec`);
* the goal of the family **is** the election holding for ever with the same leader
  (`goal_iff_goalForever_of_decisionRun`), and the two readings of the goal of the
  family are the same statement (`goalForever_iff_electsFrom`);
* the **measures**: the election time is the first round from which the election holds
  with a fixed leader (`electionTime_spec`, `electionTime_min`, `electionTime_le_iff`),
  and it is `0` for the static decision of the family (`electionTime_of_decisionRun`);
  the colour measure is `0` for oblivious robots (`colours_oblivious`) and the number
  of colours of the light otherwise (`colours_of_light`);
* the **defaults** agree with the survey: the standard assumptions contain the
  assumptions the survey records for the standard variant
  (`standardAssumptions_agrees`), and no assumption of the family records one of the
  axes the family fixes itself;
* **sanity**: each goal of each variant is met on a **trivial instance**
  (`trivial_electsLeader`, `trivial_goalDisoriented`, `trivial_goalFatTransparent`)
  and **none** of them is met by every decision (`allLeader_not_electsLeader`,
  `noLeader_not_electsLeader`, `goal_not_trivial`, `goalDisoriented_not_trivial`,
  `goalFatTransparent_not_trivial`);
* the **symmetry obstruction** (`not_goal_of_agreeing`): if all the robots make the
  same claim -- which is what happens when they all see the same thing and run the
  same program -- then the goal cannot hold.  This is the argument of the survey's
  second idea: "A **deterministic** program (no coin flips) that receives the same
  input gives the same output.  So either every robot declares itself leader or none
  does; exactly one is impossible."
* a **toy model** of the family -- the Look–Compute–Move system `toySystem` of two
  robots of the plane, the algorithm `toyLeaderAlg`, and the fully synchronous
  execution `toyLeaderExec` -- on which the goal of the family is met
  (`toyLeaderExec_electsLeader`) and stays met (`toyLeaderExec_goalForever`).  The
  toy robots share a compass, so the toy is an illustration of the goal layer and
  not a solution of the family.

## Audit of the variants `disoriented` and `fat-transparent` (hub task 277)

Source-contract audit of 19 Nov 2026 (contract and coordinator ruling in the notes of
hub task 277).  Read: [Dieudonne2013Geoleader] (arXiv 1202.4486v1) §2.1 p.4, §3,
Thm 3.13 and the remark after it p.10, Thms 4.15 and 4.17 p.14;
[GanChaudhuri2015Leader] (arXiv 1208.4484v1) §3 pp.5-6, Defs 2-8 and Lemma 1 pp.7-9,
Thm 6 p.27, §5 (Obs 14 pp.30-31, Obs 15 p.35).

* **E1 (no model).**  The models of both variants are **PENDING** (table above), so
  every obligation of `Claims.leader_election_plane` is a statement over an arbitrary
  `M : Model`.  The sanity pair is read at the goal layer only, as above
  (`trivial_goalDisoriented`, `trivial_goalFatTransparent`; `goalDisoriented_not_trivial`,
  `goalFatTransparent_not_trivial`; `not_goal_of_agreeing`); the model-level pair waits
  for the models.
* **G1 (survey data, pending).**  The `fat-transparent` row of the table reads
  `faults=byzantine→Plane.PlaneByzantine` as the level-0 default of an axis the variant
  does not record.  [GanChaudhuri2015Leader] §3 pp.5-6 has no faults (every robot runs
  the algorithm); the correction `faults = none`, as `disoriented` records, is a
  survey-data change for the coordinator, and the table follows it once regenerated.
* **G2 (who moves).**  [Dieudonne2013Geoleader]'s sensors are **static** (§2.1 p.4: a fixed
  configuration of sensors, no two at the same position, no communication medium), so for
  `disoriented` the axes scheduler = async and movement = non-rigid are inert: the
  election is the static decision `LeaderDecision` of this file.  The `fat-transparent`
  election of [GanChaudhuri2015Leader] **moves** robots (§5: MakeAsym moves a robot by
  ε to break a symmetry), so for that variant the static reading of "The model" above
  is a simplification of the goal layer, not of the source; its model must be a
  Look-Compute-Move one.
* **G3 (chirality).**  The variant `disoriented` is titled "with or without chirality",
  but its frames axis is `none` (`Plane.NoAgreement`), so only the no-chirality
  characterisation, Thm 4.15 p.14, applies; Lemmas 3.11/3.12 and Thm 3.13 are the
  chirality case, unified with it in Thm 4.17 p.14.

| record | source | Lean name | status |
|---|---|---|---|
| R1 result, `disoriented` | [Dieudonne2013Geoleader] Thm 4.15 p.14 (a characterisation) | `obligation_Dieudonne2013Geoleader_disoriented_0` | NOT STATED (withdrawn: the all-instance `Claim` contradicts R2; restate on the electable class of Thm 4.15 once the model and the SEC/Lyndon layer exist) |
| R2 lower bound `n = 2`, `disoriented` | [Dieudonne2013Geoleader], remark after Thm 3.13 p.10 ("when n = 2, it is impossible to elect a unique leader in a deterministic way"); a fortiori without chirality, or Thm 4.15 | `obligation_lb_Dieudonne2013Geoleader_disoriented_0` | STATED ONLY (FAITHFUL, modulo E1) |
| R3 optimality colours, `disoriented` | none (0 colours is OBLOT, `colours_oblivious`) | `obligation_optimal_colours_disoriented` | NOT STATED (upper half needs election on every instance, refuted by R2) |
| R4 optimality time, `disoriented` | none ("unknown"; a static decision, §2.1 p.4) | -- | no proposition (FAITHFUL) |
| R5 result, `fat-transparent` | [GanChaudhuri2015Leader] Thm 6 p.27 (orderable iff in Ø_A), §5 | `obligation_GanChaudhuri2015Leader_fat_transparent_0` | NOT STATED (withdrawn: no election on every configuration is proved; safe restatement one-sided, solvable on Ø_A) |
| R6 lower bound, `fat-transparent` | [GanChaudhuri2015Leader] Lemma 1 p.9, Thm 6 p.27 (non-orderability, not impossibility of election) | -- | no proposition; NOT FAITHFUL in the survey data (impossibility asserted only informally in the conclusion) |
| R7 optimality colours, `fat-transparent` | none (0 colours is OBLOT, `colours_oblivious`) | `obligation_optimal_colours_fat_transparent` | NOT STATED (upper half needs election on every instance, not proved) |
| R8 optimality time, `fat-transparent` | none ("unknown") | -- | no proposition (FAITHFUL as "unknown"; the note is the characterisation, not a time bound) |

The withdrawals R1, R3, R5 and R7 are made in `scripts/formalize.py`
(`RESULT_NOT_STATED`, `OPTIMALITY_NOT_STATED`) by the coordinator's step 2b; until
then the generated claims files still carry the four declarations.

[Dieudonne2013Geoleader]: https://arxiv.org/abs/1202.4486
[GanChaudhuri2015Leader]: https://arxiv.org/abs/1208.4484
[Dieudonne2010Leader]: https://arxiv.org/abs/0902.2851
[Cicerone2019Asynchronous]: https://arxiv.org/abs/1706.02474
-/

namespace MobilityMatters.Survey.LeaderElectionPlane

open Classical
open MobilityMatters.Common (System Algorithm Execution Configuration step ExecUnder)
open MobilityMatters.Goals (EventuallyForever FirstTime FirstTime_spec FirstTime_min
  FirstTime_le_iff FirstTime_eq_zero)
open MobilityMatters.Plane
open MobilityMatters.Schedule (IsFSync)
open MobilityMatters.Specs
open MobilityMatters.Formalization (Assumptions)

variable {n : ℕ}

/-! ## The decision of the robots -/

/-- The **decision** of the robots of a leader election in the plane: every robot
takes a **snapshot** -- the positions of all the robots, written in its own local
coordinate system -- and decides, from that snapshot alone, whether it is the
**leader**.  `decide i` is the proposition "the robot `i` declares itself the
leader"; a robot that does not declare itself the leader declares that it is not.

The leader election of the plane is read here as a **static decision** (a simplification
of the goal layer: [GanChaudhuri2015Leader]'s MakeAsym moves robots, G2): the robots do not move,
they read the world once and answer ([Dieudonne2013Geoleader], §2.3: "Given a
configuration `C` of `n > 1` sensors, the `n` sensors are able to deterministically
agree on a same sensor `L` called the leader"). -/
abbrev LeaderDecision (n : ℕ) := Fin n → Prop

/-- A **run of a leader election**: in the round `t`, the robot `i` claims the
leadership.  The election of the plane is a static decision, so the run of an
election is a constant one -- but the goal is read in the temporal vocabulary of
`MobilityMatters.Common.Goals`, which needs a run. -/
abbrev LeaderRun (n : ℕ) := ℕ → Fin n → Prop

/-! ## The goal of the family, once -/

/-- **Leader election in the plane**: exactly one robot declares itself the leader,
and every other robot declares that it is not.

This is the goal of the survey's family `leader-election-plane`, and it is the
**spec predicate** of the family, `MobilityMatters.Specs.ElectsPlaneLeader`
(`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: leader-election-plane`),
which is *reused* here and not restated. -/
def Goal {n : ℕ} (decide : LeaderDecision n) : Prop :=
  ElectsPlaneLeader decide

/-- The goal of the family **is** the spec predicate of the family. -/
theorem goal_iff_spec {n : ℕ} (decide : LeaderDecision n) :
    Goal decide ↔ ElectsPlaneLeader decide := Iff.rfl

/-! ## The goals of the variants, one definition each -/

/-- The goal of the variant `disoriented` -- the **standard** variant of the family:
the robots are **point** robots, they **see** every other robot, they are
**transparent** to one another, they have **no faults**, and they agree on a single
leader, each deciding from its own snapshot.

[Dieudonne2013Geoleader] characterises the configurations where a leader can be
elected; with `frames = none` (no common chirality, G3) only its chirality-free
statement (Thm 4.15 p.14) applies to this variant: a leader can be elected exactly when
the word that the configuration is read into around the **smallest enclosing circle** is
unique (audit of hub task 277, coordinator wording 20 Nov 2026). -/
def GoalDisoriented {n : ℕ} (decide : LeaderDecision n) : Prop :=
  Goal decide

/-- The goal of the variant `fat-transparent`: the robots are **fat** (unit discs),
they **see** every other robot, they are **transparent** to one another, and they
agree on a single leader, each deciding from its own snapshot.

[GanChaudhuri2015Leader] (Thm 6 p.27): transparent fat robots without a common chirality
can agree on an **ordering** exactly when their configuration is **asymmetric** (Ø_A);
a leader is elected on Ø_A and on some symmetric configurations too (§5, Obs. 14 p.30),
so leader election is not characterised by asymmetry (audit of hub task 277, ruling (5);
coordinator wording 20 Nov 2026). -/
def GoalFatTransparent {n : ℕ} (decide : LeaderDecision n) : Prop :=
  Goal decide

/-- The goal of the variant `disoriented` is the spec predicate of the family. -/
theorem goalDisoriented_iff_spec {n : ℕ} (decide : LeaderDecision n) :
    GoalDisoriented decide ↔ ElectsPlaneLeader decide := Iff.rfl

/-- The goal of the variant `fat-transparent` is the spec predicate of the family. -/
theorem goalFatTransparent_iff_spec {n : ℕ} (decide : LeaderDecision n) :
    GoalFatTransparent decide ↔ ElectsPlaneLeader decide := Iff.rfl

/-! ## The goal in the vocabulary of `MobilityMatters.Common.Goals` -/

/-- The election holds from the round `T` on, with the leader `a`: in every one of
those rounds exactly the robot `a` claims the leadership, and every other robot
claims that it is not. -/
def ElectsFrom {n : ℕ} (leader : LeaderRun n) (T : ℕ) (a : Fin n) : Prop :=
  ∀ t ≥ T, ∀ b, leader t b ↔ b = a

/-- **The election holds for ever**: from some round on, exactly one robot -- the
**same** one -- is the leader, and every other robot knows that it is not.  This is
the goal of `MobilityMatters.Common.Goals`: "eventually forever". -/
def GoalForever {n : ℕ} (leader : LeaderRun n) : Prop :=
  ∃ a, EventuallyForever (fun t => t) (fun t => ∀ b, leader t b ↔ b = a)

/-- The goal of the family, read in the temporal vocabulary of `Common.Goals`, is
"there is a leader from some round on, and it is the same one in every later
round". -/
theorem goalForever_iff_electsFrom {n : ℕ} (leader : LeaderRun n) :
    GoalForever leader ↔ ∃ a T, ElectsFrom leader T a := by
  constructor
  · rintro ⟨a, ⟨T, h⟩⟩
    exact ⟨a, T, fun t ht b => h t ht b⟩
  · rintro ⟨a, T, h⟩
    exact ⟨a, ⟨T, fun t ht b => h t ht b⟩⟩

/-- The run of a **static decision**: the same decision in every round. -/
def DecisionRun {n : ℕ} (decide : LeaderDecision n) : LeaderRun n := fun _ => decide

/-- **The goal of the family is the election holding for ever with the same
leader**: a static decision elects a leader exactly when it elects one for ever.
This is the bridge between the two readings of the goal of the family. -/
theorem goal_iff_goalForever_of_decisionRun {n : ℕ} (decide : LeaderDecision n) :
    Goal decide ↔ GoalForever (DecisionRun decide) := by
  constructor
  · rintro ⟨a, ha, huniq⟩
    refine ⟨a, ⟨0, fun t _ b => ?_⟩⟩
    constructor
    · exact huniq b
    · intro hba
      subst hba
      exact ha
  · rintro ⟨a, ⟨T, h⟩⟩
    refine ⟨a, (h T le_rfl a).mpr rfl, fun b hb => ?_⟩
    exact (h T le_rfl b).mp hb

/-- A decision that elects a leader elects one for ever. -/
theorem goalForever_of_decisionRun {n : ℕ} {decide : LeaderDecision n} (h : Goal decide) :
    GoalForever (DecisionRun decide) :=
  (goal_iff_goalForever_of_decisionRun decide).1 h

/-- An election that holds for ever elects a leader. -/
theorem goal_of_decisionRun {n : ℕ} {decide : LeaderDecision n}
    (h : GoalForever (DecisionRun decide)) : Goal decide :=
  (goal_iff_goalForever_of_decisionRun decide).2 h

/-! ## The measures of the family -/

/-- The goal of the family gives a round from which the election holds for good. -/
theorem goalForever_exists {n : ℕ} {leader : LeaderRun n} (h : GoalForever leader) :
    ∃ T, ∃ a, ElectsFrom leader T a := by
  obtain ⟨a, ⟨T, hT⟩⟩ := h
  exact ⟨T, a, fun t ht b => hT t ht b⟩

/-- The **time** of the election: the first round from which the election holds for
good, with the **same** leader in every one of those rounds.  This is the survey's
`time` measure -- "rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task is done;
'finite' when only solvability is known" (`data/problems/leader-election-plane.json`).

The election of the plane is a **static decision**, so this time is `0` whenever the
decision elects a leader (`electionTime_of_decisionRun`): this is the sense in which
the survey records the time of the family as "finite" and notes that "Leader
election here is a static decision". -/
noncomputable abbrev ElectionTime {n : ℕ} (leader : LeaderRun n) (h : GoalForever leader) : ℕ :=
  Measures.firstTime (P := fun T => ∃ a, ElectsFrom leader T a)
    (c := fun t => t) (goalForever_exists h)

/-- From the election time on, the election holds, with the same leader in every
round. -/
theorem electionTime_spec {n : ℕ} {leader : LeaderRun n} {h : GoalForever leader} :
    ∃ a, ElectsFrom leader (ElectionTime leader h) a :=
  Measures.firstTime_spec (P := fun T => ∃ a, ElectsFrom leader T a)
    (c := fun t => t) (h := goalForever_exists h)

/-- The election time is no later than any round from which the election holds with
a fixed leader. -/
theorem electionTime_min {n : ℕ} {leader : LeaderRun n} {h : GoalForever leader} {t : ℕ}
    (ht : ∃ a, ElectsFrom leader t a) : ElectionTime leader h ≤ t :=
  Measures.firstTime_le (P := fun T => ∃ a, ElectsFrom leader T a)
    (c := fun t => t) (h := goalForever_exists h) ht

/-- The election time is the least round from which the election holds with a fixed
leader. -/
theorem electionTime_le_iff {n : ℕ} {leader : LeaderRun n} {h : GoalForever leader} (t : ℕ) :
    ElectionTime leader h ≤ t ↔ ∃ s ≤ t, ∃ a, ElectsFrom leader s a :=
  Measures.firstTime_le_iff (P := fun T => ∃ a, ElectsFrom leader T a)
    (c := fun t => t) (h := goalForever_exists h) t

/-- **The election of the plane takes no time at all**: a static decision that elects
a leader elects one from the very first round on, so the election time is `0`. -/
theorem electionTime_of_decisionRun {n : ℕ} {decide : LeaderDecision n} (h : Goal decide) :
    ElectionTime (DecisionRun decide) (goalForever_of_decisionRun (decide := decide) h) = 0 := by
  apply (Measures.firstTime_eq_zero_iff (P := fun T => ∃ a, ElectsFrom (DecisionRun decide) T a)
    (c := fun t => t)
    (h := goalForever_exists (leader := DecisionRun decide)
      (goalForever_of_decisionRun (decide := decide) h))).2
  obtain ⟨a, ha, huniq⟩ := h
  refine ⟨a, fun t _ b => ?_⟩
  constructor
  · exact huniq b
  · intro hba
    subst hba
    exact ha

/-- The **colours** measure of the family: the number of colours of the light that
each robot carries; `0` for **oblivious** robots, which have no light at all.  This
is the survey's measure `colours` -- "colours of the light per robot (0 for
oblivious robots)" -- and it is the general measure `Common.colours` of
`MobilityMatters/Common/Memory.lean`, read through the light model of the plane. -/
abbrev Colours (m : Plane.LightModel) (c : ℕ) : ℕ :=
  Common.Lights.colours (Common.LightAccess.ofPlane m) c

/-- Oblivious robots have no light: the colour measure is `0`.  Every variant of the
family is **oblivious** -- the family records no `memory` value, and the level-0
value of that axis is `oblivious` -- which is what the survey records as "0 colours"
for both results of the family. -/
theorem colours_oblivious (c : ℕ) : Colours Plane.OBLOT c = 0 := by
  rw [Colours]
  exact Common.Lights.colours_ofPlane_oblivious c

/-- A robot that carries a light has one colour for each colour of the light. -/
theorem colours_of_light {c : ℕ} {m : Plane.LightModel} (hm : m.own || m.others) :
    Colours m c = c := by
  rw [Colours, Common.Lights.colours_ofPlane]
  simp [hm]

/-! ## The defaults of the family -/
/-- The **default value of every axis** of the model `mobile-robots-in-the-plane`:
the value an axis takes for a variant of the family that the survey does not record
it for.  These are the level-0 values of the axes: `body = fat`,
`scheduler = async`, `memory = oblivious`, `frames = none`, `movement = non-rigid`,
`multiplicity = none`, `visibility = limited`, `opacity = opaque`,
`faults = byzantine`, `algorithm = deterministic`, `ids = anonymous`. -/
def defaultAssumptions : Assumptions :=
  [("algorithm", "deterministic"), ("body", "fat"), ("faults", "byzantine"),
    ("frames", "none"), ("ids", "anonymous"), ("memory", "oblivious"),
    ("movement", "non-rigid"), ("multiplicity", "none"), ("opacity", "opaque"),
    ("scheduler", "async"), ("visibility", "limited")]

/-- The **standard assumptions** of the family: those of the variant `disoriented`,
which the survey marks `standard` -- `body = point`, `faults = none`,
`opacity = transparent`, `visibility = unlimited` -- together with the value of each
axis that this variant does not record, which is the level-0 value of the axis. -/
def standardAssumptions : Assumptions :=
  [("algorithm", "deterministic"), ("body", "point"), ("faults", "none"),
    ("frames", "none"), ("ids", "anonymous"), ("memory", "oblivious"),
    ("movement", "non-rigid"), ("multiplicity", "none"), ("opacity", "transparent"),
    ("scheduler", "async"), ("visibility", "unlimited")]

/-- The assumptions the family **fixes** for every variant: the axes that no
variant of the family records, because the family's own statement fixes them.  The
robots are **anonymous** ("$n$ **anonymous** robots (identical, with no names)") and
their program is **deterministic** (the glossary: "the program uses no random bits:
the same snapshot always gives the same decision"). -/
def fixedAssumptions : Assumptions :=
  [("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **axes the family ignores**: the survey's `ignore_axes` for
`data/problems/leader-election-plane.json` is the empty list -- the family records
every axis of the model in at least one variant. -/
def ignoredAxes : List String := []

/-- The assumption lists of the two variants of the family, as the survey records
them in `data/problems/leader-election-plane.json`. -/
def variantAssumptions : List Assumptions :=
  [Claims.leader_election_plane.assumptions_disoriented,
    Claims.leader_election_plane.assumptions_fat_transparent]

/-- The default assumptions record nothing on the axes the family ignores: those are
fixed by the family's statement, not by the variant. -/
theorem defaultAssumptions_no_ignored_axis :
    ∀ p ∈ defaultAssumptions, p.1 ∉ ignoredAxes := by
  intro p hp
  simp [ignoredAxes]

/-- The assumptions the family fixes record nothing on the axes the family ignores
either. -/
theorem fixedAssumptions_no_ignored_axis :
    ∀ p ∈ fixedAssumptions, p.1 ∉ ignoredAxes := by
  intro p hp
  simp [ignoredAxes]

/-- The standard assumptions record nothing on the axes the family ignores either. -/
theorem standardAssumptions_no_ignored_axis :
    ∀ p ∈ standardAssumptions, p.1 ∉ ignoredAxes := by
  intro p hp
  simp [ignoredAxes]

/-- The standard assumptions agree with the assumptions the survey records for the
standard variant `disoriented`. -/
theorem standardAssumptions_agrees :
    ∀ p ∈ Claims.leader_election_plane.assumptions_disoriented, p ∈ standardAssumptions := by
  intro p hp
  simp only [Claims.leader_election_plane.assumptions_disoriented,
    List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [standardAssumptions]

/-- The assumptions the survey records for the other variant of the family,
`fat-transparent`: fat robots, transparent to one another, seeing every other
robot. -/
theorem variantAssumptions_agree :
    (("body", "fat") ∈ Claims.leader_election_plane.assumptions_fat_transparent ∧
      ("opacity", "transparent") ∈ Claims.leader_election_plane.assumptions_fat_transparent ∧
      ("visibility", "unlimited") ∈
        Claims.leader_election_plane.assumptions_fat_transparent) := by
  simp [Claims.leader_election_plane.assumptions_fat_transparent]

/-- No variant of the family records one of the two axes the family fixes itself, so
the fixed assumptions never contradict what a variant says. -/
theorem fixed_axes_are_not_recorded :
    ∀ a ∈ variantAssumptions, ∀ p ∈ a, p.1 ∉ ["algorithm", "ids"] := by
  intro a ha p hp
  simp only [variantAssumptions, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl <;>
    simp only [Claims.leader_election_plane.assumptions_disoriented,
      Claims.leader_election_plane.assumptions_fat_transparent,
      List.mem_cons, List.mem_nil_iff, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-! ## The trivial instances -/

/-- The **trivial instance** of the family: two robots, the first of which declares
itself the leader and the second one declares that it is not. -/
def trivialDecision : LeaderDecision 2 := fun i => i = 0

/-- The instance in which **every** robot declares itself the leader: two leaders is
too many. -/
def allLeader : LeaderDecision 2 := fun _ => True

/-- The instance in which **no** robot declares itself the leader: the goal asks for
a leader, not only for the absence of two. -/
def noLeader : LeaderDecision 2 := fun _ => False

/-! ## Sanity: the goals can be met -/

/-- **Leader election is satisfiable**: in the trivial instance the robot `0` is the
leader and the robot `1` knows that it is not. -/
theorem trivial_electsLeader : Goal trivialDecision := by
  refine ⟨0, rfl, fun b hb => ?_⟩
  exact hb

/-- **Leader election is satisfiable** in the reading of the variant `disoriented`. -/
theorem trivial_goalDisoriented : GoalDisoriented trivialDecision :=
  trivial_electsLeader

/-- **Leader election is satisfiable** in the reading of the variant
`fat-transparent`. -/
theorem trivial_goalFatTransparent : GoalFatTransparent trivialDecision :=
  trivial_electsLeader

/-- The trivial instance elects a leader for ever, with the same leader. -/
theorem trivial_goalForever : GoalForever (DecisionRun trivialDecision) := by
  refine ⟨0, ⟨0, fun t _ b => ?_⟩⟩
  simp [DecisionRun, trivialDecision]

/-! ## Sanity: the goals are not trivial -/

/-- Two robots of a team of at least two robots are different. -/
private theorem exists_ne_of_two_le {k : ℕ} (hk : 2 ≤ k) (a : Fin k) :
    ∃ b : Fin k, b ≠ a := by
  refine Fintype.exists_ne_of_one_lt_card (a := a) ?_
  simp [Fintype.card_fin]
  omega

/-- **Every robot claiming the leadership does not elect a leader**: two leaders are
too many. -/
theorem allLeader_not_electsLeader : ¬ Goal allLeader := by
  rintro ⟨a, _, huniq⟩
  obtain ⟨b, hb⟩ := exists_ne_of_two_le (by omega) a
  exact hb (huniq b (by simp [allLeader]))

/-- **No robot claiming the leadership does not elect a leader either**: the goal
asks for a leader, not only for the absence of two. -/
theorem noLeader_not_electsLeader : ¬ Goal noLeader := by
  rintro ⟨a, ha, _⟩
  simp [noLeader] at ha

/-- The goal of the family is **not** true of every decision. -/
theorem goal_not_trivial : ¬ (∀ decide : LeaderDecision 2, Goal decide) :=
  fun h => allLeader_not_electsLeader (h allLeader)

/-- The goal of the variant `disoriented` is **not** true of every decision. -/
theorem goalDisoriented_not_trivial :
    ¬ (∀ decide : LeaderDecision 2, GoalDisoriented decide) :=
  fun h => allLeader_not_electsLeader (h allLeader)

/-- The goal of the variant `fat-transparent` is **not** true of every decision. -/
theorem goalFatTransparent_not_trivial :
    ¬ (∀ decide : LeaderDecision 2, GoalFatTransparent decide) :=
  fun h => allLeader_not_electsLeader (h allLeader)

/-- **The symmetry obstruction**: if all the robots make the same claim -- which is
what happens when they all see the same thing and run the same program -- then the
goal cannot hold: there is either no leader at all, or more than one.

This is the argument of the survey's second idea for the family: "A
**deterministic** program (no coin flips) that receives the same input gives the
same output.  So either every robot declares itself leader or none does; exactly
one is impossible."  It is the reason why the six robots of a regular hexagon, given
the local coordinate systems that make their snapshots identical, cannot elect a
leader ([Dieudonne2013Geoleader], §1). -/
theorem not_goal_of_agreeing {n : ℕ} (hn : 2 ≤ n) {decide : LeaderDecision n}
    (h : ∀ i j, decide i = decide j) : ¬ Goal decide := by
  rintro ⟨a, ha, huniq⟩
  obtain ⟨b, hb⟩ := exists_ne_of_two_le hn a
  have hba : decide b := (h b a).symm ▸ ha
  exact hb (huniq b hba)

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The **decision of the robots of an execution** of the Look–Compute–Move engine,
read in the round `t`: the robot `a` declares itself the leader when its internal
state says so.  The internal state is the private memory of the robot, and the
belief "I am the leader" is part of it. -/
def ExecutionDecision {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (t : ℕ) (believes : S → Prop) : LeaderDecision n :=
  fun a => believes (e.conf t a).2

/-- The goal of the family, read on an execution of the Look–Compute–Move engine:
the robots of the execution agree on a single leader. -/
def ExecutionGoal {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (t : ℕ) (believes : S → Prop) : Prop :=
  Goal (ExecutionDecision e t believes)

/-- An execution whose robots carry the leader flag elects a leader: the robot `a`
holds the flag in the round `t`, and no other robot does, so exactly one robot
declares itself the leader and every other robot declares that it is not. -/
theorem executionGoal_of_flag {n : ℕ} {sys : System (Fin n)} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) (t : ℕ) (a : Fin n) (believes : S → Prop)
    (hflag : ∀ b, believes ((e.conf t b).2) ↔ b = a) :
    ExecutionGoal e t believes := by
  refine ⟨a, (hflag a).mpr rfl, fun b hb => ?_⟩
  exact (hflag b).mp hb

/-! ## A toy model: two robots of the plane -/

/-- The origin of the plane. -/
def toyOrigin : P := !₂[0, 0]

/-- The point two units to the east of the origin. -/
def toyEast2 : P := !₂[2, 0]

/-- The **x-coordinate** of a point of the plane: the coordinate that the toy
algorithm below reads. -/
def xCoord (p : P) : ℝ := p 0

/-- The origin is at `x = 0`. -/
theorem xCoord_toyOrigin : xCoord toyOrigin = 0 := by rfl

/-- The point two units to the east of the origin is at `x = 2`. -/
theorem xCoord_toyEast2 : xCoord toyEast2 = 2 := by rfl

/-- The origin and the point two units to the east of it are two different points. -/
theorem toyOrigin_ne_toyEast2 : toyOrigin ≠ toyEast2 := by
  intro h
  have h0 : xCoord toyOrigin = xCoord toyEast2 := congrArg xCoord h
  rw [xCoord_toyOrigin, xCoord_toyEast2] at h0
  norm_num at h0

/-- The other robot of a pair: the robot `i` of the pair is paired with the robot
`1 - i`. -/
def partner (i : Fin 2) : Fin 2 := ⟨1 - i.val, by omega⟩

/-- The positions of the two robots of the toy: the first at the origin, the second
two units to the east of it. -/
def toyPos : Fin 2 → P := fun i => if i.val = 0 then toyOrigin else toyEast2

/-- The **toy system** of the family: two robots at points of the plane, without
lights.  The **snapshot** of a robot is its own position and the position of the
other robot -- the snapshot of a robot with **unlimited visibility** of
**transparent** robots, with **no multiplicity detection**.  The action is a
destination in the plane.

The snapshot is written in the **global** coordinates: the toy robots share a
compass, which is a stronger assumption than the `frames = none` of the variants
of the family.  The toy is here to show the goal layer at work on an execution of
the Look–Compute–Move engine; it is **not** a solution of the family, and it is
**not** the model of the variants either: the model layer will use the plane's own
Look–Compute–Move system, `Plane.planeSystem` of `MobilityMatters/Plane/LCM.lean`,
whose snapshot is the configuration in the local coordinate system of the robot. -/
noncomputable def toySystem : System (Fin 2) where
  Pos := P
  Light := Unit
  Snap := P × Finset P
  Act := P
  Adv := Unit
  look := fun _ c i => ((c i).1, {(c (partner i)).1})
  move := fun _ _ _ a => a

/-- The **toy algorithm**: a robot declares itself the leader when no robot it sees
lies strictly to the east of it -- that is, when it is the rightmost one of the
pair.  The internal state of the robot is the belief itself, so that the decision
is read off the state of the execution. -/
noncomputable def toyLeaderAlg : Algorithm toySystem Bool where
  init := false
  initLight := ()
  compute := fun _ snap => (decide (∀ p ∈ snap.2, xCoord p ≤ xCoord snap.1), (), snap.1)

/-- The snapshot of the robot `i` of the toy: its own position, and the position of
the other robot. -/
lemma toyLook (i : Fin 2) :
    (toySystem).look () (fun j => (toyPos j, ())) i = (toyPos i, {toyPos (partner i)}) := by
  rfl

/-- The configuration of the **toy execution**: the two robots stand at their
positions for ever, and from the second round on the rightmost one carries the
leader flag. -/
def toyLeaderConf : ℕ → Configuration toySystem Bool
  | 0 => fun i => ((toyPos i, ()), false)
  | _ + 1 => fun i => ((toyPos i, ()), decide (i.val = 1))

/-- The **toy execution**: a fully synchronous execution in which the two robots of
the plane elect the rightmost one as their leader. -/
def toyLeaderExec : Execution toySystem toyLeaderAlg where
  conf := toyLeaderConf
  sched := fun _ => Set.univ
  adv := fun _ => ()
  step_eq := by
    intro t
    cases t with
    | zero =>
        funext i
        fin_cases i <;>
          simp [step, toySystem, toyLeaderAlg, toyLeaderConf, toyPos, partner, xCoord,
            toyOrigin, toyEast2]
    | succ t =>
        funext i
        fin_cases i <;>
          simp [step, toySystem, toyLeaderAlg, toyLeaderConf, toyPos, partner, xCoord,
            toyOrigin, toyEast2]

/-- The toy execution is fully synchronous: every robot acts in every round. -/
theorem toyLeaderExec_isFSync : ExecUnder IsFSync toyLeaderExec := by
  simp [ExecUnder, toyLeaderExec, IsFSync]

/-- **The goal of the family is met on the toy execution**: from the second round on,
the robot `1` -- the rightmost one -- is the leader, and the robot `0` knows that it
is not. -/
theorem toyLeaderExec_electsLeader :
    ExecutionGoal toyLeaderExec 1 (fun s => s = true) := by
  refine ⟨1, ?_, fun b hb => ?_⟩
  · simp [ExecutionDecision, toyLeaderExec, toyLeaderConf, toyPos]
  · simp only [ExecutionDecision] at hb
    simp [toyLeaderExec, toyLeaderConf] at hb
    have hb' : (b : Fin 2).val = (1 : Fin 2).val := by
      have h1 : (1 : Fin 2).val = 1 := rfl
      exact hb.trans h1.symm
    exact Fin.ext_iff.mpr hb'

/-- The toy execution elects a leader for ever: from the second round on, the same
robot -- the rightmost one -- is the leader in every round. -/
theorem toyLeaderExec_goalForever :
    GoalForever (fun t => ExecutionDecision toyLeaderExec t (fun s => s = true)) := by
  refine ⟨1, ⟨1, fun t ht b => ?_⟩⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := t) (by omega)
  simp [ExecutionDecision, toyLeaderExec, toyLeaderConf, Fin.ext_iff]

end MobilityMatters.Survey.LeaderElectionPlane
