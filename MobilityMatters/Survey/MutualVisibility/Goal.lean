module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Plane.Robots
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Common.Measures
public import MobilityMatters.Plane.Lights

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/MutualVisibility/Models.lean`.
-/

/-!
# Mutual visibility: the goal of the family, and its measures

The survey's family `mutual-visibility` (model `mobile-robots-in-the-plane`) asks
when a swarm of `n` **opaque** robots can *see each other*.  A robot hides the
robots that are behind it on the same line of sight: robot `r` sees robot `s`
only if no third robot lies on the segment `rs`.  The robots must reach, **without
two of them ever colliding**, a configuration in which every robot sees every
other one -- that is, a configuration in which **no three robots are collinear**
-- and then stop ([DiLuna2017Mutual], §1.2).

The family was introduced at CCCG 2014 for **oblivious** robots and at SSS 2014
for robots with **lights** ([DiLuna2014Robots]); the journal version is
[DiLuna2017Mutual].  It is a **special case of pattern formation**: the output of
the task is any configuration in general position, and it is the usual first step
of pattern formation for opaque robots.

This file writes the goal of the family **once**, together with its **measures**
and its **defaults**, and records which Lean component realises each assumption
of each of the nine variants of the family.  It is built on

* `MobilityMatters.Common.Goals`, the temporal vocabulary shared by every model
  (`EventuallyForever`, `Terminating`, `FirstTime`);
* `MobilityMatters.Common.Round`, the Look–Compute–Move engine, whose executions
  are the runs the goals are stated about;
* the **spec predicate** of the family, `Specs.ReachesMutualVisibility`
  (`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: mutual-visibility`),
  which is **reused** rather than restated.

## The goals of the family

The literature reads the goal of the family in three ways, and the two `fat`
variants read it in a fourth one.  The file below gives **one Lean definition
per goal variant**.

| goal variant | the goal | the Lean definition | the variants that use it |
|---|---|---|---|
| mutual visibility | the robots reach a configuration in which every robot sees every other one, and they never collide | `Goal` (the spec predicate `Specs.ReachesMutualVisibility`) | every variant: it is the core requirement |
| mutual visibility **with termination** | the same, and the robots **stop** there for good | `GoalTerminating` | the point-robot variants of [DiLuna2017Mutual], whose task includes the termination ("the robots ... have to reach a configuration in which they all see each other, and then terminate the execution", §7) |
| **permanent** mutual visibility | from some round on every robot sees every other one, for good; the robots need not stop | `GoalPermanent` | the weaker reading of [DiLuna2017Mutual], §1.2 ("the robots get to permanently see each other, but they never stop moving") |
| mutual visibility of **fat** robots | the discs never overlap, and every robot sees every other one | `GoalFat` | the two `fat` variants, whose robots are unit discs and whose opacity is "some segment from `r` to `s` meets no other disc" |

The three point-robot readings are ordered: `GoalTerminating` implies
`GoalPermanent` (the robots that stop in a configuration in which they all see
each other keep seeing each other), and both imply `Goal`.  The fat reading is
the strongest of the four: the fat robots never collide and their visibility is
stronger than the point one, so `GoalFat` implies `Goal`.  The weaker reading
matters because the **colour lower bound** of [DiLuna2017Mutual], §7, is a
statement about the *terminating* reading only: "if robots are only required to
remain still forever after they have all become mutually visible (as opposed to
terminating their execution), then this argument is no longer valid" (footnote 1).

## The measures

The survey records two measures for the family (`data/problems/mutual-visibility.json`):

* the **time**: "rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task is done";
  it is `VisibilityTime` (the time of first success of `Common/Goals.lean`) for
  the round-based schedulers, and `EpochTime` for the asynchronous ones;
* the **colours**: "colours of the light per robot (0 for oblivious robots)"; it
  is `Colours`, which reads the light model of the plane and the general measure
  `Common.colours` of `Common/Memory.lean`.

## The defaults of the family

The survey marks **no** variant of the family `mutual-visibility` as the standard
one (`data/problems/mutual-visibility.json` has no `"standard": true`), so the
family has no standard variant: what the variants share is the **default
assumptions** below, and the four axes that the family's own statement fixes.

The **default value of every axis** of the model `mobile-robots-in-the-plane` is
its **level-0** value, namely `body = fat`, `scheduler = async`,
`memory = oblivious`, `frames = none`, `movement = non-rigid`,
`multiplicity = none`, `visibility = limited`, `opacity = opaque`,
`faults = byzantine`, `algorithm = deterministic`, `ids = anonymous`.  An axis
that a variant of the family does not record takes that value.

The family **fixes** four axes itself, and no variant of the family records them:
the robots are **opaque** (the survey's statement: "$n$ **opaque** point robots
(or unit discs) start at distinct points"), they are **anonymous** and
**deterministic**, and they have **no multiplicity detection** -- the robots
"otherwise remember nothing" (the glossary), and the model of [DiLuna2017Mutual]
is the one of oblivious robots with lights.

The **ignored axes** of the family are the survey's `ignore_axes` for
`data/problems/mutual-visibility.json`: the list is **empty**, the family
records every axis of the model in at least one variant.

## The variants, their assumptions, and the Lean component of each

The second column is what the survey's data records for the variant
(`data/problems/mutual-visibility.json`); the axes it does not mention take the
level-0 value of the axis, and the four axes the family fixes are the same for
every variant.  The last column gives, for every axis, the Lean component that
realises the value: an existing definition of `Common`, `Plane` or `Specs`, or
PENDING with the layer file it will come from.

| variant | assumptions recorded by the survey | goal | Lean components |
|---|---|---|---|
| `lights` | visibility=unlimited; faults=none; memory=lights; scheduler=ssync; movement=rigid; body=point | `GoalTerminating` | body=point→`Plane.PointConfig`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=opaque→`Plane.SeesOpaque`; faults=none→`Plane.PlaneNoFaults`; memory=lights→`Plane.LUMI`; scheduler=ssync→`Schedule.IsSSync`; movement=rigid→`Plane.RigidMove`; frames=none→`Plane.NoAgreement`; multiplicity=none→`Common.Multiplicity.none`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots` |
| `lights-ssync-nonrigid` | visibility=unlimited; faults=none; memory=lights; scheduler=ssync; body=point | `GoalTerminating` | as `lights`, with movement=non-rigid→`Plane.NonRigidMove` (δ) |
| `fsta-ssync` | visibility=unlimited; faults=none; memory=fsta; scheduler=ssync; body=point | `GoalTerminating` | as `lights-ssync-nonrigid`, with finite-state memory (`model_fsta_ssync`, movement `.nonRigid 1`) |
| `lights-async-time` | visibility=unlimited; faults=none; memory=lights; movement=rigid; body=point | `GoalTerminating` | as `lights`, with scheduler=async→`Schedule.IsAsync` |
| `lights-async-one-axis` | visibility=unlimited; faults=none; memory=lights; frames=one-axis; body=point | `GoalTerminating` | as `lights-async-time`, with frames=one-axis→`Plane.OneAxis` and movement=non-rigid→`Plane.NonRigidMove` (δ) |
| `lights-fsync-chirality` | visibility=unlimited; faults=none; memory=lights; scheduler=fsync; frames=chirality; body=point | `GoalTerminating` | as `lights`, with scheduler=fsync→`Schedule.IsFSync`, frames=chirality→`Plane.CommonChirality` and movement=non-rigid→`Plane.NonRigidMove` (δ) |
| `fat` | visibility=unlimited; faults=none; memory=lights; movement=rigid; frames=one-axis; body=fat | `GoalFat` | body=fat→`Plane.FatConfig`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=opaque→`SeesFat` (centre-segment sight, below); faults=none→`Plane.PlaneNoFaults`; memory=lights→`Plane.LUMI`; scheduler=async→`Schedule.IsAsync`; movement=rigid→`Plane.RigidMove`; frames=one-axis→`Plane.OneAxis`; multiplicity=none→`Common.Multiplicity.none`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots` |
| `fat-fsync` | visibility=unlimited; faults=none; memory=lights; scheduler=fsync; movement=rigid; body=fat | `GoalFat` | as `fat`, with scheduler=fsync→`Schedule.IsFSync` and frames=none→`Plane.NoAgreement` |
| `crash` | visibility=unlimited; faults=crash; memory=lights; scheduler=ssync; movement=rigid; frames=compass; body=point | `GoalTerminating` | as `lights`, with faults=crash→`Plane.PlaneCrash` (f) and frames=compass→`Plane.Compass` |
| `crash-ssync` | visibility=unlimited; faults=mobility; memory=lights; scheduler=ssync; body=point | — | No assembled model. The plane assembler lacks the `mobility` fault value. |
| `crash-one-axis` | visibility=unlimited; faults=mobility; memory=lights; frames=one-axis; body=point | — | No assembled model. The plane assembler lacks the `mobility` fault value. |
| `byzantine` | visibility=unlimited; memory=lights; scheduler=ssync; movement=rigid; frames=compass; body=point | `GoalTerminating` | as `lights`, with faults=byzantine→`Plane.PlaneByzantine` (f) and frames=compass→`Plane.Compass` |

**PENDING** -- the parts that do not exist yet:

* the **model** of each variant, `model_<variant> : MobilityMatters.Formalization.Model`,
  in `MobilityMatters/Survey/MutualVisibility/<Variant>.lean` (layer 2): the
  obligations of the family (`Claims.mutual_visibility`) are statements over such
  a model;
* the **fat visibility** `SeesFat` of this file, the fat reading of the
  **opacity** axis: it belongs to the plane layer
  (`MobilityMatters/Plane/Robots.lean`), which defines only the point-robot
  reading `Plane.SeesOpaque`;
* the **epoch measure** -- the number of epochs of an asynchronous execution --
  next to `FirstTime` and `StopTime` in `MobilityMatters/Common/Goals.lean`; the
  file below has a local `EpochIndex` and `EpochTime` in the meantime.

## What is proved here

* the goal of the family **is** the specification `Specs.ReachesMutualVisibility`,
  reused rather than restated, and the visibility part of it is the temporal goal
  "from some round on, every robot sees every other one"
  (`Common.Goals.EventuallyForever`);
* the readings are ordered: `GoalTerminating` implies `GoalPermanent`, which
  implies `Goal`; the fat reading is the strongest one, `GoalFat` implies `Goal`
  (`seesFat_imp_seesOpaque`, `goalFat_imp_goal`);
* the goal of the family **is** the goal of the family "no three robots are
  collinear" (`goal_iff_noThreeCollinear`, through `Specs.seesOpaque_all_iff`);
* every goal is **satisfiable** on a trivial instance, and **none** of them is
  met by every run;
* the measures behave: the visibility time is a round by which every robot sees
  every other one, and the least such round; the colour measure is `0` for
  oblivious robots and `c` for robots with a light of `c` colours;
* the defaults agree with the survey: every variant of the family records
  `memory = lights` and `visibility = unlimited`, and no variant of the family
  records one of the four axes the family fixes itself.

The survey's results themselves -- the **Shrink** and **Contain** protocols of
[DiLuna2017Mutual], the `O(1)`-round protocol of [Sharma2016Complete], the
`O(log n)`-round protocol of [Vaidyanathan2015Log], the constant-time protocol
of [Sharma2021Constant], the fat-robot protocols of [Sharma2018Fat],
[Alsaedi2022Fat] and [Bhagat2024Fat], and the protocols tolerating faults of
[Aljohani2018Faults] -- are **not** proved here: they are statements about
*algorithms*, and the models of the variants, with their schedules, their
frames and their snapshots, are built in the layer above this one.

[DiLuna2017Mutual]: https://doi.org/10.1016/j.ic.2016.09.005
[DiLuna2014Robots]: https://doi.org/10.1007/978-3-319-11764-5_11
[Sharma2016Complete]: https://doi.org/10.1007/978-3-319-49259-9_26
[Sharma2021Constant]: https://doi.org/10.3390/a14020056
[Vaidyanathan2015Log]: https://doi.org/10.1109/IPDPS.2015.52
[Bhagat2024Fat]: https://doi.org/10.1145/3631461.3631544
[Sharma2018Fat]: https://doi.org/10.1145/3154273.3154319
[Alsaedi2022Fat]: https://doi.org/10.1007/978-3-031-38906-1_2
[Aljohani2018Faults]: https://doi.org/10.15803/ijnc.8.1_32
-/

namespace MobilityMatters.Survey.MutualVisibility

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Specs
open MobilityMatters.Formalization

variable {n : ℕ}

/-! ## The run of the robots -/

/-- The **run** of the robots: the configuration of the `n` robots in every round.
A run is what the Look–Compute–Move engine of `Common/Round.lean` produces. -/
abbrev Run (n : ℕ) := ℕ → Config n

/-! ## The goals of the family, one definition per goal variant -/

-- problem: mutual-visibility
/-- **The goal of the family `mutual-visibility`**: the robots reach a configuration in
which every robot sees every other one, and they never collide.

This is the specification of the family, `MobilityMatters.Specs.ReachesMutualVisibility`
(`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: mutual-visibility`), which is
reused here and not restated: "**Mutual visibility**: no collision ever happens, and the
robots reach a configuration in which every robot sees every other (opaque robots)". -/
def Goal (c : Run n) : Prop :=
  Specs.ReachesMutualVisibility c

/-- The robot `i` is **stopped** in the run `c` from round `t` on: it never moves again.
This is the **termination** of [DiLuna2017Mutual]: "a requirement of the Mutual
Visibility problem is that robots stop moving after they have reached a configuration in
which they all see each other" (§1.2). -/
def StoppedFrom (c : Run n) (i : Fin n) (t : ℕ) : Prop :=
  ∀ t' ≥ t, c t' i = c t i

/-- **Mutual visibility with termination**: the robots reach a configuration in which
every robot sees every other one, and they stop there for good.

This is the reading of the family in [DiLuna2017Mutual], §7: "the robots, starting from
an arbitrary configuration, have to reach a configuration in which they all see each
other, and then terminate the execution". -/
def GoalTerminating (c : Run n) : Prop :=
  (∀ t, Function.Injective (c t)) ∧
    ∃ T, (∀ i, StoppedFrom c i T) ∧ (∀ i j, i ≠ j → SeesOpaque (c T) i j)

/-- **Permanent mutual visibility**: from some round on, every robot sees every other
one, for good; the robots need not stop.

This is the weaker reading of [DiLuna2017Mutual], §1.2: "if the termination operation is
removed from the algorithms presented in this paper ..., then a weaker form of the
Mutual Visibility problem is solved, in which the robots get to permanently see each
other, but they never stop moving. That is, all obstructions are permanently removed,
but the termination condition is not met". -/
def GoalPermanent (c : Run n) : Prop :=
  (∀ t, Function.Injective (c t)) ∧
    ∃ T, ∀ t ≥ T, ∀ i j, i ≠ j → SeesOpaque (c t) i j

/-- **Fat visibility**: the robot `i` sees the robot `j` when the open segment between
their centres meets no other robot's disc.

This is the fat-robot reading of the **opacity** axis: the glossary of
`data/problems/mutual-visibility.json` says that an opaque robot "sees robot `s` only if
no third robot lies on the segment between them (for unit discs: if some segment from
`r` to `s` meets no other disc)".  The point-robot reading is `Plane.SeesOpaque`; this
one belongs to the plane layer as well (`MobilityMatters/Plane/Robots.lean`), which
defines only the point-robot reading, so it is **PENDING** there. -/
def SeesFat (c : Config n) (i j : Fin n) : Prop :=
  ∀ l, l ≠ i → l ≠ j → (openSegment ℝ (c i) (c j)) ∩ Metric.closedBall (c l) 1 = ∅

/-- **Mutual visibility of fat robots**: the discs never overlap, and every robot sees
every other one.

This is the goal of the two `fat` variants of the family: the robots are unit discs,
they may not overlap (`Plane.FatConfig`), and their visibility is `SeesFat`. -/
def GoalFat (c : Run n) : Prop :=
  (∀ t, FatConfig (c t)) ∧ ∃ T, ∀ i j, i ≠ j → SeesFat (c T) i j

/-- The **goal variants** of the family `mutual-visibility`: which of the goals above a
variant of the survey asks for. -/
inductive GoalKind (n : ℕ) where
  /-- The robots reach a configuration in which every robot sees every other one, and
  they never collide. -/
  | mutual : GoalKind n
  /-- The same, and the robots stop there for good. -/
  | mutualTerminating : GoalKind n
  /-- From some round on every robot sees every other one, for good. -/
  | mutualPermanent : GoalKind n
  /-- The discs of the fat robots never overlap, and every robot sees every other
  one. -/
  | mutualFat : GoalKind n

/-- The goal of a variant of the family, as a predicate on the run of the robots. -/
def GoalKind.holds {n : ℕ} : GoalKind n → Run n → Prop
  | .mutual, c => Goal c
  | .mutualTerminating, c => GoalTerminating c
  | .mutualPermanent, c => GoalPermanent c
  | .mutualFat, c => GoalFat c

/-- A goal of the family is **non-vacuous** when it asks for something that can fail:
the point-robot goals need at least two robots, for with one robot every robot sees
every other one whatever the robot does. -/
def GoalKind.nonVacuous {n : ℕ} : GoalKind n → Prop
  | .mutual | .mutualTerminating | .mutualPermanent | .mutualFat => 2 ≤ n

/-! ## The readings are ordered -/

/-- **Mutual visibility with termination implies mutual visibility**: the robots that
stop in a configuration in which they all see each other have reached the goal of the
family. -/
theorem goalTerminating_imp_goal {c : Run n} (h : GoalTerminating c) : Goal c := by
  obtain ⟨hinj, ⟨T, _, hsee⟩⟩ := h
  exact ⟨hinj, ⟨T, hsee⟩⟩

/-- **Permanent mutual visibility implies mutual visibility**: the robots that see each
other for good have reached the goal of the family. -/
theorem goalPermanent_imp_goal {c : Run n} (h : GoalPermanent c) : Goal c := by
  obtain ⟨hinj, ⟨T, hT⟩⟩ := h
  exact ⟨hinj, ⟨T, fun i j hij => hT T le_rfl i j hij⟩⟩

/-- **Mutual visibility with termination implies permanent mutual visibility**: the
robots that stop in a configuration in which they all see each other keep seeing each
other for good. -/
theorem goalTerminating_imp_goalPermanent {c : Run n} (h : GoalTerminating c) :
    GoalPermanent c := by
  obtain ⟨hinj, ⟨T, hstop, hsee⟩⟩ := h
  refine ⟨hinj, ⟨T, ?_⟩⟩
  intro t ht i j hij
  have ht' : c t = c T := by
    funext l
    exact hstop l t ht
  rw [ht']
  exact hsee i j hij

/-- **Mutual visibility with termination means that the run is eventually constant**:
the robots that stop in a configuration in which they all see each other never move
again, so the configuration does not change from that round on.  This is the formal
content of "the robots stop for ever" of `Common/Goals.lean`. -/
theorem goalTerminating_eventuallyConstant {c : Run n} (h : GoalTerminating c) :
    ∃ T, ∀ t ≥ T, c t = c T := by
  obtain ⟨hinj, ⟨T, hstop, _⟩⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  funext i
  exact (hstop i t ht).trans (hstop i T le_rfl).symm

/-- **Fat visibility implies point visibility**: if the segment between the centres of
two fat robots meets no other robot's disc, then it does not pass through the centre
of another robot either.  The fat reading of the **opacity** axis is thus the
stronger one. -/
theorem seesFat_imp_seesOpaque {c : Config n} {i j : Fin n} (h : SeesFat c i j) :
    SeesOpaque c i j := by
  intro l hl1 hl2
  have hne : c l ∉ (openSegment ℝ (c i) (c j)) ∩ Metric.closedBall (c l) 1 := by
    intro hh
    rw [h l hl1 hl2] at hh
    exact (Set.mem_empty_iff_false _).mp hh
  exact fun hmem => hne ⟨hmem, by simp [Metric.mem_closedBall]⟩

/-- **Mutual visibility of fat robots implies mutual visibility**: the fat robots never
collide -- their discs may not overlap -- and the fat visibility is stronger than the
point one. -/
theorem goalFat_imp_goal {c : Run n} (h : GoalFat c) : Goal c := by
  obtain ⟨hfat, ⟨T, hsee⟩⟩ := h
  refine ⟨fun t => Plane.FatConfig.injective (hfat t), ⟨T, fun i j hij => ?_⟩⟩
  exact seesFat_imp_seesOpaque (hsee i j hij)

/-- **Permanent mutual visibility** is the temporal goal "from some round on, every
robot sees every other one" of `Common/Goals.lean`, together with the condition that
the robots never collide. -/
theorem goalPermanent_iff_eventuallyForever {c : Run n} :
    GoalPermanent c ↔
      (∀ t, Function.Injective (c t)) ∧
        EventuallyForever c (fun cfg => ∀ i j, i ≠ j → SeesOpaque cfg i j) := by
  constructor
  · rintro ⟨hinj, ⟨T, hT⟩⟩
    refine ⟨hinj, ⟨T, fun t ht => ?_⟩⟩
    intro i j hij
    exact hT t ht i j hij
  · rintro ⟨hinj, ⟨T, hT⟩⟩
    refine ⟨hinj, ⟨T, fun t ht => ?_⟩⟩
    exact hT t ht

/-- The visibility part of the goal of the family -- the robots reach a configuration in
which they all see each other -- is the temporal goal "the predicate holds in at least
one round" of `Common/Goals.lean`. -/
theorem visibility_iff_eventually {c : Run n} :
    (∃ T, ∀ i j, i ≠ j → SeesOpaque (c T) i j) ↔
      Eventually c (fun cfg => ∀ i j, i ≠ j → SeesOpaque cfg i j) := by
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨T, fun i j hij => hT i j hij⟩
  · rintro ⟨T, hT⟩
    exact ⟨T, fun i j hij => hT i j hij⟩

/-- In a configuration, every robot sees every other one exactly when **no three
robots are collinear**, in the sense that no robot lies strictly between two others:
this is the reformulation of the survey's statement ("they must reach a configuration in
which no three are collinear"), and it is `Specs.seesOpaque_all_iff`. -/
theorem seesOpaque_iff_noThreeCollinear {cfg : Config n} :
    (∀ i j, i ≠ j → SeesOpaque cfg i j) ↔
      ∀ (i j l : Fin n), i ≠ j → l ≠ i → l ≠ j →
        cfg l ∉ openSegment ℝ (cfg i) (cfg j) :=
  Specs.seesOpaque_all_iff cfg

/-- **Mutual visibility means that no three robots are collinear**. -/
theorem goal_iff_noThreeCollinear {c : Run n} :
    Goal c ↔ (∀ t, Function.Injective (c t)) ∧
      ∃ T, ∀ (i j l : Fin n), i ≠ j → l ≠ i → l ≠ j →
        c T l ∉ openSegment ℝ (c T i) (c T j) := by
  constructor
  · rintro ⟨hinj, ⟨T, hT⟩⟩
    refine ⟨hinj, ⟨T, ?_⟩⟩
    intro i j l hij hli hlj
    exact (seesOpaque_iff_noThreeCollinear (cfg := c T)).1 hT i j l hij hli hlj
  · rintro ⟨hinj, ⟨T, h⟩⟩
    refine ⟨hinj, ⟨T, fun i j hij => ?_⟩⟩
    exact (seesOpaque_iff_noThreeCollinear (cfg := c T)).2 h i j hij

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The **run** of the robots of an execution of the Look–Compute–Move engine, when the
positions of the system are points of the plane.  The hypothesis `hpos` says that the
positions of the system are points of the plane; for the plane's own system
(`Plane.planeSystem`, in `Plane/LCM.lean`) it holds by definition, and the goal layer
does not depend on that file. -/
def planeRun {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (hpos : sys.Pos = P) : Run n :=
  fun t i => Eq.mpr hpos.symm ((e.conf t i).1.1)

/-- The goal of the family, read on an execution of the Look–Compute–Move engine whose
positions are points of the plane. -/
def ExecGoal {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (hpos : sys.Pos = P) : Prop :=
  Goal (planeRun e hpos)

/-! ## The measures -/

/-- The configuration in which **every robot sees every other one**: no robot lies
strictly between two others, that is, no three robots are collinear. -/
def AllSeeEachOther (cfg : Config n) : Prop :=
  ∀ i j, i ≠ j → SeesOpaque cfg i j

/-- The **time** of the family: the first round in which every robot sees every other
one.  The survey's measure `time` is "rounds (FSYNC, SSYNC) or epochs (ASYNC) until
the task is done"; for the round-based schedulers this is the time of first success of
`Common/Goals.lean`, and the survey writes "finite" when only the solvability of the
task is known. -/
noncomputable abbrev VisibilityTime (c : Run n) (h : ∃ t, AllSeeEachOther (c t)) : ℕ :=
  Measures.firstTime (P := AllSeeEachOther) (c := c) h

/-- In the round of the visibility time, every robot sees every other one. -/
theorem visibilityTime_spec {c : Run n} {h : ∃ t, AllSeeEachOther (c t)} :
    AllSeeEachOther (c (VisibilityTime c h)) :=
  Measures.firstTime_spec (P := AllSeeEachOther) (c := c) (h := h)

/-- The visibility time is the least round by which every robot sees every other one. -/
theorem visibilityTime_le {c : Run n} {h : ∃ t, AllSeeEachOther (c t)} {t : ℕ}
    (ht : AllSeeEachOther (c t)) : VisibilityTime c h ≤ t :=
  Measures.firstTime_le (P := AllSeeEachOther) (c := c) (h := h) ht

/-- The visibility time of a run in which the robots already see each other in round
`0` is `0`. -/
theorem visibilityTime_eq_zero {c : Run n} {h : ∃ t, AllSeeEachOther (c t)}
    (h0 : AllSeeEachOther (c 0)) : VisibilityTime c h = 0 :=
  (Measures.firstTime_eq_zero_iff (P := AllSeeEachOther) (c := c) (h := h)).2 h0

/-- An **index of epochs** for the rounds of a run: `ep t` is the number of epochs that
are over when round `t` begins.  Under FSYNC and SSYNC the epochs are the rounds
themselves; under ASYNC an epoch is an interval of time in which every robot completes
one cycle, and the relation between the epochs of an asynchronous schedule and the
rounds of the Look–Compute–Move engine is left to the domain layer. -/
abbrev EpochIndex := Measures.EpochIndex

/-- The **epoch time**: the number of epochs the algorithm needs.  This is the measure
`time` of the variants whose scheduler is ASYNC ([Sharma2021Constant] measures its
`O(1)`-epoch protocol in epochs). -/
noncomputable abbrev EpochTime (c : Run n) (h : ∃ t, AllSeeEachOther (c t))
    (ep : ℕ → ℕ) : ℕ :=
  Measures.epochTime ep (P := AllSeeEachOther) (c := c) h

/-- The **colours** measure of the family: the number of colours of the light that each
robot carries; `0` for **oblivious** robots, which have no light at all.  The survey
records it as "colours of the light per robot (0 for oblivious robots)"; the general
measure of the shared layer is `Common.colours` (the number of colours of the light
*type*), of `MobilityMatters/Common/Memory.lean`. -/
abbrev Colours (m : Plane.LightModel) (c : ℕ) : ℕ :=
  Common.Lights.colours (Common.LightAccess.ofPlane m) c

/-- Oblivious robots have no light: the colour measure is `0`. -/
theorem colours_oblivious (c : ℕ) : Colours Plane.OBLOT c = 0 :=
  Common.Lights.colours_ofPlane_oblivious c

/-- A robot that carries a light has one colour for each colour of the light. -/
theorem colours_of_light {c : ℕ} {m : Plane.LightModel} (hm : m.own || m.others) :
    Colours m c = c := by
  rw [Colours, Common.Lights.colours_ofPlane]
  simp [hm]

/-- The robots of the family carry a light: they are the **luminous** robots of
[DiLuna2017Mutual]. -/
theorem colours_lights (c : ℕ) : Colours Plane.LUMI c = c :=
  colours_of_light (by simp [Plane.LUMI])

/-! ## The defaults of the family -/

/-- The **default value of every axis** of the model `mobile-robots-in-the-plane`: the
value an axis takes for a variant of the family that the survey does not record it for.
These are the level-0 values of the axes: `body = fat`, `scheduler = async`,
`memory = oblivious`, `frames = none`, `movement = non-rigid`,
`multiplicity = none`, `visibility = limited`, `opacity = opaque`,
`faults = byzantine`, `algorithm = deterministic`, `ids = anonymous`. -/
def defaultAssumptions : Assumptions :=
  [("algorithm", "deterministic"), ("body", "fat"), ("faults", "byzantine"),
    ("frames", "none"), ("ids", "anonymous"), ("memory", "oblivious"),
    ("movement", "non-rigid"), ("multiplicity", "none"), ("opacity", "opaque"),
    ("scheduler", "async"), ("visibility", "limited")]

/-- The assumptions the family **fixes** for every variant: the axes that no variant of
the family records, because the family's own statement fixes them.  The robots are
**opaque** (the survey's statement), **anonymous** and **deterministic**, and they have
**no multiplicity detection** (the glossary: "otherwise robots remember nothing"). -/
def fixedAssumptions : Assumptions :=
  [("algorithm", "deterministic"), ("ids", "anonymous"), ("multiplicity", "none"),
    ("opacity", "opaque")]

/-- The **axes the family ignores**: the survey's `ignore_axes` for
`data/problems/mutual-visibility.json` is the empty list -- the family records every
axis of the model in at least one variant. -/
def ignoredAxes : List String := []

/-- The default assumptions of the family record nothing on the axes the family
ignores: those are fixed by the family's statement, not by the variant. -/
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

/-! ## The trivial instances -/

/-- The **origin** of the plane. -/
def ptOrigin : P := !₂[0, 0]

/-- The point one unit to the east of the origin. -/
def ptEast1 : P := !₂[1, 0]

/-- The point two units to the east of the origin: the touching distance of two fat
robots. -/
def ptEast2 : P := !₂[2, 0]

/-- The point four units to the east of the origin. -/
def ptEast4 : P := !₂[4, 0]

/-- The distance between the origin and the point `d` units to the east of it. -/
theorem dist_origin_east (d : ℝ) : dist ptOrigin (!₂[d, 0] : P) = |d| := by
  simp only [ptOrigin]
  have h2 : dist (!₂[0, 0] : P) (!₂[d, 0] : P) ^ 2 = (d : ℝ) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    norm_num
  have h0 : 0 ≤ dist (!₂[0, 0] : P) (!₂[d, 0] : P) := dist_nonneg
  nlinarith [sq_abs d, abs_nonneg d,
    sq_nonneg (dist (!₂[0, 0] : P) (!₂[d, 0] : P) - |d|)]

/-- The distance between a point `q` and the point `d` units to the east of it. -/
theorem dist_add_east (q : P) (d : ℝ) : dist (q + (!₂[d, 0] : P)) q = |d| := by
  rw [dist_eq_norm, add_sub_cancel_left]
  have h2 : ‖(!₂[d, 0] : P)‖ ^ 2 = (d : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    norm_num
  have h3 : ‖(!₂[d, 0] : P)‖ ^ 2 = |d| ^ 2 := by rw [h2, sq_abs]
  have h4 : 0 ≤ ‖(!₂[d, 0] : P)‖ := norm_nonneg _
  have h5 : 0 ≤ |d| := abs_nonneg d
  nlinarith

/-- The origin is the point `d` units to the east of itself. -/
theorem add_origin_east (d : ℝ) : ptOrigin + (!₂[d, 0] : P) = !₂[d, 0] := by
  simp only [ptOrigin]
  ext i
  fin_cases i <;> simp

/-- The point four units to the east of the origin is two units to the east of the
point two units to the east of the origin. -/
theorem add_eastTwo_eastTwo : ptEast2 + (!₂[2, 0] : P) = ptEast4 := by
  simp only [ptEast2, ptEast4]
  have h : (2 : ℝ) + 2 = 4 := by norm_num
  ext i
  fin_cases i <;> simp [h]

/-- The distance between the origin and the point one unit to the east of it. -/
theorem dist_origin_eastOne : dist ptOrigin ptEast1 = 1 := by
  simp only [ptEast1]
  rw [dist_origin_east, abs_of_nonneg (by norm_num)]

/-- The distance between the origin and the point two units to the east of it. -/
theorem dist_origin_eastTwo : dist ptOrigin ptEast2 = 2 := by
  simp only [ptEast2]
  rw [dist_origin_east, abs_of_nonneg (by norm_num)]

/-- The distance between the origin and the point four units to the east of it. -/
theorem dist_origin_eastFour : dist ptOrigin ptEast4 = 4 := by
  simp only [ptEast4]
  rw [dist_origin_east, abs_of_nonneg (by norm_num)]

/-- The distance between the points two and four units to the east of the origin. -/
theorem dist_eastTwo_eastFour : dist ptEast2 ptEast4 = 2 := by
  have h : ptEast4 = ptEast2 + (!₂[2, 0] : P) := add_eastTwo_eastTwo.symm
  rw [dist_comm, h, dist_add_east, abs_of_nonneg (by norm_num)]

/-- The origin and the point one unit to the east of it are two different points. -/
theorem origin_ne_eastOne : ptOrigin ≠ ptEast1 := by
  intro h
  have h0 := congrArg (fun p : P => p 0) h
  simp [ptOrigin, ptEast1] at h0

/-- The origin and the point two units to the east of it are two different points. -/
theorem origin_ne_eastTwo : ptOrigin ≠ ptEast2 := by
  intro h
  have h0 := congrArg (fun p : P => p 0) h
  simp [ptOrigin, ptEast2] at h0

/-- Two robots: the first at `p`, the second at `q`. -/
def twoRobots (p q : P) : Config 2 :=
  fun i => if i.val = 0 then p else q

/-- Three robots: the first at `p`, the second at `q`, the third at `r`. -/
def threeRobots (p q r : P) : Config 3 :=
  fun i => if i.val = 0 then p else if i.val = 1 then q else r

/-- The point one unit to the east of the origin lies **between** the origin and the
point two units to the east of it: it hides the origin from the point two units to the
east of it. -/
theorem eastOne_mem_openSegment : ptEast1 ∈ openSegment ℝ ptOrigin ptEast2 := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [ptOrigin, ptEast1, ptEast2]
  ext i
  fin_cases i <;> simp

/-- The point two units to the east of the origin lies **between** the origin and the
point four units to the east of it. -/
theorem eastTwo_mem_openSegment : ptEast2 ∈ openSegment ℝ ptOrigin ptEast4 := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [ptOrigin, ptEast2, ptEast4]
  ext i
  fin_cases i
  all_goals simp
  all_goals norm_num

/-- A run in which the robots stand still for ever: the two robots at `p` and `q`. -/
def stillRun (p q : P) : Run 2 := constRun (twoRobots p q)

/-- A run in which three robots stand on a line, one unit apart: the middle one hides
the others from each other. -/
def hiddenRun : Run 3 := constRun (threeRobots ptOrigin ptEast1 ptEast2)

/-- A run in which three **fat** robots stand on a line, two units apart: the middle
one hides the others from each other. -/
def hiddenFatRun : Run 3 := constRun (threeRobots ptOrigin ptEast2 ptEast4)

/-- A run of two robots that never stop: the first walks along the `x`-axis, the second
stands at `(0, 5)`.  The two robots see each other for good -- with two robots there is
no third one to hide anything -- but they never stop. -/
def movingRun : Run 2 := fun t i => if i.val = 0 then !₂[(t : ℝ), 0] else !₂[0, 5]

/-! ## Sanity: the goals can be met, and they are not trivial -/

/-- Two robots at `p` and `q` see each other: with two robots there is no third one to
hide anything. -/
theorem twoRobots_seeEachOther {p q : P} : AllSeeEachOther (twoRobots p q) := by
  intro i j hij l hl1 hl2
  have hval : i.val ≠ j.val := fun hv => hij (Fin.val_injective hv)
  have hl : l.val = i.val ∨ l.val = j.val := by omega
  rcases hl with hl | hl
  · exact absurd (Fin.val_injective hl) hl1
  · exact absurd (Fin.val_injective hl) hl2

/-- Two fat robots at `p` and `q` see each other: with two robots there is no third
disc to block the line of sight. -/
theorem twoRobots_seeEachOtherFat {p q : P} {i j : Fin 2} (hij : i ≠ j) :
    SeesFat (twoRobots p q) i j := by
  intro l hl1 hl2
  have hval : i.val ≠ j.val := fun hv => hij (Fin.val_injective hv)
  have hl : l.val = i.val ∨ l.val = j.val := by omega
  rcases hl with hl | hl
  · exact absurd (Fin.val_injective hl) hl1
  · exact absurd (Fin.val_injective hl) hl2

/-- Two robots at `p` and `q` are at two different points. -/
theorem twoRobots_injective {p q : P} (hpq : p ≠ q) : Function.Injective (twoRobots p q) := by
  intro i j hij
  by_cases hi : i.val = 0
  · by_cases hj : j.val = 0
    · exact Fin.ext (by omega)
    · simp [twoRobots, hi, hj] at hij
      exact (hpq hij).elim
  · by_cases hj : j.val = 0
    · simp [twoRobots, hi, hj] at hij
      exact (hpq hij.symm).elim
    · exact Fin.ext (by omega)

/-- **Mutual visibility is satisfiable**: two robots, one unit apart, see each other. -/
theorem goal_stillRun : Goal (stillRun ptOrigin ptEast1) := by
  refine ⟨?_, ⟨0, ?_⟩⟩
  · intro t i j hij
    exact twoRobots_injective origin_ne_eastOne hij
  · intro i j hij
    exact twoRobots_seeEachOther i j hij

/-- **Mutual visibility with termination is satisfiable**: the two robots that see each
other stop there for good. -/
theorem goalTerminating_stillRun : GoalTerminating (stillRun ptOrigin ptEast1) := by
  obtain ⟨hinj, ⟨T, hsee⟩⟩ := goal_stillRun
  refine ⟨hinj, ⟨0, ?_, hsee⟩⟩
  intro i t' ht'
  rfl

/-- **Permanent mutual visibility is satisfiable**: the two robots that see each other
keep seeing each other for good. -/
theorem goalPermanent_stillRun : GoalPermanent (stillRun ptOrigin ptEast1) := by
  obtain ⟨hinj, ⟨T, hsee⟩⟩ := goal_stillRun
  refine ⟨hinj, ⟨0, ?_⟩⟩
  intro t ht i j hij
  exact hsee i j hij

/-- **Mutual visibility of fat robots is satisfiable**: two fat robots that touch each
other -- two units apart -- see each other. -/
theorem goalFat_stillFatRun : GoalFat (constRun (twoRobots ptOrigin ptEast2)) := by
  refine ⟨?_, ⟨0, ?_⟩⟩
  · intro t i j hij
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · exact absurd (Fin.ext (by omega)) hij
      · simp [constRun, twoRobots, hi, hj]
        rw [dist_origin_eastTwo]
    · by_cases hj : j.val = 0
      · simp [constRun, twoRobots, hi, hj]
        rw [dist_comm, dist_origin_eastTwo]
      · exact absurd (Fin.ext (by omega)) hij
  · intro i j hij
    exact twoRobots_seeEachOtherFat hij

/-- **Mutual visibility is not trivial**: three robots on a line, one unit apart, do
not see each other: the middle one hides the others. -/
theorem not_goal_of_hidden : ¬ Goal hiddenRun := by
  rintro ⟨_, ⟨T, hT⟩⟩
  have h' : ptEast1 ∉ openSegment ℝ ptOrigin ptEast2 := by
    simpa [hiddenRun, constRun, threeRobots] using
      hT 0 2 (by decide : (0 : Fin 3) ≠ 2) 1 (by decide : (1 : Fin 3) ≠ 0)
        (by decide : (1 : Fin 3) ≠ 2)
  exact h' eastOne_mem_openSegment

/-- **Mutual visibility with termination is not trivial** either: the run in which the
robots are hidden never reaches the goal. -/
theorem not_goalTerminating_of_hidden : ¬ GoalTerminating hiddenRun :=
  fun h => not_goal_of_hidden (goalTerminating_imp_goal h)

/-- **Permanent mutual visibility is not trivial** either. -/
theorem not_goalPermanent_of_hidden : ¬ GoalPermanent hiddenRun :=
  fun h => not_goal_of_hidden (goalPermanent_imp_goal h)

/-- **Mutual visibility of fat robots is not trivial**: three fat robots on a line, two
units apart, do not see each other: the disc of the middle one blocks the line of
sight. -/
theorem not_goalFat_of_hiddenFat : ¬ GoalFat hiddenFatRun := by
  rintro ⟨_, ⟨T, hT⟩⟩
  have h' : (openSegment ℝ ptOrigin ptEast4) ∩ Metric.closedBall ptEast2 1 = ∅ := by
    simpa [hiddenFatRun, constRun, threeRobots] using
      hT 0 2 (by decide : (0 : Fin 3) ≠ 2) 1 (by decide : (1 : Fin 3) ≠ 0)
        (by decide : (1 : Fin 3) ≠ 2)
  have hne : ptEast2 ∈ (openSegment ℝ ptOrigin ptEast4) ∩ Metric.closedBall ptEast2 1 :=
    ⟨eastTwo_mem_openSegment, by simp [Metric.mem_closedBall]⟩
  rw [h'] at hne
  exact hne

/-- **Mutual visibility is not trivial** in the other direction either: two robots at
the same point collide, and a collision is forbidden. -/
theorem not_goal_of_collision : ¬ Goal (constRun (twoRobots ptOrigin ptOrigin)) := by
  rintro ⟨hinj, _⟩
  have h : (constRun (twoRobots ptOrigin ptOrigin)) 0 0 = (constRun (twoRobots ptOrigin ptOrigin)) 0 1 := by
    rfl
  exact absurd (hinj 0 h) (by decide : (0 : Fin 2) ≠ 1)

/-- The two readings of the goal are different: the robots that see each other for
good but never stop meet the goal of the family and the permanent reading of it, but
not the reading with termination. -/
theorem movingRun_goal : Goal movingRun := by
  refine ⟨?_, ⟨0, ?_⟩⟩
  · intro t i j hij
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · exact Fin.ext (by omega)
      · simp [movingRun, hi, hj] at hij
    · by_cases hj : j.val = 0
      · simp [movingRun, hi, hj] at hij
      · exact Fin.ext (by omega)
  · intro i j hij l hl1 hl2
    have hval : i.val ≠ j.val := fun hv => hij (Fin.val_injective hv)
    have hl : l.val = i.val ∨ l.val = j.val := by omega
    rcases hl with hl | hl
    · exact absurd (Fin.val_injective hl) hl1
    · exact absurd (Fin.val_injective hl) hl2

/-- The run in which the robots never stop does not meet the goal with termination. -/
theorem not_goalTerminating_of_moving : ¬ GoalTerminating movingRun := by
  rintro ⟨_, ⟨T, hstop, _⟩⟩
  have h' : movingRun (T + 1) 0 ≠ movingRun T 0 := by
    intro hh
    have hh0 := congrArg (fun p : P => p 0) hh
    simp [movingRun] at hh0
  exact h' (hstop 0 (T + 1) (by omega))

end MobilityMatters.Survey.MutualVisibility
