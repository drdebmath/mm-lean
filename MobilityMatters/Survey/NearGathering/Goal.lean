module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.Claims.NearGathering
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Plane.Robots
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are the
files `*Model.lean` in `MobilityMatters/Survey/NearGathering/`.
-/

/-!
# Near-gathering: the goal of the family, its measures and its defaults

The survey's family `near-gathering` asks `n` **robots** in the plane to come
**close** to one another without ever **colliding**.  Each robot sees only the
robots within its **visibility radius** `V`; the **visibility graph** of the start
-- two robots joined by an edge when they are within distance `V` of each other --
is **connected**; and the robots must reach a configuration in which every robot
sees all the others, while no two of them are ever at the same point
([Pagli2015Near], §2, Definition 1; the survey's statement in
`data/problems/near-gathering.json`).

Near-gathering is a **relaxation of gathering** (the survey's `derived_from`:
"Gathering requires a common point; near-gathering only requires being close, but
forbids collisions. It is used as a first phase before forming patterns").  The
two goals are *not* the same: the robots need not meet, and they must not -- the
`not_gathers_of_goal` and `not_goal_of_gathers` lemmas below check that the two
readings exclude each other.

This file fixes the goal of the family **once**, together with its **measures**,
its **defaults** and the **instances** it is about.  It is built on

* `MobilityMatters.Common.Goals`, the temporal vocabulary shared by every model
  (`Eventually`, `FirstTime`);
* `MobilityMatters.Common.Round`, the Look--Compute--Move engine, whose
  executions are the runs the goal is stated about (`Execution`);
* the **spec predicate** of the family, `Specs.NearGathers`
  (`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: near-gathering`),
  which is reused rather than restated.

## The goal

The family has **one goal**, and both of its variants ask for it: no collision
ever, and eventually every robot sees all the others.

| variant | the goal | the Lean definition |
|---|---|---|
| `async-one-axis` (the standard variant) | near-gathering | `Goal` |
| `ssync-disoriented` | near-gathering | `Goal` |

What differs between the two variants is the *model* -- the scheduler and the
frames -- and not the goal; `Variant.goal` is the goal of a variant, and it is the
family's `Goal` in both cases.

## The measures

* **Time**: "rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task is done;
  "finite" when only solvability is known" (`near-gathering.json`, `measures`).
  The round-based measure is `NearGatheringTime`, the first round at which every
  robot is within the visibility radius of every other one.  The **epoch** measure
  of the asynchronous scheduler is **PENDING**: it belongs to
  `MobilityMatters/Common/Goals.lean`, next to `FirstTime` and `StopTime`, and it
  needs the epoch index of an execution, which is **PENDING** in
  `MobilityMatters/Plane/LCM.lean`.  The result of [Pagli2015Near] is "finite",
  that is, the measure is finite -- which is `exists_mutualVisibility` below --
  and the bound of [Castenow2022Unifying] is `O(Δ₀²)` **epochs**, where `Δ₀` is
  the **diameter** of the start (`diameter` below).
* **Colours**: "colours of the light per robot (0 for oblivious robots)".  This is
  the measure `colours` of `MobilityMatters/Common/Memory.lean` (`Common.colours`,
  the number of colours of the light type), counted the way the survey counts it:
  **no colour** for an oblivious robot, whose light is trivial.  The robots of
  both variants are oblivious (`Plane.OBLOT`), and the survey records 0 colours
  for both of their results.

## The variants, and the Lean component of each assumption

The second column is what the survey's data records for the variant
(`data/problems/near-gathering.json`); the axes it does not mention are the
**defaults** of the family, listed below.  The last column gives, for every
axis, the Lean component that realises the value: an existing definition of
`Common`, `Plane` or `Specs`, or **PENDING** with the file it will come from.
The parameters a component needs are written next to it: `Plane.SeesLimited`
needs the visibility radius `V`, `Plane.NonRigidMove` needs the minimum move
`δ > 0`, and the model of the variant needs the visibility radius, the diameter
`Δ₀` of the start and the minimum distance `δ` of a non-rigid move.

| variant | assumptions recorded by the survey | Lean components |
|---|---|---|
| `async-one-axis` | body=point; faults=none; frames=one-axis; opacity=transparent | goal→`Goal`; body=point→`Plane.PointConfig`; scheduler=async→`Schedule.IsAsync`; memory=oblivious→`Plane.OBLOT`; frames=one-axis→`Plane.OneAxis`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=limited→`Plane.SeesLimited` (V); opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; the model of the variant→**PENDING** `MobilityMatters/Survey/NearGathering/Models/AsyncOneAxis.lean` |
| `ssync-disoriented` | body=point; faults=none; opacity=transparent; scheduler=ssync | goal→`Goal`; scheduler=ssync→`Schedule.IsSSync`; frames=none→`Plane.NoAgreement`; the other axes as in `async-one-axis`; the model of the variant→**PENDING** `MobilityMatters/Survey/NearGathering/Models/SsyncDisoriented.lean` |

The generated models for both variants are pending. The following readings
record the assumptions to use when instantiating the plane assembler.

## MODEL_NOTES

* `async-one-axis` ([Pagli2015Near], §2 pp. 4–6, Theorem 4 p. 22 and
  Corollary 5 p. 23). The robots are anonymous, identical, oblivious and silent,
  with unknown team size and no faults. Look is instantaneous under ASYNC.
  Moves are non-rigid with an unknown minimum advance `δ > 0`. Robots agree
  on the direction of one axis, with reflection about that axis allowed. The
  viewing radius `V` is known. Multiplicity detection is unnecessary. Robots
  start idle at distinct points. Assumption 1 requires
  `(VisibilityGraph (V - σ) start).Connected` for a small `σ > 0`, and robots
  know `D = V - σ` or a lower bound on it. The survey's `Instance` encodes
  connectivity at `V`. Admission or the result's start class must carry the
  stronger connectivity requirement. Definition 1 requires termination within
  a disk of prescribed radius `ε`, with distinct final positions. Collision
  freedom throughout execution is a property of the protocol. The survey
  records finite completion time.
* `ssync-disoriented` ([Castenow2022Unifying], §§1–2 pp. 23:2–3, 23:6–7 and
  Theorem 18 p. 23:12). The paper works in Euclidean space. The survey uses the
  plane. The robots are anonymous and oblivious, without multiplicity detection
  or faults. Under fair SSYNC, moves are rigid and each robot's frame can be
  independently rotated or inverted in each round. The start consists of
  distinct points connected in `VisibilityGraph V`. The model must use the
  viewing range `V + τ`, with `0 < τ ≤ 2 * V / 3`, and keep `V` as the
  connectivity range. The formal goal in §2 has the stronger diameter bound
  `diam(t₀) ≤ c_ng * V` with `0 ≤ c_ng ≤ 1/2`, requires positions to stay
  fixed after `t₀`, and requires robots to detect completion within one epoch
  under SSYNC. Theorem 18's construction gives final diameter at most `τ`.
  The time bound is measured in epochs using `EpochsBetween`, with the
  initial diameter `Δ₀` read through `ModelWithDelta0`.

`GoalTerminating` adds eventual stationarity to the family goal. It is a
predicate on configurations sampled at natural-number times. An execution
model must supply the paper-specific final radius, the robots' detection of
termination, and any collision condition between samples.

| Source | Lean declaration | Status |
|---|---|---|
| [Pagli2015Near], Definition 1 p. 5 and [Castenow2022Unifying], §2 p. 23:7 | `GoalTerminating` | DEFINED (collision-free terminating survey goal at radius `V`) |
| #295, terminating goal contract | `goalTerminating_goal`, `goalTerminating_of_twoRobots`, `not_goalTerminating_of_threeInARow` | PROVED |
| [Pagli2015Near], Corollary 5 p. 23 and [Castenow2022Unifying], Theorem 18 p. 23:12 | survey obligations | STATED ONLY (NO MODEL) |

## What is proved here

* the goal of the family **is** the spec predicate `Specs.NearGathers`, and it
  splits into the two halves the survey's statement names: no collision ever, and
  mutual visibility at some round;
* the goal is the temporal goal of `Common/Goals.lean` "at some round, every
  robot is within the visibility radius of every other one";
* at the end of a near-gathering run the **visibility graph is complete**: every
  robot sees every other one;
* near-gathering and gathering **exclude each other**;
* the time measure is the first success, and it is finite for every run that
  near-gathers; the **diameter** of a configuration -- the `Δ₀` of
  [Castenow2022Unifying] -- bounds every distance;
* the colour measure counts **no colour** for the oblivious robots of the family;
* the **standard values** of the family are the ones the survey records for the
  standard variant, together with the defaults, and they mention **every axis**
  of the model: the family ignores no axis;
* **sanity**: the goal is satisfiable on a trivial instance -- two robots a unit
  apart, within the visibility radius -- and it is **not** trivially true: three
  robots in a row, one unit apart, with the ends two units apart, never
  near-gather when the visibility radius is one and the robots do not move.

[Pagli2015Near]: https://arxiv.org/abs/1505.07168
[Castenow2022Unifying]: https://arxiv.org/abs/2206.07567
-/

namespace MobilityMatters.Survey.NearGathering

open MobilityMatters.Common (System Algorithm Execution Configuration)
open MobilityMatters.Plane (Config P SeesLimited)
open MobilityMatters.Specs
open MobilityMatters.Goals
open MobilityMatters.Formalization (Assumptions)

variable {n : ℕ}

/-! ## The goal of the family -/

/-- **Near-gathering** with visibility radius `V`: no collision ever, and eventually
every robot sees all the others.

This is the goal of the survey's family `near-gathering`, and it is the spec
predicate `Specs.NearGathers` of `MobilityMatters/Specs/Plane.lean` (tagged
`-- problem: near-gathering`), which the survey's statement fixes: "Robots with
limited visibility, each seeing only the robots within its **visibility radius**
`V`, start at distinct points whose **visibility graph** ... is connected. They
must reach a configuration in which every robot sees all others, without a
**collision** (two robots at the same point) ever happening."

Both variants of the family ask for this one goal; what differs between them is
the model -- the scheduler and the frames -- and not the goal. -/
def Goal (V : ℝ) (c : ℕ → Config n) : Prop :=
  Specs.NearGathers V c

/-- The goal of the family is the two halves the survey's statement names: **no
collision ever**, and **mutual visibility** at some round. -/
theorem goal_iff_noCollision_and_mutualVisibility {c : ℕ → Config n} (V : ℝ) :
    Goal V c ↔
      (∀ t, Function.Injective (c t)) ∧ (∃ T, ∀ i j, dist (c T i) (c T j) ≤ V) :=
  Iff.rfl

/-- Collision-free near-gathering with eventual stationarity. At some round
all pairwise distances are at most `V`, and every subsequent configuration
equals the configuration at that round. -/
def GoalTerminating (V : ℝ) (c : ℕ → Config n) : Prop :=
  (∀ t, Function.Injective (c t)) ∧
    ∃ T, (∀ i j, dist (c T i) (c T j) ≤ V) ∧ ∀ t ≥ T, c t = c T

/-- A terminating near-gathering run meets the survey goal. -/
theorem goalTerminating_goal {V : ℝ} {c : ℕ → Config n} (h : GoalTerminating V c) :
    Goal V c := by
  obtain ⟨hinj, T, hclose, _⟩ := h
  exact ⟨hinj, T, hclose⟩

/-- The goal of the family is the temporal goal of `Common/Goals.lean`: **at some
round, every robot is within the visibility radius of every other one**. -/
theorem goal_iff_eventually {c : ℕ → Config n} (V : ℝ) :
    Goal V c ↔
      (∀ t, Function.Injective (c t)) ∧
        Eventually c (fun cfg => ∀ i j, dist (cfg i) (cfg j) ≤ V) := by
  constructor
  · rintro ⟨hinj, ⟨T, hT⟩⟩
    exact ⟨hinj, T, hT⟩
  · rintro ⟨hinj, ⟨T, hT⟩⟩
    exact ⟨hinj, T, hT⟩

/-- **No collision ever**: a run that near-gathers has two robots at the same
point in no round at all.  This is the half of the goal that gathering cannot
ask for. -/
theorem goal_noCollision {c : ℕ → Config n} {V : ℝ} (h : Goal V c) :
    ∀ t, Function.Injective (c t) :=
  h.1

/-- **Mutual visibility**: at some round, every robot is within the visibility
radius of every other one.  With **limited visibility** this says exactly that
every robot *sees* all the others, which is the survey's wording of the goal. -/
theorem goal_mutualVisibility {c : ℕ → Config n} {V : ℝ} (h : Goal V c) :
    ∃ T, ∀ i j, i ≠ j → SeesLimited V (c T) i j := by
  obtain ⟨T, hT⟩ := h.2
  exact ⟨T, fun i j _ => hT i j⟩

/-! ## The visibility graph -/

/-- The **visibility graph** of a configuration: two robots are joined by an edge
when they are within distance `V` of each other -- they are **neighbours**.  The
survey's statement requires this graph of the start to be **connected**. -/
def VisibilityGraph (V : ℝ) (c : Config n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => dist (c i) (c j) ≤ V

/-- Two robots are **neighbours** in the visibility graph when they are within the
visibility radius of each other. -/
theorem visibilityGraph_adj {c : Config n} (V : ℝ) (i j : Fin n) :
    (VisibilityGraph V c).Adj i j ↔ i ≠ j ∧ dist (c i) (c j) ≤ V := by
  rw [VisibilityGraph, SimpleGraph.fromRel_adj]
  simp [dist_comm]

/-- **At the end of a near-gathering run the visibility graph is complete**: every
robot sees every other one, which is the survey's wording of the goal. -/
theorem goal_visibilityGraph_complete {c : ℕ → Config n} {V : ℝ} (h : Goal V c) :
    ∃ T, ∀ i j, i ≠ j → (VisibilityGraph V (c T)).Adj i j := by
  obtain ⟨T, hT⟩ := h.2
  refine ⟨T, fun i j hij => ?_⟩
  rw [visibilityGraph_adj]
  exact ⟨hij, hT i j⟩

/-! ## The variants of the family -/

/-- The **variants** of the survey's family `near-gathering`: the two settings it
records.  They differ in their assumptions, not in their goal. -/
inductive Variant where
  /-- "ASYNC, limited visibility, one common axis": the standard variant. -/
  | asyncOneAxis : Variant
  /-- "SSYNC, limited visibility, disoriented". -/
  | ssyncDisoriented : Variant
  deriving DecidableEq, Repr

/-- The assumptions the survey records for a variant of the family: they are the
ones of the generated file `MobilityMatters/Formalization/Claims.lean`. -/
def Variant.assumptions : Variant → Assumptions
  | .asyncOneAxis => Claims.near_gathering.assumptions_async_one_axis
  | .ssyncDisoriented => Claims.near_gathering.assumptions_ssync_disoriented

/-- The goal of a variant of the family: **the same goal in both variants**, the
goal of the family. -/
def Variant.goal {n : ℕ} (_v : Variant) (V : ℝ) (c : ℕ → Config n) : Prop :=
  Goal V c

/-- The goal of every variant of the family is the goal of the family. -/
theorem Variant.goal_eq {n : ℕ} (_v : Variant) (V : ℝ) (c : ℕ → Config n) :
    _v.goal V c = Goal V c :=
  rfl

/-! ## The instances -/

/-- An **instance** of near-gathering: `n` robots start at **distinct** points of
the plane, the **visibility radius** is `V > 0`, and the **visibility graph** of
the start is **connected**.

The connectedness of the start is the condition the survey's statement puts on
the start, and the one that makes the task solvable: from a disconnected start
the task may be unsolvable -- the robots that see nobody make the same move for
ever, and never come close ([Pagli2015Near], Observation 1).  The two results of
the family assume a *stronger* condition still -- see the module docstring. -/
structure Instance (n : ℕ) where
  /-- the **visibility radius**: the distance within which a robot sees the others -/
  V : ℝ
  /-- the visibility radius is positive -/
  V_pos : 0 < V
  /-- the start: the position of every robot -/
  start : Config n
  /-- the robots start at distinct points -/
  start_distinct : Function.Injective start
  /-- the visibility graph of the start is connected -/
  start_connected : (VisibilityGraph V start).Connected

/-- The goal of an **instance**: the run starts at the configuration of the
instance, and the robots near-gather. -/
def Instance.goal (inst : Instance n) (c : ℕ → Config n) : Prop :=
  c 0 = inst.start ∧ Goal inst.V c

/-! ## The measures -/

/-- At some round, every robot is within the visibility radius of every other
one.  This is the promise of the time measure: it is what a run that near-gathers
gives, and it is the "finite" bound that the survey records for the variant
`async-one-axis`. -/
theorem exists_mutualVisibility {c : ℕ → Config n} {V : ℝ} (h : Goal V c) :
    ∃ t, ∀ i j, dist (c t i) (c t j) ≤ V :=
  h.2

/-- The **near-gathering time**: the first round at which every robot is within
the visibility radius of every other one.  This is the survey's measure `time`
for the round-based schedulers ("rounds (FSYNC, SSYNC) ... until the task is
done"). -/
noncomputable abbrev NearGatheringTime {n : ℕ} (V : ℝ) (c : ℕ → Config n)
    (h : ∃ t, ∀ i j, dist (c t i) (c t j) ≤ V) : ℕ :=
  Measures.firstTime (P := fun cfg : Config n => ∀ i j, dist (cfg i) (cfg j) ≤ V)
    (c := c) h

/-- In the round of the near-gathering time, every robot is within the visibility
radius of every other one. -/
theorem nearGatheringTime_spec {n : ℕ} {V : ℝ} {c : ℕ → Config n}
    {h : ∃ t, ∀ i j, dist (c t i) (c t j) ≤ V} :
    ∀ i j, dist (c (NearGatheringTime V c h) i) (c (NearGatheringTime V c h) j) ≤ V :=
  Measures.firstTime_spec (P := fun cfg : Config n => ∀ i j, dist (cfg i) (cfg j) ≤ V)
    (c := c) (h := h)

/-- The near-gathering time is no later than any round at which every robot is
within the visibility radius of every other one. -/
theorem nearGatheringTime_le {n : ℕ} {V : ℝ} {c : ℕ → Config n}
    {h : ∃ t, ∀ i j, dist (c t i) (c t j) ≤ V} {t : ℕ}
    (ht : ∀ i j, dist (c t i) (c t j) ≤ V) :
    NearGatheringTime V c h ≤ t :=
  Measures.firstTime_le (P := fun cfg : Config n => ∀ i j, dist (cfg i) (cfg j) ≤ V)
    (c := c) (h := h) ht

/-- The **colour measure** of the family: the number of colours of the light that
each robot carries, counted the way the survey counts it -- **no colour** for a
robot whose light is trivial (the oblivious robots of this family), and `c`
colours for a robot whose light has `c` of them.

This is the measure `colours` of `MobilityMatters/Common/Memory.lean`
(`Common.colours`, the number of colours of the light type), with the trivial
light counted as *no* colour. -/
def Colours {ι : Type*} (sys : System ι) [Fintype sys.Light] : ℕ :=
  if Fintype.card sys.Light ≤ 1 then 0 else Common.colours (L := sys.Light)

/-- The robots of this family are **oblivious**: they carry no light, and the
survey counts **no colour** for them. -/
theorem colours_oblivious {ι : Type*} {sys : System ι} [Fintype sys.Light]
    (h : Fintype.card sys.Light ≤ 1) : Colours sys = 0 := by
  simp [Colours, h]

/-- A robot that carries a light with `c` colours uses `c` colours. -/
theorem colours_of_light {ι : Type*} {sys : System ι} [Fintype sys.Light]
    {c : ℕ} (hc : 2 ≤ c) (h : sys.Light ≃ Fin c) : Colours sys = c := by
  have hcard : Fintype.card sys.Light = c := by
    rw [Fintype.card_congr h, Fintype.card_fin]
  have hnot : ¬ c ≤ 1 := by omega
  simp [Colours, hcard, hnot, Common.colours]

/-- The **diameter** of a configuration: the largest distance between two of its
points.  This is the `Δ₀` of [Castenow2022Unifying] (§2: "`Δ := diam(0)`, i.e. the
maximum distance of any pair of robots in the initial configuration"), the
parameter in which the `O(Δ₀²)` bound of the variant `ssync-disoriented` is
written. -/
noncomputable def diameter (c : Config n) : ℝ :=
  sSup (Set.range fun p : Fin n × Fin n => dist (c p.1) (c p.2))

/-- The diameter of a configuration bounds the distance between any two of its
robots. -/
theorem le_diameter {c : Config n} (i j : Fin n) : dist (c i) (c j) ≤ diameter c := by
  apply le_csSup
  · exact (Set.finite_range (fun p : Fin n × Fin n => dist (c p.1) (c p.2))).bddAbove
  · exact ⟨(i, j), rfl⟩

/-! ## The defaults of the family -/

/-- The **axes** of the model *mobile robots in the plane* that the family reads:
the `axis_order` of `near-gathering.json`. -/
def axes : List String :=
  ["body", "visibility", "opacity", "faults", "scheduler", "memory", "frames",
    "movement", "multiplicity", "algorithm", "ids"]

/-- The **defaults** of the family `near-gathering`: the value of every axis that
the survey's variants do not fix.  They are the level-`0` values of the axes of
the model *mobile robots in the plane*
(`data/models/mobile-robots-in-the-plane.json`), with one exception: the
**visibility** is *limited*, with a radius `V`, which is the assumption of the
family -- both of its variants are "limited visibility" settings, and the
survey's statement is about the visibility radius.  The **scheduler** is
asynchronous, the default of the standard variant; the other variant of the
family fixes it to be semi-synchronous.  The robots are **oblivious**, their
moves are **non-rigid** (with a minimum distance `δ > 0`), they do **not** detect
multiplicities, they are **deterministic** and they are **anonymous**.

The family **ignores no axis**: the `ignore_axes` of `near-gathering.json` is the
empty list, so every axis of the model is read by the model of the variant. -/
def defaults : Assumptions :=
  [("visibility", "limited"), ("scheduler", "async"), ("memory", "oblivious"),
    ("movement", "non-rigid"), ("multiplicity", "none"), ("algorithm", "deterministic"),
    ("ids", "anonymous")]

/-- The **standard values** of the family: the assumptions the survey records for
the standard variant `async-one-axis`, together with the defaults for the axes it
does not mention. -/
def standardAssumptions : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "one-axis"), ("opacity", "transparent")]
    ++ defaults

/-- The standard values of the family are the assumptions the survey records for
the standard variant, together with the defaults. -/
theorem standardAssumptions_agrees :
    standardAssumptions = Claims.near_gathering.assumptions_async_one_axis ++ defaults := by
  simp [standardAssumptions, Claims.near_gathering.assumptions_async_one_axis, defaults]

/-- The standard values of the family mention **every axis** of the model: the
family ignores no axis. -/
theorem standardAssumptions_covers :
    axes.all (fun a => standardAssumptions.any (fun p => p.1 = a)) = true := by
  decide

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The **positions** of the entities of an execution of the Look--Compute--Move
engine: the run that the goals of the survey are about. -/
def positions {ι : Type*} {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) : ℕ → ι → sys.Pos :=
  fun t i => (e.conf t i).1.1

/-- The goal of the family, read on an **execution** of a Look--Compute--Move system
whose positions are points of the plane: the positions of the robots near-gather.
The hypothesis `hpos` says that the positions of the system are points of the
plane; for the plane's own system (`Plane.planeSystem`, in
`MobilityMatters/Plane/LCM.lean`) it holds by definition, and the goal layer does
not depend on that file. -/
def ExecGoal {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (V : ℝ) (hpos : sys.Pos = P) : Prop :=
  Goal V (fun t i => Eq.mpr hpos.symm (positions e t i))

/-! ## Trivial instances -/

/-- The **row** of robots: the `i`-th robot stands `i` units to the east of the
origin.  With a visibility radius of one, the visibility graph of the row is a
path, and the two ends of a row of three robots are two units apart and never see
each other. -/
def row : Config n := fun i => !₂[(i.val : ℝ), 0]

/-- The distance between two points of the `x`-axis of the plane. -/
theorem dist_onAxis (a b : ℝ) : dist (!₂[a, 0] : P) (!₂[b, 0] : P) = |a - b| := by
  have h2 : dist (!₂[a, 0] : P) (!₂[b, 0] : P) ^ 2 = (a - b) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    norm_num
  have h0 : 0 ≤ dist (!₂[a, 0] : P) (!₂[b, 0] : P) := dist_nonneg
  nlinarith [sq_abs (a - b), abs_nonneg (a - b),
    sq_nonneg (dist (!₂[a, 0] : P) (!₂[b, 0] : P) - |a - b|)]

/-- The distance between two robots of the row. -/
theorem dist_row (i j : Fin n) : dist (row i) (row j) = |(i.val : ℝ) - (j.val : ℝ)| := by
  show dist (!₂[(i.val : ℝ), 0] : P) (!₂[(j.val : ℝ), 0] : P) = |(i.val : ℝ) - (j.val : ℝ)|
  exact dist_onAxis _ _

/-- The robots of the row stand at distinct points. -/
theorem row_injective : Function.Injective (row : Config n) := by
  intro i j hij
  have h : dist (row i) (row j) = 0 := by rw [hij, dist_self]
  rw [dist_row] at h
  have hval : (i.val : ℝ) = (j.val : ℝ) := by
    have h' : |(i.val : ℝ) - (j.val : ℝ)| = 0 := by simpa using h
    exact sub_eq_zero.mp (abs_eq_zero.mp h')
  exact Fin.ext (Nat.cast_injective (by exact_mod_cast hval))

/-- Two robots of the row are **neighbours** when they are within the visibility
radius of one another. -/
theorem row_adj (V : ℝ) {i j : Fin n} (hne : i ≠ j)
    (h : |(i.val : ℝ) - (j.val : ℝ)| ≤ V) : (VisibilityGraph V row).Adj i j := by
  rw [visibilityGraph_adj]
  exact ⟨hne, by rw [dist_row]; exact h⟩

/-- Two robots of the row that are exactly one unit apart are **neighbours**, as
soon as the visibility radius is at least one. -/
theorem row_adj_one (V : ℝ) (hV : 1 ≤ V) {i j : Fin n} (hne : i ≠ j)
    (h : |(i.val : ℝ) - (j.val : ℝ)| = 1) : (VisibilityGraph V row).Adj i j := by
  rw [visibilityGraph_adj]
  refine ⟨hne, ?_⟩
  rw [dist_row, h]
  exact hV

/-- The visibility graph of a **row of two robots** is **connected**: the two
robots are neighbours. -/
theorem twoRobots_connected (V : ℝ) (hV : 1 ≤ V) :
    (VisibilityGraph V (row : Config 2)).Connected := by
  refine { preconnected := ?_, nonempty := ⟨⟨0, by decide⟩⟩ }
  intro u v
  have hu : u = 0 ∨ u = 1 := by omega
  have hv : v = 0 ∨ v = 1 := by omega
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable
      (row_adj_one (i := 0) (j := 1) V hV (by decide) (by norm_num))
  · exact SimpleGraph.Adj.reachable
      (row_adj_one (i := 1) (j := 0) V hV (by decide) (by norm_num))
  · exact SimpleGraph.Reachable.refl 1

/-- The visibility graph of a **row of three robots** is **connected**: the three
robots stand in a row, and each of them is a neighbour of the next. -/
theorem threeRobots_connected (V : ℝ) (hV : 1 ≤ V) :
    (VisibilityGraph V (row : Config 3)).Connected := by
  refine { preconnected := ?_, nonempty := ⟨⟨0, by decide⟩⟩ }
  intro u v
  have hu : u = 0 ∨ u = 1 ∨ u = 2 := by omega
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable
      (row_adj_one (i := 0) (j := 1) V hV (by decide) (by norm_num))
  · exact SimpleGraph.Reachable.trans
      (SimpleGraph.Adj.reachable
        (row_adj_one (i := 0) (j := 1) V hV (by decide) (by norm_num)))
      (SimpleGraph.Adj.reachable
        (row_adj_one (i := 1) (j := 2) V hV (by decide) (by norm_num)))
  · exact SimpleGraph.Adj.reachable
      (row_adj_one (i := 1) (j := 0) V hV (by decide) (by norm_num))
  · exact SimpleGraph.Reachable.refl 1
  · exact SimpleGraph.Adj.reachable
      (row_adj_one (i := 1) (j := 2) V hV (by decide) (by norm_num))
  · exact SimpleGraph.Reachable.trans
      (SimpleGraph.Adj.reachable
        (row_adj_one (i := 2) (j := 1) V hV (by decide) (by norm_num)))
      (SimpleGraph.Adj.reachable
        (row_adj_one (i := 1) (j := 0) V hV (by decide) (by norm_num)))
  · exact SimpleGraph.Adj.reachable
      (row_adj_one (i := 2) (j := 1) V hV (by decide) (by norm_num))
  · exact SimpleGraph.Reachable.refl 2

/-- Two robots, a unit apart, with a visibility radius of one: the **trivial
instance** of near-gathering.  They see each other, so they near-gather at once. -/
def twoRobotsInstance : Instance 2 where
  V := 1
  V_pos := by norm_num
  start := row
  start_distinct := row_injective
  start_connected := twoRobots_connected 1 (by norm_num)

/-- Three robots in a row, a unit apart, with a visibility radius of one: the ends
are two units apart, so they never see each other, and the run in which they do not
move never near-gathers.  This is an **instance** of the family as well -- the
visibility graph of the start is a path -- and it is the instance on which the
*sanity* check of the goal is made. -/
def threeInARowInstance : Instance 3 where
  V := 1
  V_pos := by norm_num
  start := row
  start_distinct := row_injective
  start_connected := threeRobots_connected 1 (by norm_num)

/-! ## Sanity: the goal can be met, and it is not met by every run -/

/-- **Near-gathering is satisfiable**: two robots a unit apart, with a visibility
radius of one, see each other and near-gather at once.  This is the trivial
instance of the family. -/
theorem goal_of_twoRobots : Goal 1 (constRun (row : Config 2)) := by
  refine ⟨fun _ => row_injective, ⟨0, fun i j => ?_⟩⟩
  simp only [constRun]
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · simp [dist_self]
  · rw [dist_row]; norm_num
  · rw [dist_row]; norm_num
  · simp [dist_self]

/-- **Near-gathering is not trivial**: three robots in a row, a unit apart, with a
visibility radius of one, never near-gather: the two ends are two units apart, and
they never move. -/
theorem not_goal_of_threeInARow : ¬ Goal 1 (constRun (row : Config 3)) := by
  rintro ⟨hinj, ⟨T, hT⟩⟩
  have h := hT 0 2
  simp only [constRun] at h
  rw [dist_row] at h
  norm_num at h

/-- Two stationary robots one unit apart meet the terminating goal at radius one. -/
theorem goalTerminating_of_twoRobots : GoalTerminating 1 (constRun (row : Config 2)) := by
  obtain ⟨hinj, T, hclose⟩ := goal_of_twoRobots
  exact ⟨hinj, T, hclose, fun _ _ => rfl⟩

/-- The stationary three-robot path fails the terminating goal at radius one. -/
theorem not_goalTerminating_of_threeInARow :
    ¬ GoalTerminating 1 (constRun (row : Config 3)) :=
  fun h => not_goal_of_threeInARow (goalTerminating_goal h)

/-- **Near-gathering is satisfiable** on a trivial instance: the run of the two
robots of `twoRobotsInstance` near-gathers. -/
theorem instance_goal_twoRobots :
    Instance.goal twoRobotsInstance (constRun (row : Config 2)) :=
  ⟨rfl, goal_of_twoRobots⟩

/-- **Near-gathering is not trivially true**: the run of the three robots of
`threeInARowInstance` does not near-gather. -/
theorem instance_not_goal_threeInARow :
    ¬ Instance.goal threeInARowInstance (constRun (row : Config 3)) := by
  rintro ⟨h0, hgoal⟩
  exact not_goal_of_threeInARow hgoal

/-! ## Near-gathering and gathering exclude each other -/

/-- **Near-gathering excludes gathering**: a run that near-gathers has no
collision, and so the robots never all stand at one point.  This is the sense in
which near-gathering is a *relaxation* of gathering: the robots come close, and
they do not meet. -/
theorem not_gathers_of_goal {n : ℕ} (hn : 2 ≤ n) {V : ℝ} {c : ℕ → Config n}
    (h : Goal V c) : ¬ Specs.GathersPlane c := by
  rintro ⟨T, p, hp⟩
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, i ≠ j := by
    by_contra hcon
    have hall : ∀ i j : Fin n, i = j := by
      intro i j
      by_contra h
      exact hcon ⟨i, j, h⟩
    have h1 : (Finset.univ : Finset (Fin n)).card ≤ 1 :=
      Finset.card_le_one_iff.mpr (fun {a b} _ _ => hall a b)
    have h2 : (Finset.univ : Finset (Fin n)).card = Fintype.card (Fin n) := Finset.card_univ
    have h3 : Fintype.card (Fin n) = n := Fintype.card_fin n
    omega
  have h0 : c T i = p := hp T le_rfl i
  have h1 : c T j = p := hp T le_rfl j
  exact hij (h.1 T (h0.trans h1.symm))

/-- **Gathering excludes near-gathering**: a run in which the robots all stand at
one point has a collision, and near-gathering forbids collisions.  So the two
goals of the survey's families `gathering` and `near-gathering` are genuinely
different. -/
theorem not_goal_of_gathers {n : ℕ} (hn : 2 ≤ n) {V : ℝ} {c : ℕ → Config n}
    (h : Specs.GathersPlane c) : ¬ Goal V c := by
  rintro ⟨hinj, -⟩
  obtain ⟨T, p, hp⟩ := h
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, i ≠ j := by
    by_contra hcon
    have hall : ∀ i j : Fin n, i = j := by
      intro i j
      by_contra h
      exact hcon ⟨i, j, h⟩
    have h1 : (Finset.univ : Finset (Fin n)).card ≤ 1 :=
      Finset.card_le_one_iff.mpr (fun {a b} _ _ => hall a b)
    have h2 : (Finset.univ : Finset (Fin n)).card = Fintype.card (Fin n) := Finset.card_univ
    have h3 : Fintype.card (Fin n) = n := Fintype.card_fin n
    omega
  have h0 : c T i = p := hp T le_rfl i
  have h1 : c T j = p := hp T le_rfl j
  exact hij (hinj T (h0.trans h1.symm))

end MobilityMatters.Survey.NearGathering
