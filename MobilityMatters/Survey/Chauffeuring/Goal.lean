module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Round
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Problems.Other
public import MobilityMatters.Search.Domains
public import MobilityMatters.Specs.Search
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/Chauffeuring/Models.lean`.
-/

/-!
# Chauffeuring a crashed robot: the goal and the measures of the family

The survey's family `chauffeuring` (`data/problems/chauffeuring.json`) is **evacuation
with a crashed robot**.  A unit **disk** carries `e ≥ 1` **exits** at unknown points of
its **boundary**; an **active robot** starts at the **centre** of the disk and moves at
speed `v`; a **crashed robot** lies at an unknown point of the disk.  The active robot
must **find** the crashed robot and **carry** it, at the reduced speed `v' < v`, to one
of the exits ([Pattanayak2019Chauffeuring], §2: "A robot which has been crashed stops
moving and communicating thenceforth. ... A non-faulty robot chauffeuring the crashed
robot travels at a speed `1/α` times the original speed", with `α = v / v' ≥ 1`).

The measure of the family is the **competitive ratio**: the **evacuation time** (the
time until every robot, the crashed one carried, has reached an exit) divided by the
optimal evacuation time when everything is known
(`data/problems/chauffeuring.json`, §measures).

## Source finding (hub task 130, coordinator ruling of 18 Nov 2026)

The statement above is the **survey record's**, not the cited paper's.  The cited text,
[Pattanayak2019Chauffeuring] (`papers/Pattanayak2019Chauffeuring.pdf`, arXiv 1906.03024v1),
studies a different problem:

* abstract, p. 1: "two robots trying to evacuate from a disk via a single hidden exit on
  the perimeter of the disk.  The robots communicate wirelessly.  The robots are
  susceptible to crash faults ... The objective is to minimize the worst-case time
  required to evacuate both the robots ... it takes α ≥ 1 amount of time to travel unit
  distance";
* §2, pp. 2–3: both robots start at the centre, speed 1, `R₁` crashes at the time `w`;
  "Evacuation Problem (2,1)-crash fault: ... minimize the time required by the latest
  robot to evacuate".  The measure is the **absolute** worst-case evacuation time as a
  function of `(w, α)` (Theorems 1–3, pp. 3–4, and the algorithms' upper bounds), not a
  competitive ratio;
* the paper has no variant with two or `e` exits, no single active robot with a crashed
  robot at an unknown point, and no speeds `v`, `v'`.

The survey's bounds, competitive ratio at most `5` (one exit), `6.6` (two exits) and
`4 + 2π` (any number of exits), are **not in the cited paper**; the record says they
"were supplied by the catalogue owner; they have not been checked against a published
text" (`chauffeuring.json`, axis `exits`, `origin`).  The three rows
`Claims.chauffeuring.obligation_Pattanayak2019Chauffeuring_{one,two,any}_0` are therefore
**NOT STATED** (the reviewed table `RESULT_NOT_STATED` of `scripts/formalize.py`).  A model
of the record's formulation waits for its source (planned hub task 148).

This file gives the goal of the family **once per variant**, in the vocabulary of
`MobilityMatters.Common.Goals` and over the Look–Compute–Move engine of
`MobilityMatters.Common.Round`, and it gives the measures and the defaults once.  The
spec predicate of the family is the one already written down in
`MobilityMatters.Specs` and tagged `-- problem: chauffeuring`: `Specs.Chauffeurs`,
"the active robot finds the crashed robot at `q`, then carries it at speed `v'` to one
of the exits `E` by time `T`".  The goals below are built on that predicate, not on a
second copy of it.

## The model

The survey's model `search-in-geometric-domains` is a **continuous** model: the robots
move continuously in a known domain, at a speed of their own.  The family therefore
lives in the **unit disk** `Search.unitDisk`, and a **run** of the family is the
**trajectory** of the active robot, `γ : ℝ → Point`, read at the continuous times; the
whole time units of the trajectory are what the rounds of the Look–Compute–Move engine
discretise.

* an **instance** is the set of exits, the point at which the crashed robot lies, and
  the two speeds `v` and `v'`;
* a **strategy** is the trajectory of the active robot, for every instance; the robot
  does not know where the crashed robot is, so its trajectory may not depend on that
  before it has found it (`Physical`, `CausalCrash`).  The record says the robot learns
  the exits when it reaches the boundary; the **view** `ChauffeurView` of the
  Look–Compute–Move system below says so, but `Physical` does not read that view, and
  `CausalCrash` compares only instances with the **same** exits, so a strategy here knows
  every exit from the time `0` (note G1b below);
* the **goal** is `Specs.Chauffeurs`: find the crashed robot, carry it to an exit.

The **crash time** `w` of [Pattanayak2019Chauffeuring] (§2) is *not* part of the model:
the instance records where the crashed robot lies, and the time at which it stopped is
a **precondition** of a result, as `DESIGN.md` says.

## The variants, their assumptions and their Lean components

Every assumption of every variant is defined **once**, in the layer it belongs to; the
table below says which definition each assumption of each variant uses.  The goal of
the three variants differs only in the number of exits, and there is one Lean definition
per variant.

| variant | assumptions (the survey's) | the Lean component of each |
|---|---|---|
| `any` (the **standard** variant) | `speeds=distinct`; the `exits` axis takes its level-0 value `any`; the axes the family ignores: `communication=f2f`, `faults=byzantine`, `algorithm=deterministic` | goal `GoalAny`; `exits=any` → `Problems.SomeExits`; `speeds=distinct` → `Search.DistinctSpeeds`; the generated model is `Survey/Chauffeuring/Models/Any.lean`, which does not use this file (see below) |
| `one` | `speeds=distinct`, `exits=one` | goal `GoalOne`; `exits=one` → `Problems.OneExit`; the rest as in `any` |
| `two` | `speeds=distinct`, `exits=two` | goal `GoalTwo`; `exits=two` → `Problems.TwoExits`; the rest as in `any` |

The components live in the layers of `DESIGN.md`:
`Problems.SomeExits`, `Problems.OneExit` and `Problems.TwoExits` in
`MobilityMatters/Problems/Other.lean`; `Search.DistinctSpeeds`, `Search.unitDisk`,
`Search.DiskExit`, `Search.SpeedBounded` and `Search.competitiveRatio` in
`MobilityMatters/Search/Domains.lean`; `Specs.Chauffeurs` in
`MobilityMatters/Specs/Search.lean`.

The axes the family **ignores** take these values:

| axis | the value in a chauffeuring | the Lean component |
|---|---|---|
| `communication` | face-to-face | `Search.FaceToFace` |
| `faults` | Byzantine: the crashed robot may lie or stay silent | `Search.ByzantineFaults` |
| `algorithm` | deterministic | `Search.DeterministicStrategy` |

These are the level-0 values of the axes of the model `search-in-geometric-domains`,
which is the convention the other families of the survey follow: an axis that no
variant of the family records takes the value that assumes least.

## This file and the generated models

**No generated model imports this file.**  The models `model_one`, `model_two` and
`model_any` of `Survey/Chauffeuring/Models/{One,Two,Any}.lean` are
`Assemble.Search.Compose.assemble axes_v familyGoal parts_v`, over the search engine
(`Assemble/Search/Core.lean`) with the family goal
`Assemble/Search/Assumptions/Family/Chauffeuring/Goal.lean`; the survey's rows are read over
them, not over the definitions below.  The only importer of this file is
`Survey/Chauffeuring/AssumptionChecks.lean`.  The definitions below are the hand-written
reading of the **record's** formulation and the reference for a future model of it; they
state no survey row.

The known defects of the generated models (hub task 130, contract F1–F9, and the search
engine findings EF1–EF3), listed for the reader; none is fixed here:

* F1 / EF2: the generated score is the absolute time `alg.T`
  (`Family/Chauffeuring/Goal.lean`, l. 22–29), not a ratio; the `competitiveRatio` label of
  the family is only a label;
* F2 / EF1: the position of the crashed robot is in the engine's shape
  (`Core.lean`, l. 720–734), so the strategy knows it from the time `0`;
* F3 / EF3: nothing constrains the crashed robot to the domain
  (`Family/Domain/Any.lean`, l. 23–24), so the rows are false as generated;
* F4: the carrying speed `carrySpeed` (`Core.lean`, l. 548–549) is never read by the
  goal, and `0 < v' < v` is not required;
* F5: the domain is any bounded convex set (`domain := .any`), not the unit disk;
* F6: for `one` and `any` the exits other than the hidden one need not lie on the
  boundary; for `two` the separation of the two exits is known (`w.sep` in the shape);
* F7: the team is any `k ≥ 1` robots with one Byzantine fault and face-to-face
  communication (record: one active robot and a crashed one; paper: two robots,
  wireless, one crash fault);
* F8: the robot is not made to learn the exits on reaching the boundary;
* F9: `movement := .oneWay` is inert (no closed fence).

**PENDING** -- the parts that the family still needs:

* a **model** of the record's formulation, once its source is in `papers/` (planned hub
  task 148);
* the **continuous** execution of the family: the survey's model has no rounds, and
  the Look–Compute–Move engine of `MobilityMatters/Common/Round.lean` discretises it
  (the system `chauffeurSystem` below, and the run `ExecutionRun`);
* the **strategy** of [Pattanayak2019Chauffeuring] (the algorithms `MoveTogether`,
  `MoveOpposite` and `MoveSameDirection`), whose analysis the survey's bounds rest on.

## The measures

* the **evacuation time** is the time at which the active robot reaches an exit,
  carrying the crashed robot; in whole time units it is `EvacuationTime`;
* the **optimal evacuation time** of an instance, when everything is known, is
  `Instance.optimum`: the active robot goes straight to the crashed robot and then
  carries it straight to the nearest exit;
* the **ratio** of an evacuation is `Ratio`, the evacuation time divided by the
  optimum: the survey's measure `time`;
* the **competitive ratio** of a strategy is `CompetitiveRatio`, the least whole
  number of time units by which the strategy is at most as bad as the optimum on
  every instance.

**Note G1a (hub task 130).**  `Achieves A ρ` takes `ρ : ℕ` and `CompetitiveRatio` is a
natural number, so the survey's real ratios `6.6` and `4 + 2π` cannot be expressed: the
least whole ratio above them is `7` and `11`.  A statement of the record's bounds needs a
real-valued `Achieves (ρ : ℝ)` and the ratio as an infimum; this is left to the model task
(planned hub task 148), and no definition is changed here.

## What is proved here

* the goal of the family is the spec predicate of the family, and the three goals of
  the three variants are the goal of the family together with the number of exits of
  the variant (`GoalAny_iff` and its siblings);
* the **inclusions between the values of the `exits` axis**: an instance with one exit
  and an instance with two exits are instances of the variant `any`
  (`goalOne_goalAny`, `goalTwo_goalAny`);
* the **measures**: the optimal time is positive (`optimum_pos`) and at most the time
  of any exit (`optimum_le`), the ratio of the trivial evacuation is `1`
  (`ratio_trivial`), and the competitive ratio of a strategy is the least whole
  number of time units it achieves (`competitiveRatio_spec`);
* the **rounds reading** of the goal -- the same content, in whole time units --
  follows from the continuous goal when the pick-up and the evacuation happen at
  whole times (`goalInRounds_of_goal`), and the trivial instance meets it
  (`trivialGoalInRounds`);
* **sanity**: every goal of every variant is met on a trivial instance -- the crashed
  robot at the centre, one exit on the boundary, and the active robot walking to it at
  the carrying speed -- and no goal is met by an active robot that never moves, so
  none of them is trivially true.

**Note G1b (hub task 130).**  `CausalCrash` (below) compares two instances only when they
have the same exits and the same speeds, so it constrains the strategy only in the
position of the crashed robot: a strategy may depend on the exits from the time `0`.  The
record says the robot "learns the exits' positions once it reaches the boundary"; the
faithful reading compares instances that also differ in their exits until the first
contact with the boundary.  Left to the model task (planned hub task 148).

Further readings, against the record and the paper (notes only): `v' < v` is strict
(`Instance.v'_lt`), as in the record; the paper allows `α = 1`, i.e. `v' = v`.  The
crashed robot lies strictly inside the disk (`Instance.crashedIn`), as in the record; in
the paper the crash may also happen on the perimeter (Theorem 3, p. 4).

## Source → Lean name → status

| source | Lean name | status |
|---|---|---|
| record, one exit: competitive ratio ≤ `5`, cited to [Pattanayak2019Chauffeuring] | `Claims.chauffeuring.obligation_Pattanayak2019Chauffeuring_one_0` | NOT STATED (not in the cited paper; `RESULT_NOT_STATED`) |
| record, two exits: competitive ratio ≤ `6.6`, cited to [Pattanayak2019Chauffeuring] | `Claims.chauffeuring.obligation_Pattanayak2019Chauffeuring_two_0` | NOT STATED (not in the cited paper; `RESULT_NOT_STATED`) |
| record, `e` exits: competitive ratio ≤ `4 + 2π`, cited to [Pattanayak2019Chauffeuring] | `Claims.chauffeuring.obligation_Pattanayak2019Chauffeuring_any_0` | NOT STATED (not in the cited paper; `RESULT_NOT_STATED`) |
| [Pattanayak2019Chauffeuring] Theorems 1–3 (pp. 3–4), two robots, wireless, crash time `w`, absolute time | none | NOT STATED (a different model: two robots and the crash time; no row of the survey records them) |
| record: the disk, exits on its boundary, the crashed robot inside it, `0 < v' < v` | `Instance` | definition (record's reading; G1b, notes above) |
| record: the robot does not know where the crashed robot lies | `CausalCrash`, `Physical` | definition (exits known from time `0`: G1b) |
| record: find the crashed robot, carry it to an exit | `Goal`, `GoalOne`, `GoalTwo`, `GoalAny` (`Specs.Chauffeurs`) | definition |
| record: the optimum and the ratio | `Instance.optimum`, `Ratio`, `Achieves`, `CompetitiveRatio` | definition (whole-number ratio: G1a) |
| sanity of the goals and measures | `trivialGoalOne`, `trivialGoalTwo`, `trivialGoalAny`, `stuck_not_goalOne`, `stuck_not_goalTwo`, `stuck_not_goalAny`, `goal_not_trivial`, `optimum_pos`, `ratio_trivial`, `goalInRounds_of_goal` | PROVED (about the definitions of this file only) |
-/

namespace MobilityMatters.Survey.Chauffeuring

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Problems
open MobilityMatters.Search
open MobilityMatters.Specs

/-! ## The geometry of the disk -/

/-- A **point** of the disk: the disk of the chauffeuring is the unit disk of
`MobilityMatters.Search`, in the plane. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- The **centre** of the disk, where the active robot starts
([Pattanayak2019Chauffeuring], §2: "Initially, the robots are situated at the center
of the disk"). -/
def centre : Point := 0

/-- The **east** point of the boundary: the point of the unit circle at distance `1`
from the centre, in the direction of the positive `x`-axis. -/
noncomputable def east : Point := EuclideanSpace.single 0 1

/-- The **north** point of the boundary: the point of the unit circle at distance `1`
from the centre, in the direction of the positive `y`-axis. -/
noncomputable def north : Point := EuclideanSpace.single 1 1

/-- The east point is at distance `1` from the centre. -/
theorem norm_east : ‖east‖ = 1 := by
  rw [east, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [EuclideanSpace.single]

/-- The north point is at distance `1` from the centre. -/
theorem norm_north : ‖north‖ = 1 := by
  rw [north, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [EuclideanSpace.single]

/-- The east point is on the **boundary** of the disk. -/
theorem east_onBoundary : DiskExit east := by
  rw [DiskExit, Metric.mem_sphere]
  rw [dist_eq_norm, sub_zero, norm_east]

/-- The north point is on the **boundary** of the disk. -/
theorem north_onBoundary : DiskExit north := by
  rw [DiskExit, Metric.mem_sphere]
  rw [dist_eq_norm, sub_zero, norm_north]

/-- The distance from the centre to the east point is `1`. -/
theorem dist_centre_east : dist centre east = 1 := by
  rw [dist_comm, dist_eq_norm, centre, sub_zero, norm_east]

/-- The centre is **inside** the disk. -/
theorem centre_inDisk : centre ∈ unitDisk := by
  simp [centre, unitDisk, Metric.mem_closedBall]

/-- The centre is not on the **boundary** of the disk. -/
theorem centre_ne_east : centre ≠ east := by
  intro h
  have hz : ‖centre‖ = 0 := by simp [centre]
  have he : ‖east‖ = 1 := norm_east
  rw [h] at hz
  linarith

/-- The centre is not on the **boundary** of the disk, in the direction of the north
point either. -/
theorem centre_ne_north : centre ≠ north := by
  intro h
  have hz : ‖centre‖ = 0 := by simp [centre]
  have he : ‖north‖ = 1 := norm_north
  rw [h] at hz
  linarith

/-- The two points of the boundary used by the trivial instances are different. -/
theorem east_ne_north : east ≠ north := by
  intro h
  have h' := congrArg (fun x : Point => x 0) h
  simp [east, north] at h'

/-! ## The instance -/

/-- An **instance** of a chauffeuring: the exits of the unit disk, the point at which
the crashed robot lies, and the two speeds of the active robot.

* the exits are at unknown points of the **boundary** of the disk
  ([Pattanayak2019Chauffeuring], §2: "The disk contains an exit located on its
  perimeter");
* the crashed robot lies at an unknown point of the disk;
* the active robot moves at speed `v`, and carries the crashed robot at speed
  `v' < v` ([Pattanayak2019Chauffeuring], §2: the chauffeuring speed is `1/α` times the
  original speed, with `α ≥ 1`). -/
structure Instance where
  /-- the exits of the disk, at unknown points of its boundary -/
  exits : Finset Point
  /-- the disk has at least one exit -/
  exits_nonempty : exits.Nonempty
  /-- every exit is on the boundary of the unit disk -/
  onBoundary : ∀ e ∈ exits, DiskExit e
  /-- the crashed robot lies at this point of the disk -/
  crashed : Point
  /-- the crashed robot lies strictly inside the disk -/
  crashedIn : dist centre crashed < 1
  /-- the speed of the active robot on its own -/
  v : ℝ
  /-- the speed at which the active robot carries the crashed robot -/
  v' : ℝ
  /-- the carrying speed is positive -/
  v'_pos : 0 < v'
  /-- the carrying speed is smaller than the speed of the active robot -/
  v'_lt : v' < v

/-- The **speed of the active robot** is positive: it is larger than the carrying
speed. -/
theorem Instance.v_pos (inst : Instance) : 0 < inst.v :=
  lt_trans inst.v'_pos inst.v'_lt

/-- The **crashed robot is at a positive distance from every exit**: it lies strictly
inside the disk, and the exits are on its boundary. -/
theorem dist_crashed_exit_pos (inst : Instance) (e : Point) (he : e ∈ inst.exits) :
    0 < dist inst.crashed e := by
  have h1 : dist centre e = 1 := by
    rw [← dist_comm]
    exact Metric.mem_sphere.mp (inst.onBoundary e he)
  have h2 : dist centre inst.crashed < 1 := inst.crashedIn
  have h3 : dist centre e ≤ dist centre inst.crashed + dist inst.crashed e :=
    dist_triangle centre inst.crashed e
  linarith

/-! ## The strategy -/

/-- A **strategy** of chauffeuring: the trajectory of the active robot, for every
instance.  The robot does not know where the crashed robot is, so its trajectory may
not depend on that before it has found it. -/
abbrev Strategy := Instance → ℝ → Point

variable {A : Strategy}

/-- The axis value `speeds = distinct` in a chauffeuring: the active robot has its own
maximum speed `v`, and it slows down to `v' < v` while it carries the crashed robot.
The component of the layer is `MobilityMatters.Search.DistinctSpeeds` (tagged
`-- atlas: search-in-geometric-domains/speeds/distinct`); the crashed robot is not one
of the moving robots -- it does not move at all -- so the team of the family is the
single active robot. -/
def SpeedsDistinct (A : Strategy) (inst : Instance) : Prop :=
  DistinctSpeeds (fun (_ : Fin 1) => inst.v) (fun (_ : Fin 1) => A inst)

/-- The axis value `speeds = distinct` of a chauffeuring: the active robot has a
positive maximum speed `v`, and it moves at speed at most `v`. -/
theorem speedsDistinct_iff {A : Strategy} {inst : Instance} :
    SpeedsDistinct A inst ↔ 0 < inst.v ∧ SpeedBounded inst.v (A inst) := by
  simp [SpeedsDistinct, DistinctSpeeds]

/-- The strategy does not react to the **crashed robot** before it has found it: two
instances with the same exits and the same speeds, on which the active robot has not
yet reached either crashed robot, produce the same movements.  The speeds are known to
all ([Bampas2019Speeds]), so the two instances differ only in the hidden point. -/
def CausalCrash (A : Strategy) : Prop :=
  ∀ inst inst' t, inst'.exits = inst.exits → inst'.v = inst.v → inst'.v' = inst.v' →
    (∀ s, 0 ≤ s → s ≤ t → A inst s ≠ inst.crashed) →
    (∀ s, 0 ≤ s → s ≤ t → A inst' s ≠ inst'.crashed) →
    ∀ s, s ≤ t → A inst s = A inst' s

/-- The **physical constraints** on a chauffeuring strategy: the active robot starts
at the centre of the disk, stays inside the disk, moves at its own speed `v`, and
does not react to the crashed robot before it has found it. -/
def Physical (A : Strategy) : Prop :=
  (∀ inst, A inst 0 = centre) ∧
  (∀ inst t, 0 ≤ t → A inst t ∈ unitDisk) ∧
  (∀ inst, SpeedsDistinct A inst) ∧
  CausalCrash A

/-! ## The goals: one per variant -/

/-- The **goal of the family `chauffeuring`**: the active robot finds the crashed
robot and carries it, at the reduced speed `v'`, to one of the exits of the disk, by
the time `T`.

This is the spec predicate `MobilityMatters.Specs.Chauffeurs` (tagged
`-- problem: chauffeuring`) read on the trajectory of the active robot: it is not a
second copy of it. -/
-- problem: chauffeuring
def Goal (A : Strategy) (inst : Instance) (T : ℝ) : Prop :=
  Chauffeurs inst.v inst.v' (A inst) inst.crashed (↑inst.exits) T

/-- The **goal of the variant `any`** (`e ≥ 1` exits): the active robot evacuates the
crashed robot through one of the exits of the instance, by the time `T`. -/
def GoalAny (A : Strategy) (inst : Instance) (T : ℝ) : Prop :=
  SomeExits inst.exits ∧ Goal A inst T

/-- The **goal of the variant `one`** (exactly one exit): the active robot evacuates
the crashed robot through the one exit of the instance, by the time `T`. -/
def GoalOne (A : Strategy) (inst : Instance) (T : ℝ) : Prop :=
  OneExit inst.exits ∧ Goal A inst T

/-- The **goal of the variant `two`** (exactly two exits): the active robot evacuates
the crashed robot through one of the two exits of the instance, by the time `T`. -/
def GoalTwo (A : Strategy) (inst : Instance) (T : ℝ) : Prop :=
  TwoExits inst.exits ∧ Goal A inst T

/-- The goal of the variant `any` is the goal of the family together with the number
of exits of the variant. -/
theorem GoalAny_iff {inst : Instance} {T : ℝ} :
    GoalAny A inst T ↔ SomeExits inst.exits ∧ Goal A inst T := Iff.rfl

/-- The goal of the variant `one` is the goal of the family together with the number
of exits of the variant. -/
theorem GoalOne_iff {inst : Instance} {T : ℝ} :
    GoalOne A inst T ↔ OneExit inst.exits ∧ Goal A inst T := Iff.rfl

/-- The goal of the variant `two` is the goal of the family together with the number
of exits of the variant. -/
theorem GoalTwo_iff {inst : Instance} {T : ℝ} :
    GoalTwo A inst T ↔ TwoExits inst.exits ∧ Goal A inst T := Iff.rfl

/-- **One exit is a special case of `e ≥ 1` exits**: the goal of the variant `one`
implies the goal of the variant `any`.  This is the inclusion between the values of
the survey's axis `exits`. -/
theorem goalOne_goalAny {inst : Instance} {T : ℝ} (h : GoalOne A inst T) :
    GoalAny A inst T := by
  obtain ⟨hc, hg⟩ := h
  refine ⟨?_, hg⟩
  simp only [OneExit, SomeExits] at hc ⊢
  omega

/-- **Two exits are a special case of `e ≥ 1` exits**: the goal of the variant `two`
implies the goal of the variant `any`.  This is the inclusion between the values of
the survey's axis `exits`. -/
theorem goalTwo_goalAny {inst : Instance} {T : ℝ} (h : GoalTwo A inst T) :
    GoalAny A inst T := by
  obtain ⟨hc, hg⟩ := h
  refine ⟨?_, hg⟩
  simp only [TwoExits, SomeExits] at hc ⊢
  omega

/-- The goal of the family implies the **task** of the family: the active robot
reaches the crashed robot and then one of the exits, in that order. -/
theorem goal_task {inst : Instance} {T : ℝ} (h : Goal A inst T) :
    ∃ s t, 0 ≤ s ∧ s ≤ t ∧ t ≤ T ∧ A inst s = inst.crashed ∧
      ∃ e ∈ inst.exits, A inst t = e := by
  obtain ⟨hspeed, ⟨s, hs0, hsT, hscrashed, hexit, hcarry⟩⟩ := h
  exact ⟨s, T, hs0, le_trans hsT le_rfl, le_rfl, hscrashed, ⟨A inst T, hexit, rfl⟩⟩

/-! ## The measures -/

/-- The **exit times** of an instance: the times at which the active robot can
evacuate the instance, when everything is known -- the time to reach the crashed
robot, plus the time to carry it to the exit. -/
noncomputable def Instance.exitTimes (inst : Instance) : Finset ℝ :=
  inst.exits.image (fun e : Point => dist centre inst.crashed / inst.v
    + dist inst.crashed e / inst.v')

/-- The exit times of an instance are nonempty: the disk has at least one exit. -/
theorem Instance.exitTimes_nonempty (inst : Instance) : inst.exitTimes.Nonempty := by
  obtain ⟨e, he⟩ := inst.exits_nonempty
  exact Finset.image_nonempty.mpr ⟨e, he⟩

/-- The **optimal evacuation time** of an instance, when everything is known: the
active robot goes straight to the crashed robot and then carries it straight to the
nearest exit.  The disk is convex, so both chords stay inside it.

This is the denominator of the survey's measure: the competitive ratio is "the
evacuation time divided by the optimal time" (`data/problems/chauffeuring.json`,
§measures). -/
noncomputable def Instance.optimum (inst : Instance) : ℝ :=
  inst.exitTimes.min' inst.exitTimes_nonempty

/-- The **ratio** of an evacuation that takes the time `T` on the instance `inst`: the
evacuation time divided by the optimal evacuation time.  This is the survey's measure
`time` for the family. -/
noncomputable def Ratio (T : ℝ) (inst : Instance) : ℝ := competitiveRatio T inst.optimum

/-- The **optimal time is at most the time of any exit**: the active robot does not do
better than the straight way to the crashed robot and then to that exit. -/
theorem optimum_le (inst : Instance) (e : Point) (he : e ∈ inst.exits) :
    inst.optimum ≤ dist centre inst.crashed / inst.v + dist inst.crashed e / inst.v' := by
  unfold Instance.optimum
  refine Finset.min'_le _ _ ?_
  exact Finset.mem_image.mpr ⟨e, he, rfl⟩

/-- The **optimal time is positive**: the active robot needs a positive time to reach
the crashed robot and to carry it to an exit, so the ratio of the family is
well-defined. -/
theorem optimum_pos (inst : Instance) : 0 < inst.optimum := by
  have hmem : inst.optimum ∈ inst.exitTimes := by
    unfold Instance.optimum
    exact Finset.min'_mem _ _
  obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmem
  rw [← heq]
  have h1 : 0 ≤ dist centre inst.crashed / inst.v := div_nonneg (dist_nonneg) inst.v_pos.le
  have h2 : 0 < dist inst.crashed e / inst.v' :=
    div_pos (dist_crashed_exit_pos inst e he) inst.v'_pos
  linarith

/-- The competitive ratio a strategy achieves: it evacuates every instance whose
optimal time is positive within `ρ` times the optimum. -/
def Achieves (A : Strategy) (ρ : ℕ) : Prop :=
  ∀ inst, 0 < inst.optimum →
    ∃ T, 0 ≤ T ∧ T ≤ (ρ : ℝ) * inst.optimum ∧ Goal A inst T

/-- The **competitive ratio** of a strategy: the least whole number of time units by
which the strategy is at most as bad as the optimum, on every instance whose optimal
time is positive.  The survey writes the ratio as a real number (`4 + 2π`, `5`,
`6.6`); the measure of the model interface is a natural number, as in the other
families of the model (`Nat.ceil` of the evacuation time in
`MobilityMatters/Survey/EvacuationDisk.lean`). -/
noncomputable abbrev CompetitiveRatio (A : Strategy) : ℕ :=
  if h : ∃ ρ : ℕ, Achieves A ρ then
    Measures.firstTime (P := Achieves A) (c := fun ρ => ρ) h
  else 0

/-- The competitive ratio of a strategy is the least one it achieves. -/
theorem competitiveRatio_spec {A : Strategy} (h : Achieves A ρ) :
    Achieves A (CompetitiveRatio A) := by
  have hex : ∃ ρ' : ℕ, Achieves A ρ' := ⟨ρ, h⟩
  rw [CompetitiveRatio, dite_eq_left hex]
  exact Measures.firstTime_spec (P := Achieves A) (c := fun ρ => ρ) (h := hex)

/-- The **run** of a chauffeuring, read at the whole times: the point of the disk at
which the active robot stands at the time `t`. -/
def Run (A : Strategy) (inst : Instance) : ℕ → Point := fun t => A inst t

/-- The **time of the pick-up**, in whole time units: the first whole time at which
the active robot stands on the crashed robot. -/
noncomputable abbrev PickUpTime (A : Strategy) (inst : Instance)
    (h : ∃ t, Run A inst t = inst.crashed) : ℕ :=
  Measures.firstTime (P := fun p : Point => p = inst.crashed) (c := Run A inst) h

/-- In the round of the pick-up time, the active robot stands on the crashed robot. -/
theorem pickUpTime_spec {A : Strategy} {inst : Instance} {h : ∃ t, Run A inst t = inst.crashed} :
    Run A inst (PickUpTime A inst h) = inst.crashed :=
  Measures.firstTime_spec (P := fun p : Point => p = inst.crashed) (c := Run A inst) (h := h)

/-- The **evacuation time**, in whole time units: the first whole time at which the
active robot stands on one of the exits of the instance.  This is the survey's
"evacuation time" (the glossary: "the time until every robot, the crashed one
carried, has reached an exit"). -/
noncomputable abbrev EvacuationTime (A : Strategy) (inst : Instance)
    (h : ∃ t, ∃ e ∈ inst.exits, Run A inst t = e) : ℕ :=
  Measures.firstTime (P := fun p : Point => ∃ e ∈ inst.exits, p = e) (c := Run A inst) h

/-- In the round of the evacuation time, the active robot stands on an exit. -/
theorem evacuationTime_spec {A : Strategy} {inst : Instance}
    {h : ∃ t, ∃ e ∈ inst.exits, Run A inst t = e} :
    ∃ e ∈ inst.exits, Run A inst (EvacuationTime A inst h) = e :=
  Measures.firstTime_spec (P := fun p : Point => ∃ e ∈ inst.exits, p = e) (c := Run A inst) (h := h)

/-- The **terminating reading** of the goal: the evacuation ends -- from some whole
time on the active robot stands still on the exit it has reached. -/
def Terminates (A : Strategy) (inst : Instance) : Prop :=
  Terminating (Run A inst) (fun (p : Point) (_ : Unit) => ∃ e ∈ inst.exits, p = e)
    (fun p => ∃ e ∈ inst.exits, p = e)

/-! ## The defaults of the family -/

/-- The **default assumptions** of the family `chauffeuring`: the survey's `standard`
values -- those of the variant `any`, which the survey marks `standard` -- together
with the value of every axis that no variant of the family records.  The `exits` axis
takes its level-0 value `any` (`e ≥ 1` exits), and the three axes the family ignores
take the values below. -/
def defaultAssumptions : Formalization.Assumptions :=
  [("exits", "any"), ("speeds", "distinct"), ("communication", "f2f"),
    ("faults", "byzantine"), ("algorithm", "deterministic")]

/-- The **ignored axes** of the family, with the value each of them takes in a
chauffeuring: the family is the face-to-face, Byzantine, deterministic one, as the
level-0 values of the axes of the model `search-in-geometric-domains` say. -/
def ignoredAxes : Formalization.Assumptions :=
  [("communication", "f2f"), ("faults", "byzantine"), ("algorithm", "deterministic")]

/-- The **effective assumptions** of a variant: the assumptions the survey records for
it, together with the default value of every axis it leaves out. -/
def effectiveAssumptions (recorded : Formalization.Assumptions) :
    Formalization.Assumptions :=
  recorded ++ defaultAssumptions

/-! ## The Look–Compute–Move engine of the family -/

/-- The **view** of the active robot: its own position, the exits it has learned -- it
learns them when it reaches the boundary of the disk -- and whether it is standing on
the crashed robot. -/
structure ChauffeurView where
  /-- the position of the active robot -/
  pos : Point
  /-- the exits the active robot has learned about -/
  exits : Set Point
  /-- whether the active robot is standing on the crashed robot -/
  found : Prop

/-- The **Look–Compute–Move system** of a chauffeuring: one entity, the active robot,
in the unit disk.  Its position is a point of the disk, its light is the unit type
(the family uses no colours), its view is its own position, the exits it has learned
and whether it stands on the crashed robot, and its action is the point it moves to.
The crashed robot is part of the *environment*: it does not move, and the active robot
finds it by arriving at it ([Pattanayak2019Chauffeuring], §2: "A robot can find an
exit only when it reaches the position of that exit"). -/
noncomputable def chauffeurSystem (inst : Instance) : System (Fin 1) where
  Pos := Point
  Light := Unit
  Snap := ChauffeurView
  Act := Point
  Adv := Unit
  look := fun _ c _ =>
    { pos := (c 0).1
      exits := if (c 0).1 ∈ Metric.sphere 0 1 then (↑inst.exits : Set Point) else ∅
      found := (c 0).1 = inst.crashed }
  move := fun _ _ _ a => a

/-- The **run** of a chauffeuring read off an execution of the Look–Compute–Move
engine: the point of the disk at which the active robot stands in each round. -/
def ExecutionRun {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (i : ι) : ℕ → sys.Pos :=
  fun t => (e.conf t i).1.1

/-- The goal of the family on a **run of the engine**: the active robot stands on the
crashed robot in some round `s` and on an exit in a later round `T`, it moves at
speed at most `v` in every round, and from the round `s` on it moves at speed at most
`v'` per round.  This is the reading of `MobilityMatters.Specs.Chauffeurs` in whole
time units. -/
def GoalInRounds (c : ℕ → Point) (inst : Instance) : Prop :=
  ∃ s T, s ≤ T ∧ c s = inst.crashed ∧ (∃ e ∈ inst.exits, c T = e) ∧
    (∀ t t', t ≤ t' → dist (c t) (c t') ≤ inst.v * ((t' : ℝ) - t)) ∧
    (∀ t t', s ≤ t → t ≤ t' → dist (c t) (c t') ≤ inst.v' * ((t' : ℝ) - t))

/-- **The rounds reading follows from the continuous goal**: if the active robot picks
the crashed robot up at a whole time `s` and carries it from there, and reaches an
exit at a whole time `T`, then the run at the whole times meets the rounds reading
of the goal. -/
theorem goalInRounds_of_goal {inst : Instance} {T : ℝ} {γ : ℝ → Point}
    (h : Chauffeurs inst.v inst.v' γ inst.crashed (↑inst.exits) T)
    (hs : ∃ s : ℕ, (0 : ℝ) ≤ s ∧ (s : ℝ) ≤ T ∧ γ (s : ℝ) = inst.crashed ∧
      (∀ a b, (s : ℝ) ≤ a → a ≤ b → dist (γ a) (γ b) ≤ inst.v' * (b - a)))
    (hT : ∃ T' : ℕ, T = (T' : ℝ)) :
    GoalInRounds (fun t => γ (t : ℝ)) inst := by
  obtain ⟨hspeed, ⟨s₀, hs₀0, hs₀T, hs₀q, hexit, hcarry0⟩⟩ := h
  obtain ⟨s, hs0, hsT, hsq, hcarry⟩ := hs
  obtain ⟨T', rfl⟩ := hT
  refine ⟨s, T', le_trans (by exact_mod_cast hsT) le_rfl, hsq, ⟨γ ↑T', hexit, rfl⟩, ?_, ?_⟩
  · intro t t' ht
    exact hspeed t t' (by positivity) (by exact_mod_cast ht)
  · intro t t' hs_le ht
    exact hcarry t t' (by exact_mod_cast hs_le) (by exact_mod_cast ht)

/-! ## The trivial instance and the trivial strategy -/

/-- The **trivial instance**: the crashed robot lies at the centre of the disk, and
there is one exit, the east point of the boundary.  The active robot moves at speed
`1` and carries the crashed robot at speed `1/2`. -/
noncomputable def trivialInstance : Instance where
  exits := {east}
  exits_nonempty := by simp
  onBoundary := by
    intro e he
    rw [Finset.mem_singleton] at he
    rw [he]
    exact east_onBoundary
  crashed := centre
  crashedIn := by simp [centre, dist_self]
  v := 1
  v' := 1 / 2
  v'_pos := by norm_num
  v'_lt := by norm_num

/-- The **trivial instance with two exits**: the crashed robot lies at the centre of
the disk, and there are two exits on the boundary, the east point and the north
point. -/
noncomputable def trivialTwoInstance : Instance where
  exits := {east, north}
  exits_nonempty := by simp
  onBoundary := by
    intro e he
    simp at he
    rcases he with rfl | rfl
    · exact east_onBoundary
    · exact north_onBoundary
  crashed := centre
  crashedIn := by simp [centre, dist_self]
  v := 1
  v' := 1 / 2
  v'_pos := by norm_num
  v'_lt := by norm_num

/-- The **trivial strategy**: the active robot walks from the centre of the disk
towards the east point of the boundary, at the carrying speed `v'`, and stops there.
It moves at the same speed before and after the pick-up, which is allowed: the
carrying speed is the smaller of the two. -/
noncomputable def trivialStrategy : Strategy := fun inst t => (min (inst.v' * t) 1) • east

/-- The distance between two points of the ray of the east point: the east point is at
distance `1` from the centre, so the distance between `r` and `s` along the ray is
`|s - r|`. -/
theorem dist_smul_east (r s : ℝ) : dist (r • east) (s • east) = |s - r| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_east, mul_one, abs_sub_comm]

/-- The trivial strategy starts at the centre of the disk. -/
theorem trivialStrategy_start (inst : Instance) : trivialStrategy inst 0 = centre := by
  rw [trivialStrategy]
  simp [centre]

/-- The trivial strategy stays inside the disk. -/
theorem trivialStrategy_inside (inst : Instance) (t : ℝ) (ht : 0 ≤ t) :
    trivialStrategy inst t ∈ unitDisk := by
  have hvt : 0 ≤ inst.v' * t := mul_nonneg inst.v'_pos.le ht
  have hmin : 0 ≤ min (inst.v' * t) 1 := le_min hvt (by norm_num)
  have hnorm : ‖min (inst.v' * t) 1‖ = min (inst.v' * t) 1 := Real.norm_of_nonneg hmin
  rw [unitDisk, Metric.mem_closedBall, dist_eq_norm, sub_zero, trivialStrategy, norm_smul,
    hnorm, norm_east, mul_one]
  exact min_le_right _ _

/-- The trivial strategy moves at the carrying speed: the distance it has walked
between two times is at most `v'` times the elapsed time. -/
theorem trivialStrategy_carry (inst : Instance) {a b : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) :
    dist (trivialStrategy inst a) (trivialStrategy inst b) ≤ inst.v' * (b - a) := by
  have hab' : inst.v' * a ≤ inst.v' * b := mul_le_mul_of_nonneg_left hab inst.v'_pos.le
  have hnonneg : 0 ≤ min (inst.v' * b) 1 - min (inst.v' * a) 1 := by
    by_cases hb1 : inst.v' * b ≤ 1
    · have ha1 : inst.v' * a ≤ 1 := by linarith
      rw [min_eq_left hb1, min_eq_left ha1]
      linarith
    · have hmb : min (inst.v' * b) 1 = 1 := min_eq_right (lt_of_not_ge hb1).le
      by_cases ha1 : inst.v' * a ≤ 1
      · have hma : min (inst.v' * a) 1 = inst.v' * a := min_eq_left ha1
        rw [hmb, hma]
        linarith
      · have hma : min (inst.v' * a) 1 = 1 := min_eq_right (lt_of_not_ge ha1).le
        rw [hmb, hma]
        linarith
  have hd : dist (trivialStrategy inst a) (trivialStrategy inst b)
      = min (inst.v' * b) 1 - min (inst.v' * a) 1 := by
    simp only [trivialStrategy, dist_smul_east, abs_of_nonneg hnonneg]
  rw [hd]
  by_cases hb1 : inst.v' * b ≤ 1
  · have ha1 : inst.v' * a ≤ 1 := by linarith
    rw [min_eq_left hb1, min_eq_left ha1]
    linarith
  · have hmb : min (inst.v' * b) 1 = 1 := min_eq_right (lt_of_not_ge hb1).le
    by_cases ha1 : inst.v' * a ≤ 1
    · have hma : min (inst.v' * a) 1 = inst.v' * a := min_eq_left ha1
      rw [hmb, hma]
      linarith
    · have hma : min (inst.v' * a) 1 = 1 := min_eq_right (lt_of_not_ge ha1).le
      rw [hmb, hma]
      linarith

/-- The trivial strategy moves at the carrying speed, which is at most the speed `v`
of the active robot: it is a valid strategy. -/
theorem trivialStrategy_speed (inst : Instance) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    dist (trivialStrategy inst a) (trivialStrategy inst b) ≤ inst.v * (b - a) := by
  have h := trivialStrategy_carry inst ha hab
  have hnonneg : 0 ≤ b - a := sub_nonneg.mpr hab
  have h' : inst.v' * (b - a) ≤ inst.v * (b - a) :=
    mul_le_mul_of_nonneg_right inst.v'_lt.le hnonneg
  linarith

/-- The trivial strategy moves at the speed `v` of the instance: it is a valid
strategy. -/
theorem trivialStrategy_speedBounded (inst : Instance) :
    SpeedBounded inst.v (trivialStrategy inst) := by
  intro s t hs hst
  exact trivialStrategy_speed inst hs hst

/-- The trivial strategy is **physical**: it starts at the centre, stays inside the
disk, moves at the speed of the axis value `speeds = distinct`, and does not react to
the crashed robot, since it only depends on the speeds, which are known to all. -/
theorem trivialStrategy_physical (_inst : Instance) :
    Physical trivialStrategy := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro inst'
    exact trivialStrategy_start inst'
  · intro inst' t ht
    exact trivialStrategy_inside inst' t ht
  · intro inst'
    rw [speedsDistinct_iff]
    refine ⟨inst'.v_pos, ?_⟩
    exact trivialStrategy_speedBounded inst'
  · intro inst' inst'' t hexits hv hv' h1 h2 s hs
    simp only [trivialStrategy]
    rw [hv']

/-! ## Sanity: the goals can be met -/

/-- **The trivial instance is met by the trivial strategy**: the active robot picks
the crashed robot up at the centre, at the time `0`, and carries it to the exit, at
the time `2`. -/
theorem trivialGoalChauffeurs :
    Chauffeurs trivialInstance.v trivialInstance.v' (trivialStrategy trivialInstance)
      trivialInstance.crashed (↑trivialInstance.exits) 2 := by
  refine ⟨trivialStrategy_speedBounded trivialInstance, ?_⟩
  refine ⟨0, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [trivialStrategy]
    simp [trivialInstance, centre]
  · rw [trivialStrategy]
    simp [trivialInstance, east]
  · intro a b ha hab
    exact trivialStrategy_carry trivialInstance (by linarith) hab

/-- The trivial instance meets the goal of the variant `any`. -/
theorem trivialGoalAny : GoalAny trivialStrategy trivialInstance 2 := by
  refine ⟨?_, trivialGoalChauffeurs⟩
  simp [SomeExits, trivialInstance]

/-- The trivial instance meets the goal of the variant `one`. -/
theorem trivialGoalOne : GoalOne trivialStrategy trivialInstance 2 := by
  refine ⟨?_, trivialGoalChauffeurs⟩
  simp [OneExit, trivialInstance]

/-- The trivial instance with two exits meets the goal of the variant `two`. -/
theorem trivialGoalTwo : GoalTwo trivialStrategy trivialTwoInstance 2 := by
  refine ⟨?_, ?_⟩
  · have hcard : (trivialTwoInstance.exits : Finset Point).card = 2 :=
      Finset.card_pair_eq_two_iff.mpr east_ne_north
    simp only [TwoExits]
    rw [trivialTwoInstance]
    exact hcard
  · refine ⟨trivialStrategy_speedBounded trivialTwoInstance, ?_⟩
    refine ⟨0, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · rw [trivialStrategy]
      simp [trivialTwoInstance, centre]
    · rw [trivialStrategy]
      simp [trivialTwoInstance, east]
    · intro a b ha hab
      exact trivialStrategy_carry trivialTwoInstance (by linarith) hab

/-- The trivial instance also meets the **rounds reading** of the goal: the pick-up
happens at the round `0` and the evacuation at the round `2`. -/
theorem trivialGoalInRounds :
    GoalInRounds (fun t => trivialStrategy trivialInstance (t : ℝ)) trivialInstance := by
  refine goalInRounds_of_goal trivialGoalChauffeurs ?_ ?_
  · refine ⟨0, by norm_num, by norm_num, ?_, ?_⟩
    · rw [trivialStrategy]
      simp [trivialInstance, centre]
    · intro a b ha hab
      exact trivialStrategy_carry trivialInstance (by linarith) hab
  · exact ⟨2, rfl⟩

/-! ## Sanity: the goals are not trivially true -/

/-- The **stuck strategy**: the active robot never moves. -/
noncomputable def stuckStrategy : Strategy := fun _ _ => centre

/-- The stuck strategy does not meet the goal of the variant `any`: it never reaches
an exit, because the centre of the disk is not on its boundary. -/
theorem stuck_not_goalAny (T : ℝ) : ¬ GoalAny stuckStrategy trivialInstance T := by
  intro h
  obtain ⟨hcount, hg⟩ := h
  obtain ⟨hspeed, ⟨s, hs0, hsT, hscrashed, hexit, hcarry⟩⟩ := hg
  have hmem : centre ∈ ({east} : Finset Point) := by
    have : centre ∈ (↑({east} : Finset Point) : Set Point) := hexit
    exact (Finset.mem_coe).1 this
  rw [Finset.mem_singleton] at hmem
  exact centre_ne_east hmem

/-- The stuck strategy does not meet the goal of the variant `one` either. -/
theorem stuck_not_goalOne (T : ℝ) : ¬ GoalOne stuckStrategy trivialInstance T := by
  intro h
  obtain ⟨hcount, hg⟩ := h
  obtain ⟨hspeed, ⟨s, hs0, hsT, hscrashed, hexit, hcarry⟩⟩ := hg
  have hmem : centre ∈ ({east} : Finset Point) := by
    have : centre ∈ (↑({east} : Finset Point) : Set Point) := hexit
    exact (Finset.mem_coe).1 this
  rw [Finset.mem_singleton] at hmem
  exact centre_ne_east hmem

/-- The stuck strategy does not meet the goal of the variant `two` either. -/
theorem stuck_not_goalTwo (T : ℝ) : ¬ GoalTwo stuckStrategy trivialTwoInstance T := by
  intro h
  obtain ⟨hcount, hg⟩ := h
  obtain ⟨hspeed, ⟨s, hs0, hsT, hscrashed, hexit, hcarry⟩⟩ := hg
  have hmem : centre ∈ ({east, north} : Finset Point) := by
    have : centre ∈ (↑({east, north} : Finset Point) : Set Point) := hexit
    exact (Finset.mem_coe).1 this
  simp at hmem
  rcases hmem with h | h
  · exact centre_ne_east h
  · exact centre_ne_north h

/-- The goal of the family is **not** true of every strategy: the active robot has to
move. -/
theorem goal_not_trivial :
    ¬ (∀ (A : Strategy) (inst : Instance) (T : ℝ), GoalAny A inst T) :=
  fun h => stuck_not_goalAny 2 (h stuckStrategy trivialInstance 2)

/-! ## Sanity: the measure is not vacuous -/

/-- The **optimal evacuation time** of the trivial instance is `2`: the active robot
goes straight to the crashed robot, at the centre, and then carries it to the exit,
which is at distance `1`, at the carrying speed `1/2`. -/
theorem optimum_trivialInstance : trivialInstance.optimum = 2 := by
  have hmem : trivialInstance.optimum ∈ trivialInstance.exitTimes := by
    unfold Instance.optimum
    exact Finset.min'_mem _ _
  obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmem
  rw [← heq]
  rw [trivialInstance] at he
  rw [Finset.mem_singleton] at he
  rw [he]
  simp [trivialInstance, centre, dist_self, norm_east]

/-- The **ratio** of the trivial evacuation is `1`: the trivial strategy takes exactly
the optimal time. -/
theorem ratio_trivial : Ratio 2 trivialInstance = 1 := by
  rw [Ratio, optimum_trivialInstance, competitiveRatio]
  norm_num

end MobilityMatters.Survey.Chauffeuring
