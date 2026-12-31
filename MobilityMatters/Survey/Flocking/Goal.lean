module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Plane.Lights
public import MobilityMatters.Plane.Robots
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The family has no generated model yet.
-/

/-!
# Flocking: the goal of the family, its measures and its defaults

The survey's family `flocking` (`data/problems/flocking.json`, model
`mobile-robots-in-the-plane`) is the problem of a **flock** of **robots** in the
plane: the **followers** follow a designated robot, the **leader**, whose path is
not known in advance, while keeping (approximately) a given **formation** -- a
shape the robots must hold, placed relative to the leader -- and avoiding
**collisions** (two robots at the same position).

The family was posed as a *coordination problem without communication* for
oblivious robots by [Gervasi2004Flocking], and the question was feasibility;
self-stabilising and crash-tolerant flocking followed.  The survey records only
that first treatment, and notes that "the catalogue records only the first formal
treatment [Gervasi2004Flocking] and has not checked its exact assumptions", so
this file does not restate the *guarantees* of that paper; what it reads is its
**model** and its **definitions**, which the survey's own vocabulary follows:

* the **formation** is a configuration with a distinguished point, the **leader**
  ([Gervasi2004Flocking], Definition 1); the remaining points are the
  **followers**;
* the **pattern** is the formation given in input to the followers, in a
  coordinate system with the leader as origin;
* the **slot** of a follower is its position in a target ([Gervasi2004Flocking],
  Definition 3: "we call the followers' positions in a target the *slots* of the
  target");
* a **configuration** is a *set of distinct points* ([Gervasi2004Flocking],
  Definition 1), so the *fleet* -- the current positions of the vehicles -- has
  no **collision** in it: this is the survey's glossary entry "collision: two
  robots at the same position at the same time";
* the vehicles are **anonymous**, **identical**, **oblivious** (they remember
  nothing between two cycles), **asynchronous**, they have **no means of direct
  communication**, they are **points** of the plane, and each of them **sees all
  the others** ([Gervasi2004Flocking], §2).  All of these but the **body** are
  the level-0 values of the axes of the plane model -- the vehicles are points,
  and the survey records `body = point` for the variant -- which is why they
  are the **defaults** of the family below.

This file gives the family its **goal**, its **measures** and its **defaults**,
once.  The family has **one** variant, `basic`, and therefore **one** goal
definition, `Goal`; the other definitions below are the *readings* of that goal
that the survey's own statement and the paper's definitions ask for.

| variant | assumptions (JSON) | Lean component or PENDING (with the layer file) |
|---|---|---|
| `basic` (**standard**) | body = point; visibility = unlimited; opacity = transparent; faults = none | body = point → `Plane.PointConfig`; visibility = unlimited → `Plane.SeesUnlimited`; opacity = transparent → `Plane.SeesTransparent`; faults = none → `Plane.PlaneNoFaults`; scheduler = async → `Schedule.IsAsync`; memory = oblivious → `Plane.OBLOT`; frames = none → `Plane.NoAgreement`; movement = non-rigid → `Plane.NonRigidMove` (δ); multiplicity = none → `Common.Multiplicity.none`; algorithm = deterministic → `Plane.DeterministicCompute`; ids = anonymous → `Plane.AnonymousRobots`; **goal** → `Goal` (= `Specs.Flocks`); the **model** → **PENDING** `MobilityMatters/Survey/Flocking/Basic.lean` |

The axes the JSON does not record for the variant -- **scheduler**, **memory**,
**frames**, **movement**, **multiplicity**, **algorithm** and **ids** -- take the
level-0 value of the axis, and those values are the model of
[Gervasi2004Flocking] itself (asynchronous, memoryless, without communication,
without a common coordinate system, with non-rigid moves, deterministic and
anonymous).  The family **ignores no axis** (`data/problems/flocking.json`,
`ignore_axes` is the empty list).

## The goal of the family

The goal is the **specification of the family**, `Specs.Flocks`
(`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: flocking`), *reused* and
not restated: "the robots keep a formation (up to translation) while following a
leader's trajectory `ℓ`, with offsets `F i`".  The offsets `F i` are the
**slots** of the formation, one per robot; the leader's own offset is the origin.

The survey's statement asks for the formation to be kept "*(approximately)*" and
for the robots to avoid **collisions**, and the paper distinguishes the *exact*
from the *approximate* flocking ([Gervasi2004Flocking], Definitions 5, 6 and 7).
The readings below are therefore:

| reading | the goal | Lean |
|---|---|---|
| the goal of the variant `basic` | the formation is kept **exactly**: every robot is at its slot, the pattern being translated with the leader | `Goal` (= `Specs.Flocks`) |
| the **approximate** formation | every robot is within the distance `ε` of its slot | `GoalApprox ε` |
| **no collision** | the fleet is a *configuration*: no two robots at the same position | `NoCollision` |
| the statement of the family read literally | the approximate formation **and** no collision | `GoalSafe ε` |

The **D-distance** of [Gervasi2004Flocking], Definition 2 -- the degree of
success of a flock, minimised over the matchings of the robots to the slots --
and the **undirected target** of Definition 3 -- the pattern translated *and
rotated* by an arbitrary angle -- are **PENDING** in
`MobilityMatters/Specs/Plane.lean`: the specification of the family fixes the
orientation of the pattern and the assignment of the robots to the slots, and
the model layer has to say which of the two the results of the survey are about.
Note that the paper itself observes that "the exact flocking variants cannot be
solved in our model" ([Gervasi2004Flocking], §3.1, after Definition 7): the
results it proves are about the two *approximate* variants, under the conditions
of §3.2 on the speeds of the leader and of the followers.  The survey records
the result of the paper with the time measure "finite" and the note "the exact
assumptions and guarantees were not read in the paper"; the **goal layer**
therefore provides both readings, and the *model* layer is where the question
which of them the recorded result is about has to be settled.

### The audit of hub task 253 (18 Nov 2026)

APPROVED by the coordinator (ruling of 18 Nov 2026).

* **G1, the main goal.** `Goal` (= `Specs.Flocks`) is **exact** flocking with a **fixed**
  assignment of the robots to the slots and a **fixed** orientation of the pattern.  That is
  the variant the paper calls unsolvable: \"The exact flocking variants cannot be solved in our
  model ... we will concentrate on the two variants of approximate flocking\"
  ([Gervasi2004Flocking] p. 329).  The paper's target is `D(E, T) ≤ ε`, the D-distance
  minimised over all matchings of the anonymous robots to the slots, against a target that is
  rotated by an arbitrary angle (undirected) or by the leader's heading (directed)
  (Definitions 2-7, pp. 327-329).  `GoalApprox` is slot-wise with a fixed assignment, so it is
  not `D(E, T) ≤ ε` either; the D-distance stays PENDING (no row reads it).
* **K1, a common unit of length.** The followers share the unit of length of the pattern
  (p. 334, requirement 3 of the algorithm); no axis of the plane model records it.
* **K2, the pattern as input.** The pattern is given to the followers in input, in the
  leader's coordinate system (p. 326).
* **The leader** is an adversarial trajectory, bounded only by the speed conditions of §3.2;
  it is not a robot that runs the followers' algorithm.

| record | source | Lean name | status |
|---|---|---|---|
| R1, result \"time finite, 0 colours\" | [Gervasi2004Flocking]: no theorem; §4.2 p. 334 \"statistically solves\" the approximate variants; §5 p. 337 \"does not guarantee convergence\" | `Claims.flocking.obligation_Gervasi2004Flocking_basic_0` | NOT STATED (formalize.py, coordinator step 2b): the source gives an algorithm with simulations only |
| R2, optimality of the colours (0) | 0 colours is the OBLOT assumption (`colours_oblivious`), not an optimality result; its upper half presupposes the solvability R1 lacks | `Claims.flocking.obligation_optimal_colours_basic` | NOT STATED (formalize.py, coordinator step 2b) |
| R3, optimality of the time | survey \"unknown\" | no declaration | unknown (FAITHFUL) |

The variant has **no model** (brief erratum E1): every claim is over an arbitrary `Model`.
The sanity pair is at the goal layer only, proved below: `goal_trivialRun` and
`goalApprox_trivialRun` (some run meets the goal), `not_goal_togetherRun` and
`not_goalApprox_togetherRun` (not every run does).  Report-only facts of the paper, kept in
the tracker: exact flocking is said to be unsolvable (p. 329, asserted, not proved); patterns
that are not lb-symmetric cannot be formed by any deterministic algorithm (§6.3 p. 341, a
symmetry sketch).

## The measures

* the **time**: "rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task is done;
  'finite' when only solvability is known" (`data/problems/flocking.json`,
  `measures`).  The round measure is `FlockingTime`, the first round from which
  the formation is kept; the **epoch** measure of the asynchronous scheduler --
  the scheduler the family assumes -- is **PENDING**, in
  `MobilityMatters/Common/Goals.lean`, next to `FirstTime` and `StopTime`.
* the **colours**: "colours of the light per robot (0 for oblivious robots)".  The
  vehicles of [Gervasi2004Flocking] have "no means of direct communication" and
  no memory at all, so they carry no light and the survey counts **no** colour
  for them; the measure is `Colours`.

## What is proved here

* the goal of the family **is** the specification `Specs.Flocks`
  (`goal_iff_flocks`), and it is the temporal goal "from some round on the
  formation is kept" (`goal_iff_keepsFormation`);
* the **readings are ordered**: the exact formation implies the approximate one
  (`goal_imp_goalApprox`), the approximate one with error `0` is the exact one
  (`goalApprox_zero_imp_goal`), and the exact formation with **distinct slots**
  is a **safe** flock (`goal_imp_goalSafe`, `goal_imp_noCollisionFrom`);
* the goal says where the **leader** is (`goal_imp_leaderAt`);
* the **measures**: the flocking time is the first round from which the
  formation is kept (`flockingTime_spec`, `flockingTime_le`,
  `flockingTime_eq_zero`), and the colours are `0` for oblivious robots
  (`colours_oblivious`);
* every goal of the family is **satisfiable on a trivial instance**
  (`goal_trivialRun`, `goalApprox_trivialRun`, `goalSafe_trivialRun`,
  `noCollision_trivialRun`), and **none of them is met by every run**
  (`not_goal_togetherRun`, `not_goalApprox_togetherRun`,
  `not_goalSafe_togetherRun`, `not_noCollision_togetherRun`);
* the **defaults** of the family agree with the assumptions the generated file
  records for the variant (`basicAssumptions_agrees_with_claims`,
  `defaultAssumptions_agrees_with_claims`), every axis of the model has a
  value in them (`basicAssumptions_has_every_axis`, `basicAssumptions_axes`),
  and the family ignores no axis (`defaultAssumptions_no_ignored_axis`).

No result of the survey is proved here: the results of the family are statements
about *algorithms*, and the models of the variants -- with their schedules, their
frames, their snapshots and their colours -- are built in the layer above this
one (`MobilityMatters/Survey/Flocking/Basic.lean`).

[Gervasi2004Flocking]: https://doi.org/10.1016/j.dam.2003.11.010
-/

namespace MobilityMatters.Survey.Flocking

open MobilityMatters.Common (System Algorithm Execution Configuration)
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Specs
open MobilityMatters.Formalization

open Classical

variable {n : ℕ}

/-! ## The run -/

/-- The **positions** of the entities of an execution, round by round: the run that
the goals of the survey are about. -/
def execPositions {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) : ℕ → ι → sys.Pos :=
  fun t i => (e.conf t i).1.1

/-! ## The formation and its slots -/

/-- The **formation** of a flock of `n` robots: the **slot** of every robot, given
as an offset from the **leader**.

* the **leader** is the designated robot whose path the others follow; it is a
  distinguished point of the formation ([Gervasi2004Flocking], Definition 1);
* the other robots are the **followers**, and the offset of each of them is its
  **slot** -- the position it is to hold in the formation
  ([Gervasi2004Flocking], Definition 3);
* the leader's own slot is the **origin**: the leader does not offset itself, and
  the pattern is given in a coordinate system with the leader as origin
  ([Gervasi2004Flocking], §3.1). -/
structure Formation (n : ℕ) where
  /-- the index of the **leader**, the robot the others follow -/
  leader : Fin n
  /-- the **slot** of every robot: the offset of its position from the leader's -/
  slot : Fin n → P
  /-- the leader's own slot is the origin -/
  leader_slot : slot leader = 0

/-- The **followers** of a formation: every robot but the leader. -/
def Formation.followers (f : Formation n) : Finset (Fin n) :=
  Finset.univ.erase f.leader

/-- The leader is not one of its own followers. -/
theorem Formation.leader_not_follower (f : Formation n) :
    f.leader ∉ f.followers := by
  simp [Formation.followers]

/-- The **slots** of a formation are **distinct**: no two robots share a slot.
This is the condition that makes the formation **collision-free** when it is
kept exactly -- the robots stand at distinct points. -/
def Formation.DistinctSlots (f : Formation n) : Prop :=
  ∀ i j, i ≠ j → f.slot i ≠ f.slot j

/-- The **radius** of a formation: a bound on the distance from the leader to
each of its slots.  [Gervasi2004Flocking], Definition 1, calls the maximum of
those distances the radius `R_F` of the formation; the condition
`v_L + ω_L · R_P < min_i v_f` of §3.2 is a **precondition** of the results of
that paper -- a condition on the speeds of the vehicles and on the instance --
and not part of the model. -/
def Formation.radius (f : Formation n) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ i, dist (f.slot i) 0 ≤ R

/-! ## The goal of the family -/

-- problem: flocking
/-- **The goal of the family `flocking`**: the robots keep the formation `F`
relative to the path `ℓ` of the **leader**: from some round on, the robot `i` is
at the point `ℓ t + F i` in the round `t`, the offsets `F i` being the **slots**
of the formation.

This is the **specification of the family**, `Specs.Flocks`
(`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: flocking`), *reused*
and not restated: "the robots keep a formation (up to translation) while
following a leader's trajectory `ℓ`, with offsets `F i`".  It is the goal of
the variant `basic`, the only variant of the family. -/
def Goal (c : ℕ → Config n) (ℓ : ℕ → P) (F : Fin n → P) : Prop :=
  Specs.Flocks c ℓ F

/-- The goal of the family **is** the specification of the family. -/
theorem goal_iff_flocks {c : ℕ → Config n} {ℓ : ℕ → P} {F : Fin n → P} :
    Goal c ℓ F ↔ Specs.Flocks c ℓ F := Iff.rfl

/-- The **predicate of the time measure**: the formation is kept from the round
`T` on.  The goal of the family is the temporal goal "from some round on ..."
of `Common/Goals.lean`, with the predicate read at the round of the
configuration: the formation depends on the round, because the leader moves. -/
def KeepsFormation (c : ℕ → Config n) (ℓ : ℕ → P) (F : Fin n → P) (T : ℕ) : Prop :=
  ∀ t ≥ T, ∀ i, c t i = ℓ t + F i

/-- The goal of the family **is** the temporal goal "from some round on the
formation is kept". -/
theorem goal_iff_keepsFormation {c : ℕ → Config n} {ℓ : ℕ → P} {F : Fin n → P} :
    Goal c ℓ F ↔ ∃ T, KeepsFormation c ℓ F T := Iff.rfl

/-! ## The readings of the goal -/

/-- The **approximate formation**: from some round on, every robot is within the
distance `ε` of its **slot** -- the point of the formation that belongs to it,
that is, the leader's position plus its offset.

This is the reading of the survey's statement that the followers keep the
formation "*(approximately)*", and it is the slot-wise reading of the
approximate formation of [Gervasi2004Flocking], Definition 6.  The paper
measures the degree of success of a flock by the **D-distance** of Definition 2
-- the sum of the distances, minimised over the matchings of the robots to the
slots -- which is **PENDING** in `MobilityMatters/Specs/Plane.lean`. -/
def GoalApprox (ε : ℝ) (c : ℕ → Config n) (ℓ : ℕ → P) (F : Fin n → P) : Prop :=
  ∃ T, ∀ t ≥ T, ∀ i, dist (c t i) (ℓ t + F i) ≤ ε

/-- A **collision**: two robots at the same position at the same time -- the
"collision" of the survey's glossary. -/
def Collision (c : ℕ → Config n) (t : ℕ) (i j : Fin n) : Prop :=
  c t i = c t j

/-- **No collision**: the fleet is a *configuration* in the sense of
[Gervasi2004Flocking], Definition 1 -- "a set of distinct points" -- that is, no
two robots are at the same position at the same time. -/
def NoCollision (c : ℕ → Config n) : Prop :=
  ∀ t, Function.Injective (c t)

/-- **The goal of the family, read as the survey's statement reads it**: from some
round on, the followers keep the formation -- within the distance `ε` -- and no
two robots are at the same position. -/
def GoalSafe (ε : ℝ) (c : ℕ → Config n) (ℓ : ℕ → P) (F : Fin n → P) : Prop :=
  ∃ T, (∀ t ≥ T, ∀ i, dist (c t i) (ℓ t + F i) ≤ ε) ∧ (∀ t ≥ T, Function.Injective (c t))

/-- **Keeping the formation exactly is keeping it approximately**: the exact
formation is the approximate one with error `0`. -/
theorem goal_imp_goalApprox {c : ℕ → Config n} {ℓ : ℕ → P} {F : Fin n → P} {ε : ℝ}
    (hε : 0 ≤ ε) (h : Goal c ℓ F) : GoalApprox ε c ℓ F := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun t ht i => ?_⟩
  rw [hT t ht i]
  simpa using hε

/-- **The approximate formation with error `0` is the exact formation**: a robot
that is within distance `0` of its slot is at its slot. -/
theorem goalApprox_zero_imp_goal {c : ℕ → Config n} {ℓ : ℕ → P} {F : Fin n → P}
    (h : GoalApprox 0 c ℓ F) : Goal c ℓ F := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun t ht i => ?_⟩
  have hd : dist (c t i) (ℓ t + F i) ≤ 0 := hT t ht i
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

/-- **Keeping the formation exactly, with distinct slots, is collision-free**:
from the round at which the formation is kept on, the robots stand at distinct
points.  This is the "avoiding collisions" half of the survey's statement, for
the case in which the formation is kept exactly. -/
theorem goal_imp_noCollisionFrom {c : ℕ → Config n} {ℓ : ℕ → P} {F : Fin n → P}
    (h : Goal c ℓ F) (hslots : ∀ i j, i ≠ j → F i ≠ F j) :
    ∃ T, ∀ t ≥ T, Function.Injective (c t) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  intro i j heq
  have h1 := hT t ht i
  have h2 := hT t ht j
  have h3 : F i = F j := by
    apply add_left_cancel
    calc ℓ t + F i = c t i := h1.symm
      _ = c t j := heq
      _ = ℓ t + F j := h2
  by_contra hcon
  exact absurd h3 (hslots i j hcon)

/-- **The exact formation, with distinct slots, is a safe flock**: the followers
keep the formation and no two of them are at the same position. -/
theorem goal_imp_goalSafe {c : ℕ → Config n} {ℓ : ℕ → P} {F : Fin n → P} {ε : ℝ}
    (hε : 0 ≤ ε) (h : Goal c ℓ F) (hslots : ∀ i j, i ≠ j → F i ≠ F j) :
    GoalSafe ε c ℓ F := by
  obtain ⟨T, hinj⟩ := goal_imp_noCollisionFrom h hslots
  obtain ⟨T', hT⟩ := h
  refine ⟨max T T', ?_, ?_⟩
  · intro t ht i
    rw [hT t (le_trans (le_max_right T T') ht) i]
    simpa using hε
  · intro t ht
    exact hinj t (le_trans (le_max_left T T') ht)

/-- **A safe flock with error `0` keeps the formation exactly**. -/
theorem goalSafe_zero_imp_goal {c : ℕ → Config n} {ℓ : ℕ → P} {F : Fin n → P}
    (h : GoalSafe 0 c ℓ F) : Goal c ℓ F := by
  obtain ⟨T, hT, _⟩ := h
  refine ⟨T, fun t ht i => ?_⟩
  have hd : dist (c t i) (ℓ t + F i) ≤ 0 := hT t ht i
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

/-- **The approximate formation with error `0` and distinct slots is a safe
flock**. -/
theorem goalApprox_zero_imp_goalSafe {c : ℕ → Config n} {ℓ : ℕ → P} {F : Fin n → P}
    (h : GoalApprox 0 c ℓ F) (hslots : ∀ i j, i ≠ j → F i ≠ F j) :
    GoalSafe 0 c ℓ F :=
  goal_imp_goalSafe (ε := 0) (by norm_num) (goalApprox_zero_imp_goal h) hslots

/-! ## The leader -/

/-- The **leader** of a run: the robot whose path is the path `ℓ`.  The followers
"do not know the path that the leader will follow" ([Gervasi2004Flocking], §2),
so the path is data of the goal, and not of the algorithm. -/
def LeaderAt (c : ℕ → Config n) (ℓ : ℕ → P) (l : Fin n) : Prop :=
  ∀ t, c t l = ℓ t

/-- **The goal says where the leader is**: the leader is at the point `ℓ t` in
every round from the round at which the formation is kept on. -/
theorem goal_imp_leaderAt {c : ℕ → Config n} {ℓ : ℕ → P} {F : Fin n → P}
    {l : Fin n} (h : Goal c ℓ F) (hl : F l = 0) :
    ∃ T, ∀ t ≥ T, c t l = ℓ t := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  have h' := hT t ht l
  rwa [hl, add_zero] at h'

/-! ## The instance -/

/-- An **instance** of flocking: the configuration the robots start in, and the
**formation** they must keep.  The path of the **leader** is *not* part of the
instance: the leader "acts independently from the others" and the followers do
not know its path in advance ([Gervasi2004Flocking], §2). -/
structure Instance (n : ℕ) where
  /-- the configuration the robots start in -/
  start : Config n
  /-- the formation: the leader, and the slot of every robot -/
  formation : Formation n

/-- The goal of an **instance** of the family: the run starts at the
configuration of the instance, and the flock keeps the formation of the instance
from some round on. -/
def Instance.goal (inst : Instance n) (c : ℕ → Config n) (ℓ : ℕ → P) : Prop :=
  c 0 = inst.start ∧ Goal c ℓ inst.formation.slot

/-- The goal of an instance says where the **leader** of the instance is. -/
theorem Instance.leaderAt_of_goal {inst : Instance n} {c : ℕ → Config n} {ℓ : ℕ → P}
    (h : inst.goal c ℓ) :
    ∃ T, ∀ t ≥ T, c t inst.formation.leader = ℓ t :=
  goal_imp_leaderAt h.2 inst.formation.leader_slot

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The goal of the family, read on an **execution** of a Look–Compute–Move
system whose positions are points of the plane: the positions of the robots keep
the formation `F` relative to the path `ℓ` of the leader.  The hypothesis `hpos`
says that the positions of the system are points of the plane; for the plane's
own system (`Plane.planeSystem`, in `Plane/LCM.lean`) it holds by definition,
and the goal layer does not depend on that file. -/
def ExecGoal {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (ℓ : ℕ → P) (F : Fin n → P) (hpos : sys.Pos = P) : Prop :=
  Goal (fun t i => Eq.mpr hpos.symm ((e.conf t i).1.1)) ℓ F

/-! ## The measures -/

/-- The **flocking time**: the first round from which the formation is kept.
This is the survey's measure `time` for this family ("rounds (FSYNC, SSYNC) or
epochs (ASYNC) until the task is done"), read on the round-based schedulers;
the **epoch** measure of the asynchronous scheduler -- the one the family
assumes -- is PENDING, in `MobilityMatters/Common/Goals.lean`, next to
`FirstTime` and `StopTime`. -/
noncomputable abbrev FlockingTime (c : ℕ → Config n) (ℓ : ℕ → P) (F : Fin n → P)
    (h : ∃ T, KeepsFormation c ℓ F T) : ℕ :=
  Measures.firstTime (P := KeepsFormation c ℓ F) (c := fun t => t) h

/-- In the round of the flocking time the formation is kept, and it is kept from
that round on. -/
theorem flockingTime_spec {c : ℕ → Config n} {ℓ : ℕ → P} {F : Fin n → P}
    {h : ∃ T, KeepsFormation c ℓ F T} :
    KeepsFormation c ℓ F (FlockingTime c ℓ F h) :=
  Measures.firstTime_spec (P := KeepsFormation c ℓ F) (c := fun t => t) (h := h)

/-- The flocking time is the least round from which the formation is kept. -/
theorem flockingTime_le {c : ℕ → Config n} {ℓ : ℕ → P} {F : Fin n → P}
    {h : ∃ T, KeepsFormation c ℓ F T} {t : ℕ} (ht : KeepsFormation c ℓ F t) :
    FlockingTime c ℓ F h ≤ t :=
  Measures.firstTime_le (P := KeepsFormation c ℓ F) (c := fun t => t) (h := h) ht

/-- The flocking time is `0` exactly when the formation is kept from the first
round on. -/
theorem flockingTime_eq_zero {c : ℕ → Config n} {ℓ : ℕ → P} {F : Fin n → P}
    {h : ∃ T, KeepsFormation c ℓ F T} :
    FlockingTime c ℓ F h = 0 ↔ KeepsFormation c ℓ F 0 :=
  (Measures.firstTime_eq_zero_iff (P := KeepsFormation c ℓ F) (c := fun t => t) (h := h))

/-- The **colours** measure of the family: the number of colours of the light
that each robot carries.  The robots of the family are **oblivious** -- they
carry no light at all, and they have "no means of direct communication"
([Gervasi2004Flocking], §2) -- so the survey counts **no** colour for them
("0 colours" for the variant `basic`). -/
abbrev Colours (m : LightModel) (c : ℕ) : ℕ :=
  Common.Lights.colours (Common.LightAccess.ofPlane m) c

/-- Oblivious robots carry no light: the colour measure is `0`. -/
theorem colours_oblivious (c : ℕ) : Colours OBLOT c = 0 := by
  rw [Colours]
  exact Common.Lights.colours_ofPlane_oblivious c

/-- A robot that carries a light has one colour for each colour of the light. -/
theorem colours_of_light {c : ℕ} {m : LightModel} (hm : m.own || m.others) :
    Colours m c = c := by
  rw [Colours, Common.Lights.colours_ofPlane]
  simp [hm]

/-! ## The defaults of the family -/
/-- The **standard variant** of the family: `basic`, the one the survey marks
`standard` (`data/problems/flocking.json`). -/
def standardVariant : String := "basic"

/-- The **level-0 value** of every axis of the model `mobile-robots-in-the-plane`:
the value that assumes nothing (`data/models/mobile-robots-in-the-plane.json`,
`axes`), in the order the survey records the axes (`axis_order`).  These are the
values the axes that the variant of the family does not record take. -/
def planeDefaults : Assumptions :=
  [("body", "fat"), ("visibility", "limited"), ("opacity", "opaque"),
    ("faults", "byzantine"), ("scheduler", "async"), ("memory", "oblivious"),
    ("frames", "none"), ("movement", "non-rigid"), ("multiplicity", "none"),
    ("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **axes** of the model `mobile-robots-in-the-plane`: the names of the axes
of `planeDefaults`. -/
def planeAxes : List String := planeDefaults.map Prod.fst

/-- The **assumptions** of the variant `basic`: the ones the survey records for
it, completed by the level-0 value of every axis it does not record. -/
def basicAssumptions : Assumptions :=
  [("body", "point"), ("visibility", "unlimited"), ("opacity", "transparent"),
    ("faults", "none"), ("scheduler", "async"), ("memory", "oblivious"),
    ("frames", "none"), ("movement", "non-rigid"), ("multiplicity", "none"),
    ("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **default assumptions** of the family: the assumptions of the standard
variant `basic`. -/
def defaultAssumptions : Assumptions := basicAssumptions

/-- The **axes the family ignores**: none.  The survey's data records no ignored
axis for this family (`data/problems/flocking.json`, `ignore_axes` is the empty
list): the axes the variant does not fix take the level-0 value of the axis, and
those values are `planeDefaults` above. -/
def ignoredAxes : List String := []

/-- The **axes** of the assumptions of the variant `basic` are the axes of the
model: the variant records a value for every one of them. -/
theorem basicAssumptions_axes : (basicAssumptions.map Prod.fst) = planeAxes := by
  rfl

/-- **Every axis of the model has a value** in the assumptions of the variant
`basic`: the ones the survey records keep their value, and the others take the
level-0 value of the axis. -/
theorem basicAssumptions_has_every_axis :
    ∀ a ∈ planeAxes, ∃ v, (a, v) ∈ basicAssumptions := by
  intro a ha
  rw [← basicAssumptions_axes] at ha
  obtain ⟨x, hx, hfst⟩ := List.mem_map.1 ha
  rcases x with ⟨a', v⟩
  refine ⟨v, ?_⟩
  have h : a' = a := hfst
  subst h
  exact hx

/-- The default assumptions of the family record nothing on the axes the family
ignores. -/
theorem defaultAssumptions_no_ignored_axis :
    ∀ p ∈ defaultAssumptions, p.1 ∉ ignoredAxes := by
  simp [defaultAssumptions, ignoredAxes, basicAssumptions]

/-! ## The trivial instance -/

/-- The **origin** of the plane, where the leader of the trivial instance
stands. -/
def origin : P := !₂[0, 0]

/-- The **slot** of the follower of the trivial instance: one unit to the east of
the leader. -/
def eastSlot : P := !₂[1, 0]

/-- The **path** of the leader of the trivial instance: the leader does not move. -/
def stillPath : ℕ → P := fun _ => origin

/-- The **formation** of the trivial instance: the first robot is the leader, and
the follower keeps the slot one unit to the east of it. -/
def trivialFormation : Formation 2 where
  leader := 0
  slot := fun i => if i.val = 0 then 0 else eastSlot
  leader_slot := by simp

/-- The **run** of the trivial instance: the leader stands at the origin, the
follower at its slot, and both stay there. -/
def trivialRun : ℕ → Config 2 := fun _ i => if i.val = 0 then origin else origin + eastSlot

/-- The run in which the two robots stand at the same point: the follower is not
at its slot, and the two robots collide. -/
def togetherRun : ℕ → Config 2 := fun _ _ => origin

/-- The distance between the origin and the point one unit to the east. -/
theorem dist_origin_eastSlot : dist (origin : P) eastSlot = 1 := by
  have h3 : dist (!₂[0, 0] : P) (!₂[1, 0] : P) = 1 := by
    have h2 : dist (!₂[0, 0] : P) (!₂[1, 0] : P) ^ 2 = (1 : ℝ) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_two]
      norm_num
    have h0 : 0 ≤ dist (!₂[0, 0] : P) (!₂[1, 0] : P) := dist_nonneg
    nlinarith [sq_nonneg (dist (!₂[0, 0] : P) (!₂[1, 0] : P) - 1)]
  simpa [origin, eastSlot] using h3

/-- The distance between the slot of the follower and the origin. -/
theorem dist_eastSlot_zero : dist (eastSlot : P) 0 = 1 := by
  have h3 : dist (!₂[1, 0] : P) 0 = 1 := by
    have h2 : dist (!₂[1, 0] : P) 0 ^ 2 = (1 : ℝ) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_two]
      norm_num
    have h0 : 0 ≤ dist (!₂[1, 0] : P) 0 := dist_nonneg
    nlinarith [sq_nonneg (dist (!₂[1, 0] : P) 0 - 1)]
  simpa [eastSlot] using h3

/-- The slot of the follower is not the origin: the follower is not at the
leader's own point. -/
theorem eastSlot_ne_zero : eastSlot ≠ 0 := by
  intro h
  have hd : dist eastSlot 0 = 0 := by rw [h, dist_self]
  rw [dist_eastSlot_zero] at hd
  norm_num at hd

/-- The origin and the slot of the follower are two different points. -/
theorem origin_add_eastSlot_ne : origin ≠ origin + eastSlot := by
  intro h
  have h' : origin + 0 = origin + eastSlot := by simpa using h
  have h'' : 0 = eastSlot := add_left_cancel h'
  exact eastSlot_ne_zero h''.symm

/-- The **slots** of the formation of the trivial instance are distinct. -/
theorem trivialFormation_distinctSlots : trivialFormation.DistinctSlots := by
  intro i j hij
  by_cases hi : i.val = 0
  · by_cases hj : j.val = 0
    · have h : i = j := Fin.ext (by omega)
      exact absurd h hij
    · have h1 : trivialFormation.slot i = 0 := by
        show (if i.val = 0 then 0 else eastSlot) = 0
        rw [ite_eq_left hi]
      have h2 : trivialFormation.slot j = eastSlot := by
        show (if j.val = 0 then 0 else eastSlot) = eastSlot
        rw [ite_eq_right hj]
      intro h
      rw [h1, h2] at h
      exact eastSlot_ne_zero h.symm
  · by_cases hj : j.val = 0
    · have h1 : trivialFormation.slot i = eastSlot := by
        show (if i.val = 0 then 0 else eastSlot) = eastSlot
        rw [ite_eq_right hi]
      have h2 : trivialFormation.slot j = 0 := by
        show (if j.val = 0 then 0 else eastSlot) = 0
        rw [ite_eq_left hj]
      intro h
      rw [h1, h2] at h
      exact eastSlot_ne_zero h
    · have h : i = j := Fin.ext (by omega)
      exact absurd h hij

/-! ## Sanity: the goals can be met -/

/-- **The goal of the family is satisfiable**: the leader stands at the origin,
the follower at its slot, and the formation is kept from the first round on. -/
theorem goal_trivialRun : Goal trivialRun stillPath trivialFormation.slot := by
  refine ⟨0, fun t ht i => ?_⟩
  by_cases hi : i.val = 0
  · have h1 : trivialRun t i = origin := by
      show (if i.val = 0 then origin else origin + eastSlot) = origin
      rw [ite_eq_left hi]
    have h2 : stillPath t = origin := rfl
    have h3 : trivialFormation.slot i = 0 := by
      show (if i.val = 0 then 0 else eastSlot) = 0
      rw [ite_eq_left hi]
    rw [h1, h2, h3]
    simp
  · have h1 : trivialRun t i = origin + eastSlot := by
      show (if i.val = 0 then origin else origin + eastSlot) = origin + eastSlot
      rw [ite_eq_right hi]
    have h2 : stillPath t = origin := rfl
    have h3 : trivialFormation.slot i = eastSlot := by
      show (if i.val = 0 then 0 else eastSlot) = eastSlot
      rw [ite_eq_right hi]
    rw [h1, h2, h3]

/-- **The approximate formation is satisfiable**: the same trivial instance keeps
the formation within any error. -/
theorem goalApprox_trivialRun {ε : ℝ} (hε : 0 ≤ ε) :
    GoalApprox ε trivialRun stillPath trivialFormation.slot :=
  goal_imp_goalApprox hε goal_trivialRun

/-- **The safe flock is satisfiable**: the same trivial instance keeps the
formation and has no collision. -/
theorem goalSafe_trivialRun {ε : ℝ} (hε : 0 ≤ ε) :
    GoalSafe ε trivialRun stillPath trivialFormation.slot :=
  goal_imp_goalSafe hε goal_trivialRun (by
    intro i j hij
    exact trivialFormation_distinctSlots i j hij)

/-! ## Sanity: the goals are not met by every run -/

/-- **The goal of the family is not met by every run**: two robots that stand at
the same point do not keep the formation, because the follower is not at its
slot. -/
theorem not_goal_togetherRun : ¬ Goal togetherRun stillPath trivialFormation.slot := by
  rintro ⟨T, hT⟩
  have h1 : togetherRun T 1 = stillPath T + trivialFormation.slot 1 := hT T le_rfl 1
  have h2 : togetherRun T 1 = origin := rfl
  have h3 : stillPath T = origin := rfl
  have h4 : trivialFormation.slot 1 = eastSlot := by simp [trivialFormation]
  rw [h2, h3, h4] at h1
  exact origin_add_eastSlot_ne h1

/-- **The approximate formation is not met by every run**: the same run does not
keep the formation, not even with the error `0`. -/
theorem not_goalApprox_togetherRun : ¬ GoalApprox 0 togetherRun stillPath
    trivialFormation.slot :=
  fun h => not_goal_togetherRun (goalApprox_zero_imp_goal h)

/-- **The safe flock is not met by every run**: the two robots of that run stand
at the same point, and so they collide. -/
theorem not_goalSafe_togetherRun {ε : ℝ} : ¬ GoalSafe ε togetherRun stillPath
    trivialFormation.slot := by
  rintro ⟨T, _, hinj⟩
  have hinj' : Function.Injective (togetherRun T) := hinj T le_rfl
  have h1 : togetherRun T 0 = togetherRun T 1 := rfl
  have h2 : (0 : Fin 2) = 1 := @hinj' 0 1 h1
  exact absurd h2 (by decide)

/-- The two robots of the trivial instance stand at **distinct** points: the
trivial flock has no collision. -/
theorem noCollision_trivialRun : NoCollision trivialRun := by
  intro t i j hij
  by_cases hi : i.val = 0
  · by_cases hj : j.val = 0
    · have h : i = j := Fin.ext (by omega)
      exact h
    · have h1 : trivialRun t i = origin := by
        show (if i.val = 0 then origin else origin + eastSlot) = origin
        rw [ite_eq_left hi]
      have h2 : trivialRun t j = origin + eastSlot := by
        show (if j.val = 0 then origin else origin + eastSlot) = origin + eastSlot
        rw [ite_eq_right hj]
      rw [h1, h2] at hij
      exact (origin_add_eastSlot_ne hij).elim
  · by_cases hj : j.val = 0
    · have h1 : trivialRun t i = origin + eastSlot := by
        show (if i.val = 0 then origin else origin + eastSlot) = origin + eastSlot
        rw [ite_eq_right hi]
      have h2 : trivialRun t j = origin := by
        show (if j.val = 0 then origin else origin + eastSlot) = origin
        rw [ite_eq_left hj]
      rw [h1, h2] at hij
      exact (origin_add_eastSlot_ne hij.symm).elim
    · have h : i = j := Fin.ext (by omega)
      exact h

/-- **No collision is not met by every run**: the two robots of the run in which
they stand at the same point do collide. -/
theorem not_noCollision_togetherRun : ¬ NoCollision togetherRun := by
  intro h
  have h' : Function.Injective (togetherRun 0) := h 0
  have h1 : togetherRun 0 0 = togetherRun 0 1 := rfl
  have h2 : (0 : Fin 2) = 1 := @h' 0 1 h1
  exact absurd h2 (by decide)

end MobilityMatters.Survey.Flocking
