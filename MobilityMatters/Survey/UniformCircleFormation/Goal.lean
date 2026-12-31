module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Plane.Robots
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Survey.PatternFormation.Goal
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/UniformCircleFormation/Models.lean`.
-/

/-!
# Uniform circle formation: the goal of the family, its measures and its defaults

The survey's family `uniform-circle-formation`
(`data/problems/uniform-circle-formation.json`) is the family of **mobile robots in
the plane** that must form a **regular `n`-gon**: "$n$ robots start at distinct
points and must reach the vertices of a regular $n$-gon (in any position and size)
and stay there".  It is the *special case of pattern formation* in which the
target is the regular $n$-gon, and it is the successor of **circle formation**
([Defago2002Circle]), in which the robots only have to reach one circle.

The **robots** are points of the plane; they are **identical**, and the **scheduler**
-- the adversary that decides the **activation** of each robot -- may be
**ASYNC** (each phase of each **Look–Compute–Move** cycle takes any finite time),
**SSYNC**, **FSYNC**, and so on.  The **goal** of the family does not depend on the
scheduler: what the robots must achieve is the same in every variant, and what
changes from one variant to another is what they are *allowed* to do -- whether
they carry **lights**, whether they are **opaque**, whether they agree on a
**local coordinate system**, and whether their moves are **rigid**.

This file writes the **goal** of the family **once**, together with its
**measures** and its **defaults**, on top of `MobilityMatters.Common.Goals` (the
temporal vocabulary shared by every model) and `MobilityMatters.Common.Round` (the
Look–Compute–Move engine), reusing the **spec predicate** of the family,
`MobilityMatters.Specs.FormsRegularPolygon` (`MobilityMatters/Specs/Plane.lean`,
tagged `-- problem: uniform-circle-formation`).

## The goal

The specification of the family says that the robots *reach* the vertices of a
regular $n$-gon and *stay there*.  The two halves are read here as:

* the **configuration** is the set of vertices of a regular $n$-gon
  (`IsRegularPolygon`): a centre `o`, a radius `r > 0`, an angle `θ`, and a
  bijection `σ` of the robots onto the vertices -- one robot on each **vertex**;
* the robots **keep** it: from some round on the configuration does not change
  (`FinishedAt`).

The survey's own **precondition** -- the robots start at **distinct** points -- is
a condition on the **instance**, not on the goal: it is recorded in `Instance`,
and the family's goal `GoalFrom` quantifies over the starts that satisfy it.  The
precondition is not cosmetic: two robots that start at the same point get the same
**snapshot**, and if the adversary gives them the same **local coordinate system**
and activates them together, they move together for ever, so the regular $n$-gon,
which has $n$ distinct vertices, is never formed
([Flocchini2017Uniform], §"Preliminaries"; [Suzuki1999Formation], §3).

| reading | the goal | Lean |
|---|---|---|
| the goal of a run | the robots reach the vertices of a regular $n$-gon and keep them | `Goal` (= `Specs.FormsRegularPolygon`) |
| the goal of one instance | the run starts at the instance's start and meets the goal | `Instance.goal` |
| the goal of the family | from every start at **distinct** points, the robots form a regular $n$-gon and keep it | `GoalFrom` |

The six **variants** of the family differ in their assumptions and not in their
goal, so the file gives **one definition per goal variant** -- `GoalAsync`,
`GoalSsync`, `GoalOpaqueLights`, `GoalOpaqueLightsFsync`, `GoalFatSsync` and
`GoalFatAsyncLimited` -- and proves that each of them is the goal of the family.

## The measures

* **Time**: "rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task is done; 'finite'
  when only solvability is known" (`uniform-circle-formation.json`, `measures`).
  The task is done in the first round in which the robots stand at the vertices of
  a regular $n$-gon *and keep them*: this is `FormationTime`, the least such
  round.  Under **FSYNC** and **SSYNC** a round is one **Look–Compute–Move**
  cycle of every activated robot; under **ASYNC** the measure is the number of
  **epochs**, `EpochTime`, and the relation between the asynchronous schedule and
  the rounds it induces is left to the domain layer (the **epoch index** `ep` is
  read through `EpochIndex`, as in the sibling family `pattern-formation`).
* **Colours**: "colours of the light per robot (0 for oblivious robots)".  It is the
  measure of the sibling family `pattern-formation`
  (`MobilityMatters.Survey.PatternFormation.Colours`), which reads the light model
  of the plane: the robots of the **oblivious** variants carry no light at all
  (`Plane.OBLOT`), and the measure is then `0`.

## The variants of the family, and the Lean component of each assumption

The second column is what the survey's data records for the variant
(`data/problems/uniform-circle-formation.json`); the axes the variant does not
mention take the value of the **defaults** below.  The last column gives, for
every axis, the Lean component that realises the value: an existing definition of
`Common`, `Plane` or `Specs`, or PENDING with the layer file it will come from.
The parameters that a component needs are written next to it:
`Plane.NonRigidMove` needs the minimum move `δ > 0`, and `Plane.SeesLimited` needs
the visibility radius `V`.

| variant | assumptions (JSON) | Lean component or PENDING (with the layer file) |
|---|---|---|
| `async` (the **standard** variant) | body=point; visibility=unlimited; opacity=transparent; faults=none | goal `GoalAsync`; body=point→`Plane.PointConfig`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; scheduler=async→`Schedule.IsAsync`; memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; measures `FormationTime`, `EpochTime`, `Colours`; defaults `defaultAssumptions`; the **assembler** of the plane → `MobilityMatters/Assemble/Plane/Compose.lean` (the family's goal and start: `MobilityMatters/Assemble/Plane/Assumptions/Family/UniformCircleFormation/Goal.lean`); the **model** → `MobilityMatters/Survey/UniformCircleFormation/Models/Async.lean` |
| `ssync` | body=point; visibility=unlimited; opacity=transparent; faults=none; scheduler=ssync | goal `GoalSsync`; scheduler=ssync→`Schedule.IsSSync`; the other axes as in `async` |
| `opaque-lights` | body=point; visibility=unlimited; faults=none; memory=lights; movement=rigid | goal `GoalOpaqueLights`; memory=lights→`Plane.LUMI`; movement=rigid→`Plane.RigidMove`; opacity=opaque→`Plane.SeesOpaque` (the title of the variant: "Opaque robots with lights"); scheduler=async→`Schedule.IsAsync`; the other axes as in `async` |
| `opaque-lights-fsync` | body=point; visibility=unlimited; faults=none; memory=lights; movement=rigid; scheduler=fsync | goal `GoalOpaqueLightsFsync`; scheduler=fsync→`Schedule.IsFSync`; the other axes as in `opaque-lights` |
| `fat-ssync` | body=fat; visibility=unlimited; faults=none; opacity=transparent; scheduler=ssync; movement=rigid; frames=one-axis | goal `GoalFatSsync`; body=fat→`Plane.FatConfig`; frames=one-axis→`Plane.OneAxis`; scheduler=ssync→`Schedule.IsSSync`; movement=rigid→`Plane.RigidMove`; memory=oblivious→`Plane.OBLOT`; the other axes as in `async` |
| `fat-async-limited` | body=fat; faults=none; movement=rigid; frames=compass | goal `GoalFatAsyncLimited`; body=fat→`Plane.FatConfig`; frames=compass→`Plane.Compass`; visibility=limited→`Plane.SeesLimited` (V); opacity=opaque→`Plane.SeesOpaque` (the title of the variant: "Opaque fat robots, ASYNC, limited visibility, compass"); scheduler=async→`Schedule.IsAsync`; movement=rigid→`Plane.RigidMove`; the other axes as in `async`; the generated model reads visibility as `limited 1` (`Models/FatAsyncLimited.lean`), so with unit discs (centres at distance at least `2`) no robot sees another one at the start (hub task 321, D1) |

The JSON records only the axes that a variant fixes; the ones in brackets come
from the title of the variant or from the paper it cites, and are the level-`0`
values of the axes of the plane model: `memory = oblivious`, `frames = none`,
`movement = non-rigid`, `multiplicity = none`, `algorithm = deterministic` and
`ids = anonymous`.  The family **ignores no axis** (`ignore_axes` is empty): every
axis is either recorded by a variant or fixed by the defaults.

The **defaults** of this file are the *complete* assignment of the eleven axes for
the standard variant of the family.  The **assembler** of the plane model writes
down instead only the axes on which a variant departs from the level-`0` value of
the axis (`MobilityMatters/Assemble/Plane.lean`, `axesToAssumptions`), and the two
agree: the assumptions the survey records for the standard variant are exactly the
four axes on which it departs from the level-`0` values -- `body`, `visibility`,
`opacity` and `faults` (`defaultAssumptions_agrees`).

The **preconditions** the papers record are *not* part of the model: the case
`n = 4` of [Flocchini2017Uniform] (settled by [Mamino2016Square]), the knowledge
of `n` and of the side length ([Mondal2017Uniform]), the given centre and radius
([Mondal2020Uniform]), and the knowledge of the number of colours by the
algorithms of the luminous variants are hypotheses of those results.

The assembler of the plane model and the models of the six variants now exist: the
family's goal and start condition are read in
`MobilityMatters/Assemble/Plane/Assumptions/Family/UniformCircleFormation/Goal.lean`
(the start is `Function.Injective`, the goal `FinishedAt`), the assembler is
`MobilityMatters/Assemble/Plane/Compose.lean`, and the generated model of each variant is
`MobilityMatters/Survey/UniformCircleFormation/Models/<Variant>.lean`, with its claims in
`MobilityMatters/Formalization/Claims/UniformCircleFormation/<Variant>.lean`.

The source audit of hub task 321 (`async`, `fat-ssync`, `fat-async-limited`, coordinator
ruling of 23 Nov 2026) records these readings:

* `async`: the rows of [Flocchini2017Uniform] (Theorem 6.1, assembling Theorems 5.3.14,
  5.4.1 and 5.4.3) and [Mamino2016Square] (Theorem 8) are faithful; the paper's frames
  are similarities that may change from cycle to cycle, with no common unit or chirality
  (p. 5), as in the model.  The generated goal measures `.rounds`, while the survey
  measures ASYNC time in epochs; only `finite` bounds are read now.
* `fat-ssync`: the engine imposes the fat bodies (`Plane.FatConfig`, centres at distance
  at least `2`) on the start only, and the goal does not ask for collision-freedom, so
  discs may overlap or pass through each other later; the common unit of
  [Mondal2017Uniform] (the radius, p. 3) is not shared.  Its Theorem 1 ("in finite time
  without collision", p. 11) is therefore **not stated** over this model.
* `fat-async-limited`: the model's visibility `limited 1` is below the distance `2` of
  two fat centres, so the start is blind; with a common scale and simultaneous
  activation every program translates a collinear start rigidly and never forms a
  regular `n`-gon (an argued refutation, not a Lean proof).  The source
  ([Mondal2020Uniform], §4.1, p. 16) also fixes a common origin, axes and unit and gives
  the circle's centre and radius, none of which the model expresses.  Its Theorem 1 is
  **not stated** over this model.

Components of the model layer that are still missing, and marked **PENDING**:

* the **epoch index** of an asynchronous execution -- the round at which each epoch
  ends, an epoch being an interval in which every robot completes one cycle -- is
  **PENDING** (the model layer: the engine of `Common/Round.lean` leaves the
  relation between a schedule and the rounds it induces to the domain layer);
* the **smallest enclosing circle** (SEC) of a configuration, which the algorithm
  of [Flocchini2017Uniform] computes and never changes, together with the
  **analogy classes** (the sets of robots that the symmetries of the configuration
  map onto one another) and the **symmetricity** of a configuration
  ([Suzuki1999Formation], §3), are **PENDING** (the model layer: they are
  conditions on the *configuration*, used by the algorithms, not by the goal).

## What is proved here

* the goal of the family **is** the specification `Specs.FormsRegularPolygon`, and
  it says that there is a round in which the configuration is the set of vertices
  of a regular $n$-gon and the robots keep it (`formsRegularPolygon_iff`,
  `goal_iff_finishedAt`);
* the goal of every **variant** is the goal of the family
  (`goalAsync_iff`, `goalSsync_iff`, `goalOpaqueLights_iff`,
  `goalOpaqueLightsFsync_iff`, `goalFatSsync_iff`, `goalFatAsyncLimited_iff`);
* the **vertices of a regular $n$-gon are distinct** (`ngonVertex_injective`), so
  the goal really asks for $n$ different points, one robot on each
  (`onVertices_injective`, `isRegularPolygon_injective`);
* the goal of the family gives the goal of every instance
  (`goalFrom_imp_instanceGoal`);
* the measures are measures: the formation time is the least round in which the
  task is done (`formationTime_spec`, `formationTime_le`, `formationTime_eq_zero`),
  the epoch time is the epoch in which it is done (`epochTime_le`), and the colour
  measure is `0` without a light (`colours_oblivious`, `colours_of_light`);
* **non-vacuity**: every goal is **satisfiable** on a trivial instance -- the `n`
  robots that already stand at the vertices of a regular $n$-gon and never move
  (`goal_satisfiable`, `goalAsync_satisfiable`, `goalSsync_satisfiable`,
  `goalOpaqueLights_satisfiable`, `goalOpaqueLightsFsync_satisfiable`,
  `goalFatSsync_satisfiable`, `goalFatAsyncLimited_satisfiable`), and the goal of
  the family is satisfiable from every start (`goalFrom_satisfiable`);
* **non-triviality**: no goal is met by every run -- the robots that walk for ever
  never stop at a regular $n$-gon (`goal_not_trivial` and its six readings), and
  the robots that all stand at one and the same point never form a regular $n$-gon
  (`goal_not_allAt`), which is the survey's own remark that two robots on one
  point can never be separated ([Flocchini2017Uniform]);
* the **defaults** of the family are the values of the eleven axes, the survey's
  `standard` values together with the value of each axis the standard variant
  leaves out (`defaultAssumptions`, `defaultAssumptions_agrees`,
  `defaultAssumptions_contains`), the assumption lists of the six variants
  (`variantAssumptions`, `variantAssumptions_length`), and the family **ignores no
  axis** (`ignoredAxes_empty`, `defaultAssumptions_no_ignored_axis`).

The survey's results themselves -- that uniform circle formation is solvable in
ASYNC by oblivious, disoriented robots with non-rigid moves
([Flocchini2017Uniform], Theorem 6.1; [Mamino2016Square] for `n = 4`), that it is
solvable in SSYNC ([Dieudonne2008Circle]), that opaque robots with lights form a
uniform circle in `O(1)` epochs with `O(1)` colours
([Feletti2024Optimal]), and that uniform circle formation with non-rigid moves in
the luminous opaque model is **open** -- are **not** proved here: they are
statements about *algorithms*, and the models of the variants, with their
schedules, their frames and their snapshots, are built in the layer above this one
(`MobilityMatters/Survey/UniformCircleFormation/Models/<Variant>.lean`).

[Flocchini2017Uniform]: https://arxiv.org/abs/1407.5917
[Mamino2016Square]: https://arxiv.org/abs/1605.06093
[Dieudonne2008Circle]: https://arxiv.org/abs/cs/0607060
[Feletti2018Opaque]: https://doi.org/10.1007/978-3-030-03232-6_21
[Feletti2023Schedulers]: https://doi.org/10.3390/app13137991
[Feletti2023Log]: https://doi.org/10.4230/LIPIcs.OPODIS.2023.5
[Pattanayak2024TimeColor]: https://doi.org/10.1109/IPDPS57955.2024.00092
[Feletti2024Optimal]: https://arxiv.org/abs/2405.06617
[Mondal2017Uniform]: https://arxiv.org/abs/1710.09423
[Mondal2020Uniform]: https://arxiv.org/abs/2012.07113
[Suzuki1999Formation]: https://doi.org/10.1137/S009753979628292X
[Defago2002Circle]: https://doi.org/10.1145/584490.584509
-/

namespace MobilityMatters.Survey.UniformCircleFormation

open Classical
open MobilityMatters.Common (System Algorithm Execution)
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Specs
open MobilityMatters.Formalization

variable {n : ℕ}

/-! ## The goal of the family -/

/-- **The goal of the family `uniform-circle-formation`**: the robots reach the
**vertices** of a regular `n`-gon -- in any position and of any size -- and they
stay there.

This is the specification of the family, `MobilityMatters.Specs.FormsRegularPolygon`
(`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: uniform-circle-formation`),
which the survey's statement fixes: "$n$ robots start at distinct points and must
reach the vertices of a regular $n$-gon (in any position and size) and stay
there".  The **precondition** -- the robots start at *distinct* points -- is a
condition on the instance, and it is recorded in `Instance`. -/
def Goal (c : ℕ → Config n) : Prop := Specs.FormsRegularPolygon c

/-- The goal of the family is the specification of the family. -/
theorem goal_iff_formsRegularPolygon {c : ℕ → Config n} :
    Goal c ↔ Specs.FormsRegularPolygon c := Iff.rfl

/-! ### The goal of each variant -/

/-- **The goal of the variant `async`** of the family (the **standard** variant,
`data/problems/uniform-circle-formation.json`): the goal of the family.  The
**scheduler** is an assumption, not a goal: what the robots must achieve does not
depend on it, and what changes from one scheduler to another is what they *may*
do. -/
def GoalAsync (c : ℕ → Config n) : Prop := Goal c

/-- The goal of the variant `async` is the goal of the family. -/
theorem goalAsync_iff {c : ℕ → Config n} : GoalAsync c ↔ Goal c := Iff.rfl

/-- **The goal of the variant `ssync`** of the family: the goal of the family. -/
def GoalSsync (c : ℕ → Config n) : Prop := Goal c

/-- The goal of the variant `ssync` is the goal of the family. -/
theorem goalSsync_iff {c : ℕ → Config n} : GoalSsync c ↔ Goal c := Iff.rfl

/-- **The goal of the variant `opaque-lights`** of the family: the goal of the
family.  The **lights** the robots carry are an assumption, not a goal: they change
what the robots may read in their **snapshot**, not what they must achieve. -/
def GoalOpaqueLights (c : ℕ → Config n) : Prop := Goal c

/-- The goal of the variant `opaque-lights` is the goal of the family. -/
theorem goalOpaqueLights_iff {c : ℕ → Config n} : GoalOpaqueLights c ↔ Goal c := Iff.rfl

/-- **The goal of the variant `opaque-lights-fsync`** of the family: the goal of the
family. -/
def GoalOpaqueLightsFsync (c : ℕ → Config n) : Prop := Goal c

/-- The goal of the variant `opaque-lights-fsync` is the goal of the family. -/
theorem goalOpaqueLightsFsync_iff {c : ℕ → Config n} :
    GoalOpaqueLightsFsync c ↔ Goal c := Iff.rfl

/-- **The goal of the variant `fat-ssync`** of the family: the goal of the family.
The **fat** bodies of the robots are an assumption of the variant on its *instance*,
not part of the goal: the goal does not ask for collision-freedom, and the plane engine
imposes the fat bodies (discs that do not overlap, centres at distance at least `2`) on
the start only, so discs may overlap later (engine finding PL-fat).  Hence the
claim of [Mondal2017Uniform] (Theorem 1, "without collision") is not stated over this
goal (hub task 321). -/
def GoalFatSsync (c : ℕ → Config n) : Prop := Goal c

/-- The goal of the variant `fat-ssync` is the goal of the family. -/
theorem goalFatSsync_iff {c : ℕ → Config n} : GoalFatSsync c ↔ Goal c := Iff.rfl

/-- **The goal of the variant `fat-async-limited`** of the family: the goal of the
family.  As for `fat-ssync`, it does not ask for collision-freedom; the claim of
[Mondal2020Uniform] (Theorem 1) is not stated over it (hub task 321). -/
def GoalFatAsyncLimited (c : ℕ → Config n) : Prop := Goal c

/-- The goal of the variant `fat-async-limited` is the goal of the family. -/
theorem goalFatAsyncLimited_iff {c : ℕ → Config n} :
    GoalFatAsyncLimited c ↔ Goal c := Iff.rfl

/-! ## The configuration that is a regular `n`-gon -/

/-- A configuration **is** the set of **vertices** of a regular `n`-gon: there are a
centre `o`, a radius `r > 0`, an angle `θ` and a bijection `σ` of the robots onto
the vertices, such that the robot `σ i` stands at the `i`-th vertex.  The bijection
is what says that **one robot is on each vertex**. -/
def IsRegularPolygon (cfg : Config n) : Prop :=
  ∃ (o : P) (r θ : ℝ) (σ : Fin n ≃ Fin n), 0 < r ∧ ∀ i, cfg (σ i) = ngonVertex o r θ i

/-- The goal of the family says that there is a round in which the configuration is
a regular $n$-gon, and that the robots keep it for ever. -/
theorem formsRegularPolygon_iff {c : ℕ → Config n} :
    Goal c ↔ ∃ T, IsRegularPolygon (c T) ∧ ∀ t ≥ T, c t = c T := by
  constructor
  · rintro ⟨T, o, r, θ, σ, hr, hvert, hstay⟩
    exact ⟨T, ⟨o, r, θ, σ, hr, hvert⟩, hstay⟩
  · rintro ⟨T, ⟨o, r, θ, σ, hr, hvert⟩, hstay⟩
    exact ⟨T, o, r, θ, σ, hr, hvert, hstay⟩

/-- The robots have **finished** the task in round `t`: the configuration of round
`t` is a regular $n$-gon and the robots keep it for ever. -/
def FinishedAt (c : ℕ → Config n) (t : ℕ) : Prop :=
  IsRegularPolygon (c t) ∧ ∀ t' ≥ t, c t' = c t

/-- The goal of the family says that the task is **finished** in some round. -/
theorem goal_iff_finishedAt {c : ℕ → Config n} :
    Goal c ↔ ∃ t, FinishedAt c t := by
  constructor
  · rintro ⟨T, o, r, θ, σ, hr, hvert, hstay⟩
    exact ⟨T, ⟨o, r, θ, σ, hr, hvert⟩, hstay⟩
  · rintro ⟨t, ⟨o, r, θ, σ, hr, hvert⟩, hstay⟩
    exact ⟨t, o, r, θ, σ, hr, hvert, hstay⟩

/-! ## The instances: the robots start at distinct points -/

/-- An **instance** of uniform circle formation: `n` robots start at the points of
`start`, which are **distinct**.  The distinctness is the survey's precondition
("$n$ robots start at distinct points"); it is what makes the task solvable at
all, since two robots on one point can never be separated
([Flocchini2017Uniform]). -/
structure Instance (n : ℕ) where
  /-- the initial configuration of the robots -/
  start : Config n
  /-- the robots start at distinct points -/
  distinct : Function.Injective start

/-- **The goal of one instance**: the run starts at the configuration of the
instance, and the robots form a regular $n$-gon and stay there. -/
def Instance.goal (inst : Instance n) (c : ℕ → Config n) : Prop :=
  c 0 = inst.start ∧ Goal c

/-- **The goal of the family**, over a family of runs: from every start at
**distinct** points, the robots form a regular $n$-gon and stay there.  This is
the survey's statement, with its precondition made explicit. -/
def GoalFrom (runs : Config n → ℕ → Config n) : Prop :=
  ∀ start : Config n, Function.Injective start → Goal (runs start)

/-- The family of runs **starts where it is said to**: the run for the start `s`
begins in the configuration `s`.  This is a condition on the *model* of the
variant -- the initial configuration of the execution -- and not on the goal. -/
def StartsAt (runs : Config n → ℕ → Config n) : Prop :=
  ∀ start : Config n, (runs start) 0 = start

/-- **The goal of the family gives the goal of every instance**: from every start,
the run for that start forms the regular $n$-gon and keeps it. -/
theorem goalFrom_imp_instanceGoal {runs : Config n → ℕ → Config n} (h : GoalFrom runs)
    (hs : StartsAt runs) (inst : Instance n) : inst.goal (runs inst.start) :=
  ⟨hs inst.start, h inst.start inst.distinct⟩

/-! ## The geometry of the regular `n`-gon -/

/-- Two angles with the same **cosine** and the same **sine** differ by a multiple of
`2π`: they are the same angle, read on the circle. -/
theorem sub_eq_two_mul_pi {a b : ℝ} (hcos : Real.cos a = Real.cos b)
    (hsin : Real.sin a = Real.sin b) : ∃ k : ℤ, a - b = 2 * Real.pi * k := by
  have hexp : Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, hcos, hsin]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  simp at him
  linarith

/-- The two **coordinates** of a point of the plane are the two numbers it is built
from. -/
theorem vec_two_eq {x₁ y₁ x₂ y₂ : ℝ} (h : (!₂[x₁, y₁] : P) = !₂[x₂, y₂]) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h' : ![x₁, y₁] = ![x₂, y₂] := WithLp.toLp_injective 2 h
  have hh : (![x₁, y₁] : Fin 2 → ℝ) 0 = (![x₂, y₂] : Fin 2 → ℝ) 0 := congrArg (fun v => v 0) h'
  have hx : x₁ = x₂ := by
    simpa only [Matrix.vecCons, Fin.cons_zero] using hh
  have ht : (![x₁, y₁] : Fin 2 → ℝ) ∘ Fin.succ = (![x₂, y₂] : Fin 2 → ℝ) ∘ Fin.succ :=
    congrArg (fun v => v ∘ Fin.succ) h'
  have hz := congrArg (fun f : Fin 1 → ℝ => f 0) ht
  have hy : y₁ = y₂ := by
    simpa only [Function.comp_apply, Matrix.vecCons, Fin.cons_succ, Fin.cons_zero] using hz
  exact ⟨hx, hy⟩

/-- **The vertices of a regular $n$-gon are distinct**: two different vertices of a
regular polygon of positive radius are two different points of the plane.  This is
what makes the goal of the family a genuine *regular $n$-gon* and not a single
point: the $n$ vertices are $n$ different places. -/
theorem ngonVertex_injective (o : P) {r θ : ℝ} (hr : 0 < r) {i j : Fin n}
    (h : ngonVertex o r θ i = ngonVertex o r θ j) : i = j := by
  have h2 : (!₂[r * Real.cos (θ + 2 * Real.pi * i / n),
      r * Real.sin (θ + 2 * Real.pi * i / n)] : P) =
      !₂[r * Real.cos (θ + 2 * Real.pi * j / n),
        r * Real.sin (θ + 2 * Real.pi * j / n)] := by
    have := add_left_cancel (a := o) h
    simpa [ngonVertex] using this
  obtain ⟨hcos, hsin⟩ := vec_two_eq h2
  have hcos' : Real.cos (θ + 2 * Real.pi * i / n) = Real.cos (θ + 2 * Real.pi * j / n) := by
    exact mul_left_cancel₀ hr.ne' hcos
  have hsin' : Real.sin (θ + 2 * Real.pi * i / n) = Real.sin (θ + 2 * Real.pi * j / n) := by
    exact mul_left_cancel₀ hr.ne' hsin
  obtain ⟨k, hk⟩ := sub_eq_two_mul_pi hcos' hsin'
  have hki : (2 * Real.pi * i / n) - (2 * Real.pi * j / n) = 2 * Real.pi * k := by
    linarith [hk]
  have hn : 0 < n := by
    exact Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2' : (2 * Real.pi * ((i : ℝ) - (j : ℝ))) / (n : ℝ) = 2 * Real.pi * (k : ℝ) := by
    have hring : (2 * Real.pi * i / n) - (2 * Real.pi * j / n)
        = (2 * Real.pi * ((i : ℝ) - (j : ℝ))) / (n : ℝ) := by ring
    rw [hring] at hki
    exact hki
  have h3 : (i : ℝ) - (j : ℝ) = (k : ℝ) * (n : ℝ) := by
    have h4 := (div_eq_iff hn0.ne').mp h2'
    have h5 : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) = 2 * Real.pi * ((k : ℝ) * (n : ℝ)) := by
      calc 2 * Real.pi * ((i : ℝ) - (j : ℝ)) = 2 * Real.pi * (k : ℝ) * (n : ℝ) := h4
        _ = 2 * Real.pi * ((k : ℝ) * (n : ℝ)) := by ring
    exact mul_left_cancel₀ (ne_of_gt hpi) h5
  have hzi : (i.val : ℤ) - (j.val : ℤ) = k * (n : ℤ) := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    exact h3
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_ge k 0 with hkneg | hkpos
    · have h1 : k ≤ (-1 : ℤ) := by omega
      have h2 : k * (n : ℤ) ≤ (-1 : ℤ) * (n : ℤ) := by
        simpa using (mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg n))
      rw [← hzi] at h2
      have h3' : -(n : ℤ) < (i.val : ℤ) - (j.val : ℤ) := by
        have h5 : (i.val : ℤ) - (j.val : ℤ) ≥ -(j.val : ℤ) := by omega
        have h6 : (j.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr j.isLt
        omega
      omega
    · have h1 : (1 : ℤ) ≤ k := by omega
      have h2 : (n : ℤ) ≤ k * (n : ℤ) := by
        simpa using (mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg n))
      rw [← hzi] at h2
      have h3' : (i.val : ℤ) - (j.val : ℤ) ≤ (i.val : ℤ) := by omega
      have h4 : (i.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr i.isLt
      omega
  have hfi : i.val = j.val := by
    have hz : (i.val : ℤ) - (j.val : ℤ) = 0 := by rw [hzi, hk0, zero_mul]
    omega
  exact Fin.ext hfi

/-- **A configuration that is a regular $n$-gon has $n$ distinct points**: the
robots stand one on each **vertex**, and the vertices are distinct
(`ngonVertex_injective`). -/
theorem isRegularPolygon_injective {cfg : Config n} (h : IsRegularPolygon cfg) :
    Function.Injective cfg := by
  obtain ⟨o, r, θ, σ, hr, hvert⟩ := h
  intro i j hij
  have h1 : ngonVertex o r θ (σ.symm i) = ngonVertex o r θ (σ.symm j) := by
    calc ngonVertex o r θ (σ.symm i) = cfg (σ (σ.symm i)) := (hvert (σ.symm i)).symm
      _ = cfg i := by rw [Equiv.apply_symm_apply]
      _ = cfg j := hij
      _ = cfg (σ (σ.symm j)) := by rw [Equiv.apply_symm_apply]
      _ = ngonVertex o r θ (σ.symm j) := hvert (σ.symm j)
  exact σ.symm.injective (ngonVertex_injective o hr h1)

/-! ## The measures -/

/-- The **formation time** of a run: the first round in which the task is **done** --
the robots stand at the vertices of a regular $n$-gon and they keep them for ever.
This is the survey's measure `time` for this family ("rounds (FSYNC, SSYNC) or
epochs (ASYNC) until the task is done"); the survey writes "finite" when only the
solvability of the task is known. -/
noncomputable abbrev FormationTime {n : ℕ} (c : ℕ → Config n) (h : Goal c) : ℕ :=
  Measures.firstTime (P := fun t => FinishedAt c t) (c := fun t => t)
    (goal_iff_finishedAt.mp h)

/-- In the round of the **formation time** the task is done. -/
theorem formationTime_spec {n : ℕ} {c : ℕ → Config n} {h : Goal c} :
    FinishedAt c (FormationTime c h) :=
  Measures.firstTime_spec (P := fun t => FinishedAt c t) (c := fun t => t)
    (h := goal_iff_finishedAt.mp h)

/-- The **formation time** is the least round in which the task is done. -/
theorem formationTime_le {n : ℕ} {c : ℕ → Config n} {h : Goal c} {t : ℕ}
    (ht : FinishedAt c t) : FormationTime c h ≤ t :=
  Measures.firstTime_le (P := fun t => FinishedAt c t) (c := fun t => t)
    (h := goal_iff_finishedAt.mp h) ht

/-- The **formation time** of a run that is already done in round `0` is `0`. -/
theorem formationTime_eq_zero {n : ℕ} {c : ℕ → Config n} {h : Goal c}
    (h0 : FinishedAt c 0) : FormationTime c h = 0 :=
  (Measures.firstTime_eq_zero_iff (P := fun t => FinishedAt c t) (c := fun t => t)
    (h := goal_iff_finishedAt.mp h)).2 h0

/-- An **index of epochs** for the rounds of a run: `ep t` is the number of epochs
that are over when round `t` begins.  It is the epoch index of the sibling family
`pattern-formation` (`PatternFormation.EpochIndex`): under FSYNC and SSYNC the
epochs are the rounds themselves; under ASYNC an epoch is an interval of time in
which every robot completes one cycle, and the relation between the epochs of an
asynchronous schedule and the rounds of the Look–Compute–Move engine is left to the
domain layer. -/
abbrev EpochIndex := Measures.EpochIndex

/-- The **epoch time**: the number of **epochs** the algorithm needs.  This is the
measure `time` of the variants whose scheduler is ASYNC. -/
noncomputable abbrev EpochTime {n : ℕ} (c : ℕ → Config n) (h : Goal c) (ep : ℕ → ℕ) : ℕ :=
  Measures.epochTime ep (P := fun t => FinishedAt c t) (c := fun t => t)
    (goal_iff_finishedAt.mp h)

/-- The **epoch time** is no later than the epoch in which the task is done: the
task is done in the epoch `ep t` whenever it is done in the round `t`. -/
theorem epochTime_le {n : ℕ} {c : ℕ → Config n} {h : Goal c} {ep : ℕ → ℕ}
    (hep : EpochIndex ep) {t : ℕ} (ht : FinishedAt c t) : EpochTime c h ep ≤ ep t :=
  Measures.epochTime_le ep hep (P := fun t => FinishedAt c t) (c := fun t => t)
    (h := goal_iff_finishedAt.mp h) ht

/-- The **colours** measure of the family: the number of colours of the light that
each robot carries.  It is the measure of the sibling family `pattern-formation`
(`MobilityMatters.Survey.PatternFormation.Colours`), which reads the light model
of the plane: the robots of the **oblivious** variants carry no light at all
(`Plane.OBLOT`), and the survey counts no colour for them. -/
abbrev Colours := PatternFormation.Colours

/-- The robots of the oblivious variants are **oblivious**: they carry no light at
all, and the colour measure is `0`. -/
theorem colours_oblivious (c : ℕ) : Colours OBLOT c = 0 :=
  PatternFormation.colours_oblivious c

/-- A robot that carries a light has one colour for each colour of the light. -/
theorem colours_of_light {c : ℕ} {m : LightModel} (hm : m.own || m.others) :
    Colours m c = c :=
  PatternFormation.colours_of_light hm

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The goal of the family, read on the **execution** of a Look–Compute–Move system
whose positions are points of the plane: the positions of the robots form a regular
$n$-gon and keep forming it.  The hypothesis `hpos` says that the positions of the
system are points of the plane; for the plane's own system (`Plane.planeSystem`,
in `Plane/LCM.lean`) it holds by definition, and the goal layer does not depend
on that file. -/
def ExecGoal {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (hpos : sys.Pos = P) : Prop :=
  Goal (fun t i => Eq.mpr hpos.symm (PatternFormation.Execution.positions e t i))

/-! ## The defaults of the family -/

/-- The **default assumptions** of the family `uniform-circle-formation`: the
survey's `standard` values -- those of the variant `async`, which the survey marks
`standard` -- together with the value of each axis that the variant does not
record.  Those are the level-0 values of the axes of the plane model:
`memory = oblivious`, `frames = none`, `movement = non-rigid`,
`multiplicity = none`, `algorithm = deterministic` and `ids = anonymous`. -/
def defaultAssumptions : Formalization.Assumptions :=
  [("body", "point"), ("scheduler", "async"), ("memory", "oblivious"), ("frames", "none"),
    ("movement", "non-rigid"), ("multiplicity", "none"), ("visibility", "unlimited"),
    ("opacity", "transparent"), ("faults", "none"), ("algorithm", "deterministic"),
    ("ids", "anonymous")]

/-- The **ignored axes** of the family: it ignores none.  Every axis of the plane
model is either recorded by a variant of the family or fixed by the defaults above
(`data/problems/uniform-circle-formation.json`, `ignore_axes`). -/
def ignoredAxes : List String := []

/-- The defaults contain every assumption the survey records for the standard
variant, and fix the axes the variant leaves out. -/
theorem defaultAssumptions_contains :
    ("body", "point") ∈ defaultAssumptions ∧
      ("scheduler", "async") ∈ defaultAssumptions ∧
      ("memory", "oblivious") ∈ defaultAssumptions ∧
      ("frames", "none") ∈ defaultAssumptions ∧
      ("movement", "non-rigid") ∈ defaultAssumptions ∧
      ("multiplicity", "none") ∈ defaultAssumptions ∧
      ("visibility", "unlimited") ∈ defaultAssumptions ∧
      ("opacity", "transparent") ∈ defaultAssumptions ∧
      ("faults", "none") ∈ defaultAssumptions ∧
      ("algorithm", "deterministic") ∈ defaultAssumptions ∧
      ("ids", "anonymous") ∈ defaultAssumptions := by
  simp [defaultAssumptions]

/-- The family ignores no axis. -/
theorem ignoredAxes_empty : ignoredAxes = [] := rfl

/-- The default assumptions record nothing on the axes the family ignores. -/
theorem defaultAssumptions_no_ignored_axis :
    ∀ p ∈ defaultAssumptions, p.1 ∉ ignoredAxes := by
  intro p hp
  simp [ignoredAxes]

/-! ## The trivial instances -/

/-- The configuration in which robot `i` stands at the `i`-th **vertex** of the
regular $n$-gon with centre `o`, radius `r` and first vertex at the angle `θ`. -/
noncomputable def onVertices (n : ℕ) (o : P) (r θ : ℝ) : Config n :=
  fun i => ngonVertex o r θ i

/-- The robots that stand at the vertices of a regular $n$-gon stand at **distinct**
points: the $n$ vertices of a regular polygon of positive radius are $n$ different
places (`ngonVertex_injective`). -/
theorem onVertices_injective (o : P) {r θ : ℝ} (hr : 0 < r) {n : ℕ} :
    Function.Injective (onVertices n o r θ) := by
  intro i j hij
  exact ngonVertex_injective o hr hij

/-- The run in which the robots stand at the vertices of the regular $n$-gon and
never move: the **trivial instance** of the family. -/
noncomputable def stayOnVertices (n : ℕ) (o : P) (r θ : ℝ) : ℕ → Config n :=
  fun _ => onVertices n o r θ

/-- The run in which every robot walks one unit to the east in every round. -/
def eastRun (n : ℕ) : ℕ → Config n := fun t _ => !₂[t, 0]

/-- The run in which all the robots stand at one and the same point. -/
def allAtRun (n : ℕ) (p : P) : ℕ → Config n := fun _ _ => p

/-- The family of runs in which the robots start where they are and stand at the
vertices of the regular $n$-gon from the first round on. -/
noncomputable def runsToVertices (n : ℕ) (o : P) (r θ : ℝ) : Config n → ℕ → Config n :=
  fun start t i => if t = 0 then start i else ngonVertex o r θ i

/-- The configuration in which the robots stand at `n` distinct points on the
$x$-axis: an **instance** of the family, since the survey asks the robots to start
at distinct points. -/
def lineConfig (n : ℕ) : Config n := fun i => !₂[i.val, 0]

/-- The robots of `lineConfig` stand at distinct points. -/
theorem lineConfig_injective (n : ℕ) : Function.Injective (lineConfig n) := by
  intro i j hij
  obtain ⟨hv, _⟩ := vec_two_eq hij
  exact Fin.ext (by exact_mod_cast hv)

/-! ## Sanity: the goals can be met -/

/-- **The goal of the family is satisfiable**: the `n` robots that already stand at
the vertices of a regular $n$-gon form it and keep it. -/
theorem goal_satisfiable (o : P) {r θ : ℝ} (hr : 0 < r) {n : ℕ} :
    Goal (stayOnVertices n o r θ) := by
  refine ⟨0, o, r, θ, Equiv.refl _, hr, ?_, ?_⟩
  · intro i
    rfl
  · intro t _
    funext i
    rfl

/-- **The goal of the variant `async` is satisfiable**. -/
theorem goalAsync_satisfiable (o : P) {r θ : ℝ} (hr : 0 < r) {n : ℕ} :
    GoalAsync (stayOnVertices n o r θ) :=
  goalAsync_iff.mpr (goal_satisfiable o hr)

/-- **The goal of the variant `ssync` is satisfiable**. -/
theorem goalSsync_satisfiable (o : P) {r θ : ℝ} (hr : 0 < r) {n : ℕ} :
    GoalSsync (stayOnVertices n o r θ) :=
  goalSsync_iff.mpr (goal_satisfiable o hr)

/-- **The goal of the variant `opaque-lights` is satisfiable**. -/
theorem goalOpaqueLights_satisfiable (o : P) {r θ : ℝ} (hr : 0 < r) {n : ℕ} :
    GoalOpaqueLights (stayOnVertices n o r θ) :=
  goalOpaqueLights_iff.mpr (goal_satisfiable o hr)

/-- **The goal of the variant `opaque-lights-fsync` is satisfiable**. -/
theorem goalOpaqueLightsFsync_satisfiable (o : P) {r θ : ℝ} (hr : 0 < r) {n : ℕ} :
    GoalOpaqueLightsFsync (stayOnVertices n o r θ) :=
  goalOpaqueLightsFsync_iff.mpr (goal_satisfiable o hr)

/-- **The goal of the variant `fat-ssync` is satisfiable**. -/
theorem goalFatSsync_satisfiable (o : P) {r θ : ℝ} (hr : 0 < r) {n : ℕ} :
    GoalFatSsync (stayOnVertices n o r θ) :=
  goalFatSsync_iff.mpr (goal_satisfiable o hr)

/-- **The goal of the variant `fat-async-limited` is satisfiable**. -/
theorem goalFatAsyncLimited_satisfiable (o : P) {r θ : ℝ} (hr : 0 < r) {n : ℕ} :
    GoalFatAsyncLimited (stayOnVertices n o r θ) :=
  goalFatAsyncLimited_iff.mpr (goal_satisfiable o hr)

/-- **The goal of the family is satisfiable from every start**: the family of runs
that moves the robots to the vertices of a regular $n$-gon meets the goal from every
start at distinct points. -/
theorem goalFrom_satisfiable (o : P) {r θ : ℝ} (hr : 0 < r) {n : ℕ} :
    GoalFrom (runsToVertices n o r θ) := by
  intro start _
  refine ⟨1, o, r, θ, Equiv.refl _, hr, ?_, ?_⟩
  · intro i
    simp [runsToVertices]
  · intro t ht
    have ht0 : t ≠ 0 := by omega
    funext i
    simp [runsToVertices, ht0]

/-! ## Sanity: the goals are not trivial -/

/-- **The goal of the family is not met by every run**: the robots that walk for
ever never stop at a regular $n$-gon.  (With no robot at all there is nothing to
form, so the hypothesis is that there is at least one.) -/
theorem goal_not_trivial {n : ℕ} (hn : 1 ≤ n) : ¬ Goal (eastRun n) := by
  have h0i : Fin n := ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le (by decide : (0 : ℕ) < 1) hn)⟩
  rintro ⟨T, o, r, θ, σ, hr, hvert, hstay⟩
  have h1 : eastRun n (T + 1) = eastRun n T := hstay (T + 1) (by omega)
  have h2 : (eastRun n (T + 1)) h0i = (eastRun n T) h0i :=
    congrArg (fun c : Config n => c h0i) h1
  have h3 : (!₂[((T + 1 : ℕ) : ℝ), 0] : P) = !₂[(T : ℝ), 0] := h2
  obtain ⟨hT, h0⟩ := vec_two_eq h3
  have hne : ((T + 1 : ℕ) : ℝ) ≠ (T : ℝ) := by
    intro hh
    have hT' : T + 1 = T := by exact_mod_cast hh
    omega
  exact hne hT

/-- **The goal of the variant `async` is not met by every run**. -/
theorem goalAsync_not_trivial {n : ℕ} (hn : 1 ≤ n) : ¬ GoalAsync (eastRun n) :=
  fun h => goal_not_trivial hn (goalAsync_iff.mp h)

/-- **The goal of the variant `ssync` is not met by every run**. -/
theorem goalSsync_not_trivial {n : ℕ} (hn : 1 ≤ n) : ¬ GoalSsync (eastRun n) :=
  fun h => goal_not_trivial hn (goalSsync_iff.mp h)

/-- **The goal of the variant `opaque-lights` is not met by every run**. -/
theorem goalOpaqueLights_not_trivial {n : ℕ} (hn : 1 ≤ n) : ¬ GoalOpaqueLights (eastRun n) :=
  fun h => goal_not_trivial hn (goalOpaqueLights_iff.mp h)

/-- **The goal of the variant `opaque-lights-fsync` is not met by every run**. -/
theorem goalOpaqueLightsFsync_not_trivial {n : ℕ} (hn : 1 ≤ n) :
    ¬ GoalOpaqueLightsFsync (eastRun n) :=
  fun h => goal_not_trivial hn (goalOpaqueLightsFsync_iff.mp h)

/-- **The goal of the variant `fat-ssync` is not met by every run**. -/
theorem goalFatSsync_not_trivial {n : ℕ} (hn : 1 ≤ n) : ¬ GoalFatSsync (eastRun n) :=
  fun h => goal_not_trivial hn (goalFatSsync_iff.mp h)

/-- **The goal of the variant `fat-async-limited` is not met by every run**. -/
theorem goalFatAsyncLimited_not_trivial {n : ℕ} (hn : 1 ≤ n) :
    ¬ GoalFatAsyncLimited (eastRun n) :=
  fun h => goal_not_trivial hn (goalFatAsyncLimited_iff.mp h)

/-- **The robots that all stand at one and the same point never form a regular
$n$-gon**: a regular $n$-gon has $n$ distinct vertices, and the robots stand at one
point.  This is the survey's own remark that two robots on one point can never be
separated ([Flocchini2017Uniform]). -/
theorem goal_not_allAt {n : ℕ} (hn : 2 ≤ n) (p : P) : ¬ Goal (allAtRun n p) := by
  rintro ⟨T, o, r, θ, σ, hr, hvert, hstay⟩
  have h1lt : 1 < n := Nat.lt_of_lt_of_le (by decide : (1 : ℕ) < 2) hn
  have h0n : 0 < n := Nat.lt_of_lt_of_le (by decide : (0 : ℕ) < 1) (Nat.le_of_lt h1lt)
  have hne : σ ⟨0, h0n⟩ ≠ σ ⟨1, h1lt⟩ := by
    intro hh
    have h01 : (⟨0, h0n⟩ : Fin n) = ⟨1, h1lt⟩ := σ.injective hh
    have hval := congrArg Fin.val h01
    have hv0 : (⟨0, h0n⟩ : Fin n).val = 0 := Fin.val_mk h0n
    have hv1 : (⟨1, h1lt⟩ : Fin n).val = 1 := Fin.val_mk h1lt
    have hz : (1 : ℕ) = 0 := by
      calc (1 : ℕ) = (⟨1, h1lt⟩ : Fin n).val := hv1.symm
        _ = (⟨0, h0n⟩ : Fin n).val := hval.symm
        _ = 0 := hv0
    exact absurd hz (by norm_num)
  have h0 : ngonVertex o r θ ⟨0, h0n⟩ = p := by
    have := hvert ⟨0, h0n⟩
    simpa [allAtRun] using this.symm
  have h1 : ngonVertex o r θ ⟨1, h1lt⟩ = p := by
    have := hvert ⟨1, h1lt⟩
    simpa [allAtRun] using this.symm
  have hne' : σ ⟨0, h0n⟩ = σ ⟨1, h1lt⟩ :=
    congrArg σ (ngonVertex_injective o hr (h0.trans h1.symm))
  exact hne hne'

/-- **The goal of the family is not met by every family of runs**: the family of runs
in which the robots walk for ever is not a solution. -/
theorem goalFrom_not_trivial {n : ℕ} (hn : 1 ≤ n) : ¬ GoalFrom (fun _ => eastRun n) := by
  intro h
  exact goal_not_trivial hn (h (lineConfig n) (lineConfig_injective n))

end MobilityMatters.Survey.UniformCircleFormation
