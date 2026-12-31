module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Round
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Matter.Amoebots
public import MobilityMatters.Problems.Other
public import MobilityMatters.Specs.Matter
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/CentralisedTransformations/Models.lean`.
-/

/-!
# Centralised transformations of modular robots: the goal of the family, its measures
# and its defaults

The survey's family `centralised-transformations`
(`data/problems/centralised-transformations.json`) is the family of **programmable
matter** in which a **centralised algorithm** rearranges the **modules**: `n` modules
(unit squares) occupy the **cells** of the **square grid** and form a **connected**
**shape**, and the task is to transform one shape into a given **target shape** with
the same number of modules, using the local moves the **mechanism** axis allows.

The survey's statement of the family is:

> $n$ **modules** (unit squares, the particles of this model) occupy **cells** of
> the square grid and form a connected **shape**; modules in cells that share a side
> are **neighbours**, and the shape is connected when every module can be reached
> from every other through neighbours. A **centralised algorithm** must transform it
> into a given target shape with the same number of modules, using only the allowed
> local moves, keeping the shape connected where required. **Moves** counts
> sequential moves; **time** is parallel time when several moves may happen at once.

The paper of the family is [Michail2019Transformation].  Its §2 defines the two
**movements** the **mechanism** axis offers: a **rotation** ("a 90° rotation of `u`
around one of its neighbors ... the cells `(i, j + 1)` and `(i − 1, j + 1)` are both
empty") and a **sliding** ("a one-step horizontal or vertical movement 'over' a
horizontal or vertical line of (neighboring) nodes of length 2").  Both are already
in the repository, as the values of the **mechanism** axis:
`Problems.RotationMove` and `Problems.RotationOrSlidingMove`
(`MobilityMatters/Problems/Other.lean`, tagged
`-- atlas: centralised-transformations/mechanism/rotation` and
`-- atlas: centralised-transformations/mechanism/sliding`).

The specification of the family is already written down in the repository as well:
`MobilityMatters.Specs.Transforms` (`MobilityMatters/Specs/Matter.lean`, tagged
`-- problem: centralised-transformations`), "a sequence of shapes from `S₀` to `F`,
each step moving one module from `p` to `p'`".  The goals below are built on that
predicate, not on a second copy of it.

## The model

An **instance** of the family is the **shape** the modules start in and the
**target shape** they must reach -- `Instance` below: the two shapes are connected
and have the same number of modules -- and a **run** is a sequence of shapes, one
per step (`RunGoal`).  The modules are the **particles** of the model *programmable
matter* (`data/models/programmable-matter.json`), but they are moved by a
**centralised algorithm** -- one that "sees the whole shape and decides the moves"
-- and not by a distributed protocol: the paper studies the distributed case
separately, in its §6.  The instance and the run of shapes are the two the
assembler of programmable matter (`MobilityMatters/Assemble/Matter.lean`) reads when
it builds the model of a variant.

The family reads **one** axis of its own, `mechanism`, and **ignores** the six axes
of the model *programmable matter*: `orientation`, `scheduler`, `memory`,
`algorithm`, `shape` and `connectivity`.  The ignored axes do not change what the
task is: a centralised algorithm that sees everything has no orientation to agree
on, no scheduler to be fair to, no memory to keep and no randomness to flip, and
the connectedness of the intermediate shapes is a **precondition** of the results
that preserve it, not part of the model (see the last section).

## The goals

The family has **two** goal variants, one per value of the `mechanism` axis, and
**one definition per goal variant**.

| goal variant | the survey's words | the Lean definition |
|---|---|---|
| rotation (the **standard** variant) | "A module may rotate $90°$ around an adjacent module, if the cells it sweeps are empty" | `GoalRotation` (= `Specs.Transforms Problems.RotationMove`) |
| sliding | "In addition, a module may slide one cell along a line of modules" | `GoalSliding` (= `Specs.Transforms Problems.RotationOrSlidingMove`) |

The goal of the family, `Goal`, is the specification of the family with the move
relation as a parameter; the two variants instantiate it with the two values of the
`mechanism` axis.  The two goals are **ordered**: the mechanism of the variant
`sliding` contains the one of the variant `rotation`, so a transformation with
rotations and slidings is in particular a transformation with rotations, and
`goalRotation_imp_goalSliding` records the inclusion.

The goal is *not* a temporal goal over a run: it is the statement that **a**
transformation exists.  `RunGoal` is the same statement read on a **run** of shapes,
and it is the reading used for an execution of the Look–Compute–Move engine of
`Common/Round.lean` (`ExecGoal`).

## The measures

The survey records **two** measures for the family: `moves` ("sequential moves") and
`time` ("parallel time").

* the **moves**: `Plan.moves` is the number of steps of a sequential
  transformation.  Exactly one module moves at each step and a **move** is one
  rotation or one sliding ([Michail2019Transformation], §2), so the number of steps
  *is* the number of moves.  `minMoves` is the **least** number of moves with which
  the shape `S₀` transforms into `F` **exactly** (the goal `Goal`).  The survey's
  `O(n²)` moves and `Ω(n²)` moves bounds ([Michail2019Transformation], §5 and
  Theorem 18) are about the least number of moves to reach `F` **up to placement**;
  the generated models read that through `RunGoalPlaced` (hub task 178), not
  through `minMoves`, which no survey row reads.
* the **time**: the survey's `time` is the **parallel time**, "the number of steps
  when several moves may happen at once" ([Michail2019Transformation], §2: "in the
  parallel case any number of 'valid' movements may occur in parallel").  A
  **parallel step** moves several modules at once, and `ParallelPlan.time` counts
  the steps of such a transformation; `minTime` is the least parallel time of an
  **exact** transformation.  The `Θ(n)` parallel time of [Michail2019Transformation]
  (§5) is about the parallel time up to placement, which the parallel model reads
  through `Placed` (hub task 178); no survey row reads `minTime`.
  `Plan.time` is the *sequential* time, the first step at which the target shape is
  reached; it is the time of first success of `Common/Goals.lean`.

## The variants, their assumptions, and their Lean components

The second column is what the survey's data records for the variant
(`data/problems/centralised-transformations.json`); the axes the variant does not
mention are the **ignored axes**, whose default values are listed below.  The last
column gives, for every axis, the Lean component that realises the value: an
existing definition of `Common`, `Matter`, `Problems` or `Specs`, or **PENDING**
with the file it will come from.

| variant | assumptions (JSON) | Lean component or PENDING (with the layer file) |
|---|---|---|
| `rotation` (the **standard** variant) | mechanism = rotation | goal → `GoalRotation` (= `Specs.Transforms Problems.RotationMove`); mechanism rotation → `Problems.RotationMove` (`Problems/Other.lean`); the axes the family ignores: orientation → `Matter.NoOrientation`; scheduler → `Matter.WeakScheduler`; memory → `Matter.ObliviousRule`; algorithm → `Matter.DeterministicRule`; shape → `Matter.ConnectedShape`; connectivity → `Matter.StaysConnected` (`Matter/Amoebots.lean`); measures → `Plan.moves`, `minMoves`, `ParallelPlan.time`, `minTime`; the **square-grid module system** (the Look–Compute–Move system whose entity is a module and whose action is a rotation or a sliding) → not built (`MobilityMatters/Matter/LCM.lean` is the amoebot system); no model of the family reads one, the models read a plan (`CentralPlan`); the **assembler of programmable matter** → `Assemble.Matter.assemble` (`Assemble/Matter.lean`), which reads the goal of this file (`RunGoal`) and builds the model of the family (`Assemble.Matter.centralisedModel`); the **model of the variant** → `model_rotation` (`MobilityMatters/Survey/CentralisedTransformations/Models/Rotation.lean`, generated) |
| `sliding` | mechanism = sliding | goal → `GoalSliding` (= `Specs.Transforms Problems.RotationOrSlidingMove`); mechanism sliding → `Problems.RotationOrSlidingMove` (`Problems/Other.lean`); the axes the family ignores: as in `rotation`; measures → as in `rotation`; the **model of the variant** → `model_sliding` and `model_sliding_parallel` (`MobilityMatters/Survey/CentralisedTransformations/Models/Sliding.lean`, generated) |

## What the papers assume and the survey does not

These are **preconditions** of the results of the family, not part of the model.

* The results of the variant `rotation` are about **deciding** transformability:
  "deciding whether two given shapes `A` and `B` can be transformed to each other is
  in `P`" ([Michail2019Transformation], Theorem 9) when the transformation may break
  the connectivity of the shape, and "in PSPACE" (their Theorem 10) when the
  connectivity must be preserved.  The second is the one the family leaves open
  ("What is the complexity of connectivity-preserving transformability with rotations
  alone?", the survey's `open` field of the variant `rotation`).
* The universality of the variant `sliding` -- "any two connected shapes `A`, `B` of
  the same order, can be transformed to each other without ever breaking the
  connectivity" ([Michail2019Transformation], §5) -- assumes that the two shapes are
  **connected** and of the same **order** (the same number of modules), and that the
  connectivity is preserved throughout.  The connectedness of the two shapes is a
  condition on the **instance** (`Instance` below); the preservation of the
  connectivity during the transformation is a condition on the **transformation**,
  and it is a **precondition** of the result, because the family ignores the
  `connectivity` axis.
* The lower bound of the variant `sliding` on the measure `moves` is the
  **ladder** of [Michail2019Transformation], Theorem 18: a ladder of `n` modules
  transformed into a line needs `Ω(n²)` moves, "and this lower bound is independent
  of connectivity preservation".  The lower bound on the measure `time` is their
  Proposition 15, which assumes that the connectivity *is* preserved.
* The result of [Almethen2020Pushing] uses a **stronger mechanism** -- the
  **line-pushing** mechanism, "one move shifts a whole line of modules" -- which
  the `mechanism` axis of the survey does not have; it is recorded as a result of
  the variant `sliding` with that assumption among its preconditions.
* The problem definitions of the paper ([Michail2019Transformation], §2.1) ask
  whether a shape `A` transforms into a shape `B` "usually under translations and
  rotations of the shapes".  The specification `Goal` (= `Specs.Transforms`) is
  the transformation of §2 itself -- a sequence of shapes from `S₀` to `F`, each
  step one **move** -- and compares the two shapes *as they are*.  Since hub task
  178 the generated models do **not** read it that way: they read the placed goal
  `RunGoalPlaced` (the shape reached is `F` after a translation and a quarter
  turn; section "The goal up to placement" below), so the freedom of translating
  and rotating is part of the goal of the models, not a precondition.

## What is proved here

* the goal of the family **is** the specification `Specs.Transforms`
  (`goal_iff_specs`), and each variant's goal is that specification with the move
  relation of its mechanism (`goalRotation_iff_specs`, `goalSliding_iff_specs`);
* the goal of the family is the existence of a run that satisfies it
  (`goal_iff_runGoal`), and the same goal read on an execution of the
  Look–Compute–Move engine (`ExecGoal`);
* the **inclusion between the values of the axis**: a transformation with rotations
  is a transformation with rotations and slidings (`goalRotation_imp_goalSliding`);
* the **moves** of the two mechanisms are **sound** -- the module that moves leaves
  an occupied cell for an empty one, so no two modules ever share a cell
  ([Michail2019Transformation], §2: "no two nodes may occupy the same cell at the
  same time"): `SoundMove`, `rotationMove_sound`, `rotationOrSlidingMove_sound`;
  and a **rotation preserves the colour** of the chessboard (`ColourPreserving`,
  `rotationMove_preserves_colour`: [Michail2019Transformation], §3, Observation 1);
* a sequential transformation **is** a transformation (`plan_iff_transforms`) and a
  **parallel** one (`Plan.toParallel`, `parallelOf`);
* the **measures**: the number of moves of a transformation (`Plan.moves`), the
  first step at which the target shape is reached (`Plan.time`, `planTime_spec`,
  `planTime_le`), the least number of moves (`minMoves_spec`, `minMoves_le`), the
  parallel time of a parallel transformation (`ParallelPlan.time`), the least
  parallel time (`minTime_spec`, `minTime_le`), and the fact that **parallelism
  does not hurt**: the least parallel time is at most the least number of moves
  (`minTime_le_minMoves`);
* **sanity**: each goal of the family is met on a trivial instance -- the modules
  that already occupy the target shape (`goalRotation_satisfiable`,
  `goalSliding_satisfiable`, `instanceGoal_satisfiable`) -- and none of them is met
  by every instance: a transformation never changes the number of modules
  (`plan_single`, `goalRotation_not_trivial`, `goalSliding_not_trivial`), and with
  rotations only it never changes the colour of the chessboard of a module either
  (`rotationMove_preserves_colour`, `plan_single_colour`,
  `goalRotation_not_trivial_colour`), which is the obstruction of
  [Michail2019Transformation], Proposition 3.  These facts are about the
  **exact** goals; `goalRotation_not_trivial_colour` does not carry over to the
  placed goal the models read (a translation by one cell changes the colour).  For
  the placed goal: `runGoalPlaced_oneCell` (met), and, over the generated model
  `model_sliding`, `LadderLower.solves_oneCell` and
  `LadderLower.not_solves_idle_ladder` (not met by every algorithm);
* the **defaults**: the assumptions the survey records for the two variants
  (`variantAssumptions_agree`), the **standard values** of the family
  (`standardAssumptions_eq`), and the **ignored axes** (`ignoredAxes`,
  `defaults_are_ignored`, `mechanism_not_ignored`).

The survey's results themselves -- the `P` and `PSPACE` bounds of the variant
`rotation`, the universality of the variant `sliding` and its `Θ(n²)` moves and
`Θ(n)` parallel time -- are **not** proved here: they are statements about
*algorithms*, and the models of the variants are built in the layer above this one
(`MobilityMatters/Survey/CentralisedTransformations/<Variant>.lean`; the assembler
that will build them is `MobilityMatters/Assemble/Matter.lean`).

[Michail2019Transformation]: https://arxiv.org/abs/1703.04381
[Almethen2020Pushing]: https://arxiv.org/abs/1904.12777
-/

namespace MobilityMatters.Survey.CentralisedTransformations

open Classical
open MobilityMatters.Goals
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Formalization (Assumptions)

/-! ## The space of the modules: the square grid -/

/-- A **cell** of the square grid: the unit square of the grid that a **module**
occupies ([Michail2019Transformation], §2: "each node may be viewed as a spherical
module fitting inside a cell of the grid"). -/
abbrev Cell := ℤ × ℤ

/-- The negative of a unit vector of the square grid is a unit vector of the square
grid: the four directions come in opposite pairs. -/
theorem neg_unit4 {u : Cell} (h : u ∈ Problems.unit4) : -u ∈ Problems.unit4 := by
  simp only [Problems.unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rcases h with h | h | h | h <;> simp_all

/-- The **square grid**: two cells are adjacent when they share a side
([Michail2019Transformation], §2: "two nodes are either horizontal or vertical
neighbors on the grid"). -/
def grid : SimpleGraph Cell where
  Adj x y := ∃ u ∈ Problems.unit4, y = x + u
  symm := ⟨fun x y h => by
    obtain ⟨u, hu, hy⟩ := h
    refine ⟨-u, neg_unit4 hu, ?_⟩
    rw [hy]
    abel⟩
  loopless := ⟨fun x h => by
    obtain ⟨u, hu, hx⟩ := h
    have hu0 : u = 0 := by
      have h1 : x.1 + u.1 = x.1 := by simpa using (Prod.ext_iff.mp hx.symm).1
      have h2 : x.2 + u.2 = x.2 := by simpa using (Prod.ext_iff.mp hx.symm).2
      have hu1 : u.1 = (0 : ℤ) := by omega
      have hu2 : u.2 = (0 : ℤ) := by omega
      exact Prod.ext hu1 hu2
    rw [hu0] at hu
    have hcases : (0 : Cell) = (1, 0) ∨ (0 : Cell) = (0, 1) ∨ (0 : Cell) = (-1, 0) ∨
        (0 : Cell) = (0, -1) := by
      simpa [Problems.unit4, Set.mem_insert_iff, Set.mem_singleton_iff] using hu
    rcases hcases with h | h | h | h
    · obtain ⟨h1, -⟩ := Prod.ext_iff.mp h
      simp at h1
    · obtain ⟨-, h2⟩ := Prod.ext_iff.mp h
      simp at h2
    · obtain ⟨h1, -⟩ := Prod.ext_iff.mp h
      simp at h1
    · obtain ⟨-, h2⟩ := Prod.ext_iff.mp h
      simp at h2⟩

/-- The **shape** of a set of cells: the subgraph of the square grid that the cells
induce.  The **modules** are its nodes and two of them are **neighbours** when their
cells share a side. -/
def inducedGrid (S : Set Cell) : SimpleGraph S := grid.induce S

/-- A shape is **connected** when every module can be reached from every other
through neighbours ([Michail2019Transformation], §2: "Such a shape is called connected
if `E(t)` defines a connected graph"). -/
def ConnectedShape (S : Set Cell) : Prop := (inducedGrid S).Connected

/-- A single module is a connected shape. -/
theorem connected_single (x : Cell) : ConnectedShape {x} := by
  have hne : Nonempty ({x} : Set Cell) := ⟨⟨x, Set.mem_singleton_iff.mpr rfl⟩⟩
  refine SimpleGraph.Connected.mk (preconnected := ?_) (nonempty := hne)
  intro u v
  have huv : u = v := by
    have hu : u.val = x := Set.mem_singleton_iff.mp u.property
    have hv : v.val = x := Set.mem_singleton_iff.mp v.property
    exact Subtype.ext (hu.trans hv.symm)
  subst huv
  exact SimpleGraph.Reachable.refl u

/-! ## The colours of the chessboard -/

/-- The **black** cells of the square grid: the cells of a chessboard that are black
([Michail2019Transformation], §3: "Consider a black and red checkered coloring of
the 2D grid, similar to the coloring of a chessboard"). -/
def black : Set Cell := {c | Even (c.1 + c.2)}

/-- The **white** cells of the square grid: the cells of a chessboard that are not
black. -/
def white : Set Cell := {c | ¬ Even (c.1 + c.2)}

/-- Every cell of the square grid is black or white, and never both. -/
theorem black_or_white {c : Cell} : c ∈ black ∨ c ∈ white := by
  by_cases h : Even (c.1 + c.2)
  · exact Or.inl h
  · exact Or.inr h

/-- A cell is black exactly when the sum of its coordinates is even. -/
theorem mem_black {c : Cell} : c ∈ black ↔ Even (c.1 + c.2) := Iff.rfl

/-! ## The goal of the family -/

/-- **The goal of the family `centralised-transformations`**: the shape `S₀`
transforms into the **target shape** `F` by a sequence of allowed **moves**, one
module moving at each step.

This is the specification of the family, `MobilityMatters.Specs.Transforms`
(tagged `-- problem: centralised-transformations`), reused and not restated. -/
-- problem: centralised-transformations
def Goal (Move : Set Cell → Cell → Cell → Prop) (S₀ F : Set Cell) : Prop :=
  Specs.Transforms Move S₀ F

/-- **The goal of the variant `rotation`**: the shape `S₀` transforms into `F` by
rotations alone. -/
-- problem: centralised-transformations
def GoalRotation (S₀ F : Set Cell) : Prop :=
  Goal Problems.RotationMove S₀ F

/-- **The goal of the variant `sliding`**: the shape `S₀` transforms into `F` by
rotations and slidings. -/
-- problem: centralised-transformations
def GoalSliding (S₀ F : Set Cell) : Prop :=
  Goal Problems.RotationOrSlidingMove S₀ F

/-- The goal of the family **is** the specification of the family. -/
theorem goal_iff_specs (Move : Set Cell → Cell → Cell → Prop) (S₀ F : Set Cell) :
    Goal Move S₀ F ↔ Specs.Transforms Move S₀ F := Iff.rfl

/-- The goal of the variant `rotation` **is** the specification of the family, with
the rotations as the allowed moves. -/
theorem goalRotation_iff_specs (S₀ F : Set Cell) :
    GoalRotation S₀ F ↔ Specs.Transforms Problems.RotationMove S₀ F := Iff.rfl

/-- The goal of the variant `sliding` **is** the specification of the family, with
the rotations and the slidings as the allowed moves. -/
theorem goalSliding_iff_specs (S₀ F : Set Cell) :
    GoalSliding S₀ F ↔ Specs.Transforms Problems.RotationOrSlidingMove S₀ F := Iff.rfl

/-- **The inclusion between the values of the axis `mechanism`**: the mechanism of
the variant `sliding` contains the one of the variant `rotation`, so a
transformation with rotations only is a transformation with rotations and slidings.
This is the order of the axis: `rotation` is the level-0 value and `sliding` the
level-1 one (`data/problems/centralised-transformations.json`, §axes). -/
theorem goalRotation_imp_goalSliding {S₀ F : Set Cell} (h : GoalRotation S₀ F) :
    GoalSliding S₀ F :=
  Specs.Transforms.mono h

/-! ## The goal on a run of shapes -/

/-- The goal of the family, read on a **run** of shapes: the run starts in the
start shape `S₀` and reaches the target shape `F` by allowed moves, one module
moving at each step. -/
def RunGoal (Move : Set Cell → Cell → Cell → Prop) (c : ℕ → Set Cell)
    (S₀ F : Set Cell) : Prop :=
  c 0 = S₀ ∧ ∃ T, c T = F ∧ ∀ t < T, ∃ p p', Move (c t) p p' ∧
    c (t + 1) = insert p' (c t \ {p})

/-- The goal of the family is the existence of a run that satisfies it. -/
theorem goal_iff_runGoal (Move : Set Cell → Cell → Cell → Prop) (S₀ F : Set Cell) :
    Goal Move S₀ F ↔ ∃ c : ℕ → Set Cell, RunGoal Move c S₀ F := by
  constructor
  · rintro ⟨T, S, h0, hT, hstep⟩
    exact ⟨S, h0, T, hT, hstep⟩
  · rintro ⟨c, h0, T, hT, hstep⟩
    exact ⟨T, c, h0, hT, hstep⟩

/-! ## The goal up to placement (hub task 178)

The papers compare the shape reached with the target **up to translations and rotations**:
"the shape resulting after the movement is `B` (possibly after rotations and translations of the
resulting shape, depending on the application)" ([Michail2019Transformation] §2, p. 7); "decide
whether `A` can be transformed to `B` (usually, under translations and rotations of the shapes)"
(§2.1, p. 9); Definition 16 (p. 30) minimises "over all possible relative placements"; and
[Almethen2020Pushing] footnote 2, p. 7, the same.  The models of the family read this placed goal
(`RunGoalPlaced`, reading G2 of the task-178 contract: translations and quarter turns of the grid);
`Goal`, `RunGoal` and `goal_iff_runGoal` stay exact (they are `Specs.Transforms`). -/

/-- The rotation of the grid by `k` quarter turns about the origin. -/
def rotQ : ℕ → Cell → Cell
  | 0, x => x
  | k + 1, x => Problems.rot90 (rotQ k x)

/-- The shape `S` is the target shape `F` **placed** somewhere in the grid: the image of `F` under
one of the four rotations of the grid by quarter turns followed by a translation. -/
def Placed (F S : Set Cell) : Prop :=
  ∃ k < 4, ∃ v : Cell, S = (fun x => rotQ k x + v) '' F

/-- A shape is placed as itself (no rotation, no translation). -/
theorem Placed_refl (F : Set Cell) : Placed F F :=
  ⟨0, by norm_num, 0, by simp [rotQ]⟩

/-- The goal of the family on a run of shapes, **up to placement**: the run starts in `S₀` and
reaches a placed copy of the target shape `F` by allowed moves, one module moving at each step. -/
def RunGoalPlaced (Move : Set Cell → Cell → Cell → Prop) (c : ℕ → Set Cell)
    (S₀ F : Set Cell) : Prop :=
  c 0 = S₀ ∧ ∃ T, Placed F (c T) ∧ ∀ t < T, ∃ p p', Move (c t) p p' ∧
    c (t + 1) = insert p' (c t \ {p})

/-- The exact goal implies the placed one. -/
theorem RunGoal.placed {Move : Set Cell → Cell → Cell → Prop} {c : ℕ → Set Cell}
    {S₀ F : Set Cell} (h : RunGoal Move c S₀ F) : RunGoalPlaced Move c S₀ F := by
  obtain ⟨h0, T, hT, hs⟩ := h
  exact ⟨h0, T, hT ▸ Placed_refl F, hs⟩

/-- The one-module shape at `(0, 0)` is the target `{(1, 0)}` placed (a translation). -/
theorem placed_oneCell : Placed {(1, 0)} {(0, 0)} :=
  ⟨0, by norm_num, (-1, 0), by norm_num [rotQ]⟩

/-- **Sanity (task 178)**: with the placed goal, one module at `(0, 0)` reaches the target
`{(1, 0)}` with no move at all, for every move relation.  (With the exact goal it needs a move.) -/
theorem runGoalPlaced_oneCell (Move : Set Cell → Cell → Cell → Prop) :
    RunGoalPlaced Move (fun _ => {(0, 0)}) {(0, 0)} {(1, 0)} :=
  ⟨rfl, 0, placed_oneCell, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩

/-- The **shape** of an execution of a Look–Compute–Move system: the cells the
entities occupy, round by round. -/
def executionShape {ι : Type*} {sys : Common.System ι} {S : Type*}
    {alg : Common.Algorithm sys S} (e : Common.Execution sys alg) : ℕ → Set sys.Pos :=
  fun t => {x | ∃ i, (e.conf t i).1.1 = x}

/-- The goal of the family, read on an **execution** of the Look–Compute–Move engine
of `Common/Round.lean`: the modules occupy the start shape in the first round and
reach the target shape by allowed moves.

The Look–Compute–Move system of the *centralised* model -- the one whose entity is
a module and whose action is a rotation or a sliding -- is not built
(`MobilityMatters/Matter/LCM.lean` is the amoebot system), so no model of the family
reads this goal: the generated models read a plan (`RunGoalPlaced`). -/
def ExecGoal {ι : Type*} {sys : Common.System ι} {S : Type*}
    {alg : Common.Algorithm sys S} (e : Common.Execution sys alg)
    (Move : Set Cell → Cell → Cell → Prop) (S₀ F : Set Cell)
    (hpos : sys.Pos = Cell) : Prop :=
  RunGoal Move (fun t => (executionShape e t).image (show sys.Pos → Cell from
    Eq.mpr (Eq.symm hpos))) S₀ F

/-! ## The instances of the family -/

/-- An **instance** of the family: the modules start in the **shape** `start`, a
connected set of cells, and must reach the **target shape** `target`, which is
connected too and has the same number of modules
([Michail2019Transformation], §5: "any two connected shapes `A`, `B` of the same
order"). -/
structure Instance where
  /-- the initial shape: the cells the modules occupy -/
  start : Set Cell
  /-- the target shape -/
  target : Set Cell
  /-- the initial shape is connected -/
  start_connected : ConnectedShape start
  /-- the target shape is connected -/
  target_connected : ConnectedShape target
  /-- the initial shape is finite: it has `n` modules ([Michail2019Transformation] §2, "`n`
  nodes"; task 178: `ncard` of an infinite set is `0`, so without this field infinite shapes were
  admitted) -/
  start_finite : start.Finite
  /-- the target shape has as many modules as the initial shape -/
  same_size : start.ncard = target.ncard

/-- The **goal of an instance**: the shape of the instance transforms into its
target shape. -/
def Instance.goal (inst : Instance) (Move : Set Cell → Cell → Cell → Prop) : Prop :=
  Goal Move inst.start inst.target

/-- The **trivial instance** of the family: one module, which already occupies the
target shape. -/
def trivialInstance : Instance where
  start := {(0, 0)}
  target := {(0, 0)}
  start_connected := connected_single (0, 0)
  target_connected := connected_single (0, 0)
  start_finite := Set.finite_singleton _
  same_size := by simp

/-- The **one-cell instance** (task 178): one module at `(0, 0)`, target `{(1, 0)}`.  It is solved
with no move under the placed goal (`runGoalPlaced_oneCell`). -/
def oneCellInstance : Instance where
  start := {(0, 0)}
  target := {(1, 0)}
  start_connected := connected_single (0, 0)
  target_connected := connected_single (1, 0)
  start_finite := Set.finite_singleton _
  same_size := by simp

/-! ## The moves of the mechanism -/

/-- A move relation is **sound** when the module that moves leaves an occupied cell
for an empty one: no two modules ever occupy the same cell
([Michail2019Transformation], §2: "no two nodes can occupy the same cell at the
same time"). -/
def SoundMove (Move : Set Cell → Cell → Cell → Prop) : Prop :=
  ∀ S p p', Move S p p' → p ∈ S ∧ p' ∉ S

/-- The rotations are sound: the module that rotates leaves its cell for an empty
one. -/
theorem rotationMove_sound : SoundMove Problems.RotationMove := by
  intro S p p' h
  rcases h with ⟨hp, u, hu, w, hw, -, -, -, hp'⟩
  exact ⟨hp, hp'⟩

/-- The rotations and the slidings are sound. -/
theorem rotationOrSlidingMove_sound : SoundMove Problems.RotationOrSlidingMove := by
  intro S p p' h
  rcases h with h | h
  · exact rotationMove_sound S p p' h
  · rcases h with ⟨hp, u, hu, w, hw, -, -, -, hp'⟩
    exact ⟨hp, hp'⟩

/-- A move relation **preserves the colour** of the chessboard: the module that
moves ends on a cell of the same colour as the one it left. -/
def ColourPreserving (Move : Set Cell → Cell → Cell → Prop) : Prop :=
  ∀ S p p', Move S p p' → (Even (p.1 + p.2) ↔ Even (p'.1 + p'.2))

/-- The four unit vectors of the square grid, one by one. -/
theorem unit4_cases {u : Cell} (hu : u ∈ Problems.unit4) :
    u = (1, 0) ∨ u = (0, 1) ∨ u = (-1, 0) ∨ u = (0, -1) := by
  simp only [Problems.unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  exact hu

/-- A cell is either the quarter turn of `u` or its opposite. -/
theorem mem_rot90 {u w : Cell}
    (hw : w ∈ ({Problems.rot90 u, -Problems.rot90 u} : Set Cell)) :
    w = Problems.rot90 u ∨ w = -Problems.rot90 u := by
  rcases Set.mem_insert_iff.mp hw with hw | hw
  · exact Or.inl hw
  · exact Or.inr (Set.mem_singleton_iff.mp hw)

/-- The sum of the coordinates of a unit step of the grid and of the perpendicular
step is even: the cell a rotation ends on is diagonal to the cell it starts from,
and the two have the same colour of the chessboard. -/
theorem unit4_rot90_even {u w : Cell} (hu : u ∈ Problems.unit4)
    (hw : w ∈ ({Problems.rot90 u, -Problems.rot90 u} : Set Cell)) :
    Even ((u.1 + u.2) + (w.1 + w.2)) := by
  rcases unit4_cases hu with hu | hu | hu | hu <;> subst hu <;>
    rcases mem_rot90 hw with hw | hw <;> subst hw <;>
    rw [Int.even_iff] <;> norm_num [Problems.rot90]

/-- Adding an even number to an integer does not change its parity. -/
theorem even_add_even {m n : ℤ} (hn : Even n) : Even (m + n) ↔ Even m := by
  rw [Int.even_add]
  constructor
  · intro h
    exact h.mpr hn
  · intro h
    exact ⟨fun _ => hn, fun _ => h⟩

/-- **A rotation preserves the colour** ([Michail2019Transformation], §3,
Observation 1: "The rotation movement is color-preserving"). -/
theorem rotationMove_preserves_colour : ColourPreserving Problems.RotationMove := by
  intro S p p' h
  rcases h with ⟨-, u, hu, w, hw, -, -, hp', -⟩
  subst hp'
  have key : Even ((u.1 + u.2) + (w.1 + w.2)) := unit4_rot90_even hu hw
  have hsplit : (p + u + w).1 + (p + u + w).2
      = (p.1 + p.2) + ((u.1 + u.2) + (w.1 + w.2)) := by
    simp
    ring
  rw [hsplit]
  exact (even_add_even key).symm

/-! ## The transformations -/

/-- A **sequential transformation**: the shapes of a transformation in which exactly
one module moves at each step ([Michail2019Transformation], §2: "in the sequential
case, at most one movement may occur per step"). -/
structure Plan (Move : Set Cell → Cell → Cell → Prop) (S₀ F : Set Cell) where
  /-- the number of steps -/
  steps : ℕ
  /-- the shape at each step -/
  shapes : ℕ → Set Cell
  /-- the first shape is the start shape -/
  h0 : shapes 0 = S₀
  /-- the shape after the last step is the target shape -/
  hF : shapes steps = F
  /-- at each step exactly one module moves, by an allowed move: the module at the
  first cell of the pair moves to the second one -/
  hstep : ∀ t < steps, ∃ q : Cell × Cell, Move (shapes t) q.1 q.2 ∧
    shapes (t + 1) = insert q.2 (shapes t \ {q.1})

/-- A sequential transformation **is** a transformation. -/
theorem plan_iff_transforms {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell} :
    Nonempty (Plan Move S₀ F) ↔ Specs.Transforms Move S₀ F := by
  constructor
  · rintro ⟨plan⟩
    refine ⟨plan.steps, plan.shapes, plan.h0, plan.hF, ?_⟩
    intro t ht
    obtain ⟨q, hm, hs⟩ := plan.hstep t ht
    exact ⟨q.1, q.2, hm, hs⟩
  · rintro ⟨T, S, h0, hT, hstep⟩
    refine ⟨⟨T, S, h0, hT, ?_⟩⟩
    intro t ht
    obtain ⟨p, p', hm, hs⟩ := hstep t ht
    exact ⟨(p, p'), hm, hs⟩

/-! ## The measures -/

/-- The **number of moves** of a sequential transformation: exactly one module moves
at each step, and a **move** is one rotation or one sliding
([Michail2019Transformation], §2), so the number of steps is the number of moves.
This is the survey's measure `moves` ("sequential moves"). -/
def Plan.moves {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell}
    (plan : Plan Move S₀ F) : ℕ :=
  plan.steps

/-- The shape `cfg` **is** the target shape `F`. -/
def IsTarget (F : Set Cell) (cfg : Set Cell) : Prop := cfg = F

/-- The **time** at which a sequential transformation reaches its target shape: the
first step at which the shape is the target one.  This is the time of first success
of `Common/Goals.lean`; the survey's measure `time` is the **parallel** time, read
below. -/
noncomputable abbrev Plan.time {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell}
    (plan : Plan Move S₀ F) (h : ∃ t, IsTarget F (plan.shapes t)) : ℕ :=
  Measures.firstTime (P := IsTarget F) (c := plan.shapes) h

/-- In the step of the **time** of a sequential transformation, the target shape is
reached. -/
theorem planTime_spec {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell}
    {plan : Plan Move S₀ F} {h : ∃ t, IsTarget F (plan.shapes t)} :
    IsTarget F (plan.shapes (plan.time h)) :=
  Measures.firstTime_spec (P := IsTarget F) (c := plan.shapes) (h := h)

/-- The **time** of a sequential transformation is the least step at which the
target shape is reached. -/
theorem planTime_le {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell}
    {plan : Plan Move S₀ F} {h : ∃ t, IsTarget F (plan.shapes t)} {t : ℕ}
    (ht : IsTarget F (plan.shapes t)) : plan.time h ≤ t :=
  Measures.firstTime_le (P := IsTarget F) (c := plan.shapes) (h := h) ht

/-- The **least number of moves** with which the shape `S₀` transforms into `F`: the
least number of steps of a transformation.  The bounds of the survey on the measure
`moves` -- the `O(n²)` moves of [Michail2019Transformation] (§5) and the `Ω(n²)`
moves of their Theorem 18 -- concern this number for the exact target `F`.  No survey
row reads it: the generated rows read the placed goal (`Placed`, hub task 178) through
the move bound of the assembler. -/
noncomputable abbrev minMoves {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell}
    (h : Specs.Transforms Move S₀ F) : ℕ :=
  Measures.firstTime (P := fun T => ∃ plan : Plan Move S₀ F, plan.steps = T)
    (c := fun T => T) (by
      obtain ⟨plan⟩ := plan_iff_transforms.mpr h
      exact ⟨plan.steps, plan, rfl⟩)

/-- There is a transformation with exactly the least number of moves. -/
theorem minMoves_spec {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell}
    (h : Specs.Transforms Move S₀ F) :
    ∃ plan : Plan Move S₀ F, plan.steps = minMoves h :=
  Measures.firstTime_spec (P := fun T => ∃ plan : Plan Move S₀ F, plan.steps = T) (c := fun T => T) (h := by
    obtain ⟨plan⟩ := plan_iff_transforms.mpr h
    exact ⟨plan.steps, plan, rfl⟩)

/-- The least number of moves is at most the number of moves of any
transformation. -/
theorem minMoves_le {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell}
    {h : Specs.Transforms Move S₀ F} {T : ℕ}
    (hT : ∃ plan : Plan Move S₀ F, plan.steps = T) : minMoves h ≤ T :=
  Measures.firstTime_le (P := fun T => ∃ plan : Plan Move S₀ F, plan.steps = T) (c := fun T => T) (h := by
    obtain ⟨plan⟩ := plan_iff_transforms.mpr h
    exact ⟨plan.steps, plan, rfl⟩) hT

/-- A **parallel step**: several modules move at the same time, from the shape `S`
to the shape `S'`.  The modules that move are the cells of the finite set `P`, and
`f p` is the cell the module at `p` moves to.

The condition is the one of [Michail2019Transformation], §2 (footnote 1): the
movements of one step are "valid", that is, "their whole movement paths correspond
to pairwise disjoint sub-areas of the grid".  It is read here as: the modules that
move are distinct, their destinations are distinct, no module moves into the cell
another module of the same step vacates, and every module moves into an empty cell.
The condition on the *swept* areas is not part of this definition; it is in the model
layer (`Assemble.Matter.Centralised.Parallel.sweep` and `ValidParallelStep`,
`Assemble/Matter/Centralised/Parallel.lean`), which `model_sliding_parallel` reads. -/
def ParallelStep (Move : Set Cell → Cell → Cell → Prop) (S S' : Set Cell)
    (P : Finset Cell) (f : Cell → Cell) : Prop :=
  (∀ p ∈ P, Move S p (f p)) ∧
  (∀ p ∈ P, f p ∉ S) ∧
  (∀ p ∈ P, ∀ q ∈ P, f p = f q → p = q) ∧
  (∀ p ∈ P, f p ∉ P) ∧
  S' = (S \ (P : Set Cell)) ∪ f '' (P : Set Cell)

/-- A **parallel transformation**: the shapes of a transformation in which several
modules may move at each step ([Michail2019Transformation], §2: "in the parallel
case any number of 'valid' movements may occur in parallel"). -/
structure ParallelPlan (Move : Set Cell → Cell → Cell → Prop) (S₀ F : Set Cell) where
  /-- the number of parallel steps -/
  steps : ℕ
  /-- the shape at each step -/
  shapes : ℕ → Set Cell
  /-- the modules that move at each step -/
  moved : ℕ → Finset Cell
  /-- the cell each module moves to at each step -/
  dest : ℕ → Cell → Cell
  /-- the first shape is the start shape -/
  h0 : shapes 0 = S₀
  /-- the shape after the last step is the target shape -/
  hF : shapes steps = F
  /-- every step is a parallel step -/
  hstep : ∀ t < steps, ParallelStep Move (shapes t) (shapes (t + 1)) (moved t) (dest t)

/-- The **parallel time** of a parallel transformation: the number of steps, in each
of which several modules may move at once.  This is the survey's measure `time`
("parallel time"). -/
def ParallelPlan.time {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell}
    (plan : ParallelPlan Move S₀ F) : ℕ :=
  plan.steps

/-- The **number of moves** of a parallel transformation: the total number of
modules that move. -/
noncomputable def ParallelPlan.moves {Move : Set Cell → Cell → Cell → Prop}
    {S₀ F : Set Cell} (plan : ParallelPlan Move S₀ F) : ℕ :=
  ∑ t ∈ Finset.range plan.steps, (plan.moved t).card

/-- The module that moves in a step of a sequential transformation, and the cell it
moves to.  In a step that is not part of the transformation, no module moves. -/
noncomputable def Plan.moveAt {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell}
    (plan : Plan Move S₀ F) (t : ℕ) : Cell × Cell :=
  if h : t < plan.steps then Classical.choose (plan.hstep t h) else ((0, 0), (0, 0))

/-- The module that moves in a step of a sequential transformation leaves its cell
for an empty one. -/
theorem Plan.moveAt_sound {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell}
    {plan : Plan Move S₀ F} (hsound : SoundMove Move) {t : ℕ} (ht : t < plan.steps) :
    (plan.moveAt t).1 ∈ plan.shapes t ∧ (plan.moveAt t).2 ∉ plan.shapes t ∧
      Move (plan.shapes t) (plan.moveAt t).1 (plan.moveAt t).2 ∧
      plan.shapes (t + 1) =
        insert (plan.moveAt t).2 (plan.shapes t \ {(plan.moveAt t).1}) := by
  have hne : (plan.moveAt t) = Classical.choose (plan.hstep t ht) := by
    simp [Plan.moveAt, ht]
  rw [hne]
  obtain ⟨hm, hs⟩ := Classical.choose_spec (plan.hstep t ht)
  obtain ⟨hp, hp'⟩ := hsound _ _ _ hm
  exact ⟨hp, hp', hm, hs⟩

/-- The cell the module at `c` occupies after the step `t` of a sequential
transformation: the cell it moves to if it is the module that moves in that step,
and its own cell otherwise. -/
noncomputable def Plan.destAt {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell}
    (plan : Plan Move S₀ F) (t : ℕ) (c : Cell) : Cell :=
  if c = (plan.moveAt t).1 then (plan.moveAt t).2 else c

/-- A sequential transformation is a parallel transformation in which one module
moves at each step. -/
noncomputable def Plan.toParallel {Move : Set Cell → Cell → Cell → Prop}
    {S₀ F : Set Cell} (plan : Plan Move S₀ F) (hsound : SoundMove Move) :
    ParallelPlan Move S₀ F :=
  ⟨plan.steps, plan.shapes, fun t => {(plan.moveAt t).1}, fun t c => plan.destAt t c,
    plan.h0, plan.hF, by
    intro t ht
    obtain ⟨hp, hp', hm, hs⟩ := plan.moveAt_sound hsound ht
    have hne : (plan.moveAt t).2 ≠ (plan.moveAt t).1 := by
      intro hcon
      rw [hcon] at hp'
      exact hp' hp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hpmem
      have hpmem' : p = (plan.moveAt t).1 := by simpa using hpmem
      subst hpmem'
      simpa [Plan.destAt] using hm
    · intro p hpmem
      have hpmem' : p = (plan.moveAt t).1 := by simpa using hpmem
      subst hpmem'
      simpa [Plan.destAt] using hp'
    · intro p hpq q hqm hpqm
      have hpq' : p = (plan.moveAt t).1 := by simpa using hpq
      have hqm' : q = (plan.moveAt t).1 := by simpa using hqm
      subst hpq'
      subst hqm'
      rfl
    · intro p hpmem
      have hpmem' : p = (plan.moveAt t).1 := by simpa using hpmem
      subst hpmem'
      simpa [Plan.destAt] using hne
    · rw [hs, Set.insert_eq]
      have h2 : (fun c => plan.destAt t c) '' ({(plan.moveAt t).1} : Finset Cell)
          = ({(plan.moveAt t).2} : Set Cell) := by simp [Plan.destAt]
      rw [h2]
      simp⟩

/-- The parallel transformation that a sequential transformation gives. -/
theorem parallelOf {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell}
    (hsound : SoundMove Move) (h : Specs.Transforms Move S₀ F) :
    Nonempty (ParallelPlan Move S₀ F) := by
  obtain ⟨plan⟩ := plan_iff_transforms.mpr h
  exact ⟨plan.toParallel hsound⟩

/-- The **least parallel time** with which the shape `S₀` transforms into `F`: the
least number of parallel steps of a parallel transformation.  The bounds of the
survey on the measure `time` -- the `O(n)` parallel time of
[Michail2019Transformation] (§5) and the `Ω(n)` of their Proposition 15 -- concern
this number for the exact target `F`.  No survey row reads it: the generated rows read
the placed goal (`Placed`, hub task 178) through the time bound of the parallel model. -/
noncomputable abbrev minTime {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell}
    (h : Nonempty (ParallelPlan Move S₀ F)) : ℕ :=
  Measures.firstTime (P := fun K => ∃ plan : ParallelPlan Move S₀ F, plan.steps = K)
    (c := fun K => K) (by
      obtain ⟨plan⟩ := h
      exact ⟨plan.steps, plan, rfl⟩)

/-- There is a parallel transformation with exactly the least parallel time. -/
theorem minTime_spec {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell}
    (h : Nonempty (ParallelPlan Move S₀ F)) :
    ∃ plan : ParallelPlan Move S₀ F, plan.steps = minTime h :=
  Measures.firstTime_spec (P := fun K => ∃ plan : ParallelPlan Move S₀ F, plan.steps = K) (c := fun K => K) (h := by
    obtain ⟨plan⟩ := h
    exact ⟨plan.steps, plan, rfl⟩)

/-- The least parallel time is at most the number of steps of any parallel
transformation. -/
theorem minTime_le {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell}
    {h : Nonempty (ParallelPlan Move S₀ F)} {K : ℕ}
    (hK : ∃ plan : ParallelPlan Move S₀ F, plan.steps = K) : minTime h ≤ K :=
  Measures.firstTime_le (P := fun K => ∃ plan : ParallelPlan Move S₀ F, plan.steps = K) (c := fun K => K) (h := by
    obtain ⟨plan⟩ := h
    exact ⟨plan.steps, plan, rfl⟩) hK

/-- **Parallelism does not hurt**: the least parallel time is at most the least
number of moves, because a sequential transformation is a parallel one. -/
theorem minTime_le_minMoves {Move : Set Cell → Cell → Cell → Prop} {S₀ F : Set Cell}
    (hsound : SoundMove Move) (h : Specs.Transforms Move S₀ F) :
    minTime (parallelOf hsound h) ≤ minMoves h := by
  have hpar : Nonempty (ParallelPlan Move S₀ F) := parallelOf hsound h
  obtain ⟨plan, hplan⟩ := minMoves_spec h
  refine minTime_le (h := hpar) ⟨plan.toParallel hsound, ?_⟩
  exact hplan

/-! ## The defaults of the family -/

/-- The assumptions the survey records for the two variants of the family
(`data/problems/centralised-transformations.json`). -/
def surveyAssumptions : String → Assumptions
  | "rotation" => [("mechanism", "rotation")]
  | "sliding" => [("mechanism", "sliding")]
  | _ => []

/-- The **axes the family ignores**: the survey's `ignore_axes` for
`centralised-transformations` -- the six axes of the model *programmable matter*
(`data/models/programmable-matter.json`) that the family does not read. -/
def ignoredAxes : List String :=
  ["orientation", "scheduler", "memory", "algorithm", "shape", "connectivity"]

/-- The **defaults** of the family: the value of each of the six ignored axes, at
the level-0 value of the axis.

* `orientation = none`: the centralised algorithm sees the whole shape, so the
  modules have no orientation to agree on;
* `scheduler = weak`: the algorithm chooses the moves itself, so no scheduler
  activates the modules;
* `memory = oblivious`: the algorithm is a function of the shape it is given;
* `algorithm = deterministic`: no random choices;
* `shape = holes`: the initial shape is connected, and it may have holes;
* `connectivity = connected`: the shape stays connected.  This is the value the
  *results* of [Michail2019Transformation] assume, and the family ignores the axis
  because the goal does not require it: the results that preserve the connectivity
  state it as a precondition. -/
def defaults : Assumptions :=
  [("orientation", "none"), ("scheduler", "weak"), ("memory", "oblivious"),
    ("algorithm", "deterministic"), ("shape", "holes"), ("connectivity", "connected")]

/-- The **assumptions of a variant**: the ones the survey records, together with the
defaults of the axes it does not record. -/
def variantAssumptions (v : String) : Assumptions :=
  surveyAssumptions v ++ defaults

/-- The **standard values** of the family: the assumptions the survey records for
the standard variant `rotation`, together with the defaults of the six axes the
family ignores. -/
def standardAssumptions : Assumptions := variantAssumptions "rotation"

/-- The **standard values** of the family are the assumptions of the standard
variant `rotation`, together with the defaults of the axes the family ignores. -/
theorem standardAssumptions_eq :
    standardAssumptions =
      [("mechanism", "rotation"), ("orientation", "none"), ("scheduler", "weak"),
        ("memory", "oblivious"), ("algorithm", "deterministic"), ("shape", "holes"),
        ("connectivity", "connected")] := rfl

/-- The defaults of the family mention **only** ignored axes. -/
theorem defaults_are_ignored : ∀ p ∈ defaults, p.1 ∈ ignoredAxes := by
  simp [defaults, ignoredAxes]

/-- The family reads the axis `mechanism`, which it does **not** ignore. -/
theorem mechanism_not_ignored : "mechanism" ∉ ignoredAxes := by
  simp [ignoredAxes]

/-! ## Sanity: the goals can be met -/

/-- **The goal of the variant `rotation` is satisfiable**: the modules that already
occupy the target shape form it, and no move is needed. -/
theorem goalRotation_satisfiable (S : Set Cell) : GoalRotation S S := by
  refine ⟨0, fun _ => S, rfl, rfl, ?_⟩
  intro t ht
  exact absurd ht (Nat.not_lt_zero _)

/-- **The goal of the variant `sliding` is satisfiable**: the modules that already
occupy the target shape form it, and no move is needed. -/
theorem goalSliding_satisfiable (S : Set Cell) : GoalSliding S S := by
  refine ⟨0, fun _ => S, rfl, rfl, ?_⟩
  intro t ht
  exact absurd ht (Nat.not_lt_zero _)

/-- **The goal of an instance is satisfiable**: the trivial instance -- the modules
start in the target shape -- is solved without a single move. -/
theorem instanceGoal_satisfiable (Move : Set Cell → Cell → Cell → Prop) :
    (trivialInstance : Instance).goal Move := by
  refine ⟨0, fun _ => {(0, 0)}, rfl, rfl, ?_⟩
  intro t ht
  exact absurd ht (Nat.not_lt_zero _)

/-! ## Sanity: the goals are not trivial -/

/-- **A transformation never changes the number of modules**: a shape with one
module stays a shape with one module, because at every step one module leaves an
occupied cell for an empty one. -/
theorem plan_single {Move : Set Cell → Cell → Cell → Prop} (hsound : SoundMove Move)
    {S₀ F : Set Cell} (h : Specs.Transforms Move S₀ F) {a : Cell} (h0 : S₀ = {a}) :
    ∃ b, F = {b} := by
  obtain ⟨T, S, hS0, hST, hstep⟩ := h
  have key : ∀ t, t ≤ T → ∃ b, S t = {b} := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨a, hS0.trans h0⟩
    | succ t ih =>
      intro ht
      obtain ⟨p, p', hm, hs⟩ := hstep t (by omega)
      obtain ⟨hp, -⟩ := hsound _ _ _ hm
      obtain ⟨b, hb⟩ := ih (by omega)
      have hpb : p = b := by
        have : p ∈ S t := hp
        rw [hb] at this
        exact Set.mem_singleton_iff.mp this
      refine ⟨p', ?_⟩
      have hstep' : S (t + 1) = {p'} := by
        rw [hs, hb, hpb]
        simp
      exact hstep'
  obtain ⟨b, hb⟩ := key T le_rfl
  exact ⟨b, hST.symm.trans hb⟩

/-- **A transformation that preserves the colour of the chessboard never changes
the colour of a module**: a module that starts on a black cell ends on a black
cell ([Michail2019Transformation], §3, Observation 1). -/
theorem plan_single_colour {Move : Set Cell → Cell → Cell → Prop}
    (hsound : SoundMove Move) (hcol : ColourPreserving Move)
    {S₀ F : Set Cell} (h : Specs.Transforms Move S₀ F) {a : Cell}
    (ha : Even (a.1 + a.2)) (h0 : S₀ = {a}) :
    ∃ b, F = {b} ∧ Even (b.1 + b.2) := by
  obtain ⟨T, S, hS0, hST, hstep⟩ := h
  have key : ∀ t, t ≤ T → ∃ b, S t = {b} ∧ Even (b.1 + b.2) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨a, hS0.trans h0, ha⟩
    | succ t ih =>
      intro ht
      obtain ⟨p, p', hm, hs⟩ := hstep t (by omega)
      obtain ⟨hp, -⟩ := hsound _ _ _ hm
      obtain ⟨b, hb, hbe⟩ := ih (by omega)
      have hpb : p = b := by
        have : p ∈ S t := hp
        rw [hb] at this
        exact Set.mem_singleton_iff.mp this
      have hpe : Even (p'.1 + p'.2) := by
        have hcol' := hcol _ _ _ hm
        rw [hpb] at hcol'
        exact hcol'.mp hbe
      refine ⟨p', ?_, hpe⟩
      have hstep' : S (t + 1) = {p'} := by
        rw [hs, hb, hpb]
        simp
      exact hstep'
  obtain ⟨b, hb, hbe⟩ := key T le_rfl
  exact ⟨b, hST.symm.trans hb, hbe⟩

/-- **The goal of the variant `rotation` is not trivial**: a shape with one module
is never transformed into a shape with two modules. -/
theorem goalRotation_not_trivial : ¬ GoalRotation {(0, 0)} {(0, 0), (1, 0)} := by
  intro h
  obtain ⟨b, hb⟩ := plan_single rotationMove_sound h rfl
  have h1 : (0, 0) = b := by
    have : (0, 0) ∈ ({(0, 0), (1, 0)} : Set Cell) := by simp
    rw [hb] at this
    exact Set.mem_singleton_iff.mp this
  have h2 : (1, 0) = b := by
    have : (1, 0) ∈ ({(0, 0), (1, 0)} : Set Cell) := by simp
    rw [hb] at this
    exact Set.mem_singleton_iff.mp this
  have hz : (0 : ℤ) = 1 := congrArg Prod.fst (h1.trans h2.symm)
  omega

/-- **The goal of the variant `sliding` is not trivial**: a shape with one module is
never transformed into a shape with two modules. -/
theorem goalSliding_not_trivial : ¬ GoalSliding {(0, 0)} {(0, 0), (1, 0)} := by
  intro h
  obtain ⟨b, hb⟩ := plan_single rotationOrSlidingMove_sound h rfl
  have h1 : (0, 0) = b := by
    have : (0, 0) ∈ ({(0, 0), (1, 0)} : Set Cell) := by simp
    rw [hb] at this
    exact Set.mem_singleton_iff.mp this
  have h2 : (1, 0) = b := by
    have : (1, 0) ∈ ({(0, 0), (1, 0)} : Set Cell) := by simp
    rw [hb] at this
    exact Set.mem_singleton_iff.mp this
  have hz : (0 : ℤ) = 1 := congrArg Prod.fst (h1.trans h2.symm)
  omega

/-- **The goal of the variant `rotation` is not trivial, and the obstruction is the
colour of the chessboard**: a module on a black cell is never transformed into a
module on a white cell ([Michail2019Transformation], Proposition 3: "If two shapes
`A` and `B` are color-inconsistent, then it is impossible to [transform `A` into
`B`]"). -/
theorem goalRotation_not_trivial_colour : ¬ GoalRotation {(0, 0)} {(0, 1)} := by
  intro h
  obtain ⟨b, hb, hbe⟩ :=
    plan_single_colour rotationMove_sound rotationMove_preserves_colour h (by
      rw [Int.even_iff]
      norm_num) rfl
  have hmem : (0, 1) ∈ ({(0, 1)} : Set Cell) := Set.mem_singleton_iff.mpr rfl
  rw [hb] at hmem
  have hb' : (0, 1) = b := Set.mem_singleton_iff.mp hmem
  have hbe' : Even (((0, 1) : Cell).1 + ((0, 1) : Cell).2) := by
    have hcell : b = (0, 1) := hb'.symm
    subst hcell
    exact hbe
  rw [Int.even_iff] at hbe'
  norm_num at hbe'

end MobilityMatters.Survey.CentralisedTransformations
