module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Plane.Robots
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are the
files `*Model.lean` in `MobilityMatters/Survey/Separation/`.
-/

/-!
# Separation: the goal of the family, its measures and its defaults

The survey's family `separation` (model `mobile-robots-in-the-plane`) is the
problem of sorting a swarm of **unconscious coloured robots** by colour.  Each
**robot** is a point of the plane that repeatedly takes a **snapshot** of the
others (**Look**), computes a destination and moves there (**Compute** and
**Move**); each robot carries a fixed **colour**, which the other robots see and
which the robot itself does not see: the robot is **unconscious** of its own
colour ([Flocchini2025Separation], abstract p.183: a colour "visible by the other
robots, but not by itself").  The robots must arrange themselves so
that the **colour classes** -- the sets of the robots of one colour -- are
**separated**, each class in a region of its own.

This file gives the family its **goal**, its **measures** and its **defaults**,
once; the variants differ in their *assumptions*, and the two readings of the
goal differ in the *shape* of the regions the colour classes are separated into.

| variant | the shape of the regions | the Lean definition |
|---|---|---|
| `async` (**standard**) | **parallel lines** ([Flocchini2025Separation]) | `GoalAsync` |
| `opaque` | **concentric semicircles** of radii `i·rad` ([Pyati2026Separation], Definition 1) | `GoalOpaque` |

The separation itself is the **spec predicate** of the family,
`MobilityMatters.Specs.Separates` (`MobilityMatters/Specs/Plane.lean`, tagged
`-- problem: separation`), which is *reused* here and not restated: the
specification says that "the robots of each colour class end up in their own
region of an allowed kind (`Shape`: points, parallel lines, concentric
semicircles, ...), the regions pairwise disjoint", and the goal of a variant is
that specification read with the shapes of that variant.

The family has **no** goal of its own on the `goal` axis: the two variants ask
for the same task, in two shapes.  What the family *does* fix is the **memory**
of the robots: a robot reads the colours of the **others** and not its own.  That
is the **external light** of the plane, `Plane.FCOM`, and it is what the
*unconscious* condition is; the survey's data records no value on the `memory`
axis, so the axis would take its level-0 value (`oblivious`), which the family's
own statement overrides.  The condition is `Unconscious` below, and
`unconscious_of_fcom` shows that the plane's `FCOM` model realises it.

## The variants, their assumptions, and the Lean component of each

The second column is what the survey's data records for the variant
(`data/problems/separation.json`); the axes it does not mention take the
level-0 value of the axis -- the model's "nothing is assumed" value -- which is
written down in `planeDefaults` below.  The last column gives, for every axis,
the Lean component that realises the value.

| variant | assumptions recorded by the survey | the Lean components |
|---|---|---|
| `async` (**standard**) | body = point; visibility = unlimited; opacity = transparent; faults = none; frames = one-axis | body=point→`Plane.PointConfig`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; frames=one-axis→`Plane.OneAxis`; scheduler=async→`Schedule.IsAsync`; memory=fcom→`Plane.FCOM` and `Unconscious` (fixed by the family's statement); movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; goal→`GoalAsync` |
| `opaque` | body = point; visibility = unlimited; faults = none; scheduler = ssync; frames = one-axis | as `async`, with scheduler=ssync→`Schedule.IsSSync`; opacity=opaque→`Plane.SeesOpaque` (the level-0 value of the axis, which the title of the variant confirms); goal→`GoalOpaque` |

The components live in the layers of `DESIGN.md`: `Plane.PointConfig`,
`Plane.SeesUnlimited`, `Plane.SeesTransparent`, `Plane.SeesOpaque`,
`Plane.PlaneNoFaults`, `Plane.OneAxis`, `Plane.FCOM`, `Plane.NonRigidMove`,
`Plane.DeterministicCompute` and `Plane.AnonymousRobots` in
`MobilityMatters/Plane/Robots.lean`; `Schedule.IsAsync` and `Schedule.IsSSync` in
`MobilityMatters/Common/Schedule.lean`; `Common.Multiplicity.none` in
`MobilityMatters/Common/Multiplicity.lean`; the goal of the family in this file;
and the specification `Specs.Separates` in `MobilityMatters/Specs/Plane.lean`.

**PENDING** -- the parts that do not exist yet:

* the **model** of each variant, `model_<variant> : MobilityMatters.Formalization.Model`,
  in `MobilityMatters/Survey/Separation/<Variant>.lean`;
* the **coloured Look–Compute–Move system of the plane**: the system's light is
  the colour of the robot, and the colours are *per robot* and *fixed*.  The
  system's light is one type for all the robots, and its algorithm gives them
  all the same initial light (`Common.Algorithm.initLight`), so the coloured
  system is PENDING in `MobilityMatters/Plane/LCM.lean` (the system there,
  `Plane.planeSystem`, has `Light := Unit`);
* the **relation between the rounds of the engine and the epochs of the
  asynchronous schedule**, which the engine leaves to the domain layers
  (`Common/Round.lean`): PENDING in `MobilityMatters/Plane/LCM.lean`;
* the **epoch measure** of the asynchronous scheduler, next to `FirstTime` and
  `StopTime` in `MobilityMatters/Common/Goals.lean`;
* the **assembler** of the plane, `MobilityMatters/Assemble/Plane.lean`.

## The measures

The family records two measures (`data/problems/separation.json`, `measures`):

* the **time**: "rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task is
  done"; `'finite'` when only solvability is known.  `SeparationTime` below is the
  time of first success of `Common/Goals.lean`, counted in **rounds**.  Both
  sources count **epochs**: [Flocchini2025Separation] (ASYNC, Theorem 2 p.189,
  `O(n(⌈h/δ⌉+⌈w/δ⌉))` epochs) and [Pyati2026Separation] (SSYNC, p.4: "Time is
  measured in terms of epochs").  The `O(n)` of [Pyati2026Separation], Theorem 1
  p.23, is `O(n)` **epochs**, not `O(n)` rounds: under a fair SSYNC scheduler the
  adversary may activate, for arbitrarily many rounds, only a robot that has no
  move, so `O(n)` rounds is not what the paper proves (audit #314, O2).  The
  **epoch** measure, for SSYNC as well as for ASYNC, is PENDING, in
  `MobilityMatters/Common/Goals.lean` (a follow-up with the model task);
* the **colours**: "colours of the light per robot (0 for oblivious robots)".  The
  robots of this family carry **no light** ([Flocchini2025Separation] p.184,
  [Pyati2026Separation] p.3: oblivious, silent robots), so the survey's measure is
  `0` for every row, and *tight* because no algorithm uses fewer than `0` light
  colours.  The `m` colours of the robots are **input**: they are the field
  `Instance.col` of an instance, fixed by the adversary and not chosen by the
  algorithm, and they are **not** the measure (audit #314, D2).  The number of
  colour classes of the input is `ColourClasses m`, kept as a quantity of the
  instance; it is not the survey's measure `colours`.

## The defaults of the family

The **standard variant** is `async`, the one the survey marks `standard`.  The
family **ignores no axis** (`data/problems/separation.json`, `ignore_axes` is
the empty list): the axes a variant does not fix take the level-0 value of the
axis, and those values are `planeDefaults` below.  The assumptions that the
family's *statement* fixes, and that the survey's data does not record, are
`fixedAssumptions`: the `memory` axis is the external light `fcom`, the robot
reads the colours of the others and not its own.

## What is proved here

* the goal of a variant is the **specification of the family** read with the
  shapes of that variant (`separates_iff_exists_separatedAt`,
  `separated_imp_separates`, `goalOpaque_imp_separates`), the separation holds
  **at the round from which the run is stationary** and at every later round
  (`separated_stationary`), and the separation of a run is **eventually
  constant** (`separated_eventuallyConstant`);
* the regions the colour classes are separated into are what they are meant to
  be: two lines with the same normal and different offsets are disjoint
  (`parallelLines_disjoint`), two concentric semicircles of different radii are
  disjoint (`concentricSemicircles_disjoint`, `halfCircles_disjoint`), and two
  colour classes are disjoint (`colourClass_disjoint`);
* every goal of the family is **satisfiable on a trivial instance**
  (`goalAsync_twoLines`, `goalOpaque_twoArcs`), and **none of them is met by
  every run** (`not_goalAsync_together`, `not_goalOpaque_together`,
  `goalAsync_not_trivial`, `goalOpaque_not_trivial`): two robots of different
  colours that stand at the same point are never separated;
* the **measures**: the separation time is the time of first success of
  `Common/Goals.lean` (`separationTime_spec`, `separationTime_min`), and the
  number of colour classes of the input is `m` (`colours_eq`);
* the **unconscious** condition of the family is the plane's external light
  (`unconscious_of_fcom`);
* the **defaults**: the assumptions of each variant agree with the ones the
  generated file records (`asyncAssumptions_agrees_with_claims`,
  `opaqueAssumptions_agrees_with_claims`), and every axis of the model has a
  value in them (`asyncAssumptions_has_every_axis`,
  `opaqueAssumptions_has_every_axis`).

No result of the survey is proved here: the results of the family are statements
about *algorithms*, and the models of the variants -- with their schedules,
their frames, their snapshots and their colours -- are built in the layer above
this one (`MobilityMatters/Survey/Separation/<Variant>.lean`).

## The audit of hub task 314 (23 Nov 2026, contract approved by the coordinator)

| source | Lean name | status |
|---|---|---|
| [Flocchini2025Separation] SepL (p.185), separation at the stationarity time | `Separated`, `GoalAsync` | goal FAITHFUL (fixed: D1) |
| [Pyati2026Separation] Definition 1 (p.4), semicircles of radii `i·rad` | `SemicirclesAt`, `GoalOpaque` | goal FAITHFUL (fixed: O3) |
| [Pyati2026Separation] Theorem 1 (p.23), "without collision" | -- | NOT FORMALISED |
| [Seike2023Separation] (SSS 2023), the introductory row of `async` | `Claims.separation.obligation_Seike2023Separation_async_0` | NOT STATED (proposed, R1) |
| the survey's lower bound "impossible if some robot is uniquely coloured" | -- | not in the source (R3) |

* **D1, the goal.**  Both sources evaluate the separation **at the stationarity
  time** `t`: "∃t: (∀t' > t, P(t') = P(t)) and ..." ([Flocchini2025Separation]
  p.185, SepL; [Pyati2026Separation] Definition 1, p.4).  `Separated` therefore
  reads `SeparatedAt` on `c T`, the configuration from which the run is stationary;
  before the audit it read the separation at an independent round, which a run
  separated at round `0` and collapsed to one point afterwards satisfied.
* **O3, the semicircles.**  [Pyati2026Separation], Definition 1, p.4: "`k`
  concentric semicircles whose diameter is perpendicular to the `y`-axis.  The
  radius of the semicircle `s_i` is `rad_i = i·rad`", one per **present** colour.
  `GoalOpaque` asks for a centre `o`, a unit `rad > 0`, a side of the diameter
  (`up`, either side) and an **index** `idx` that maps the present colours
  bijectively onto `1, ..., k` (`IsColourIndex`); the robots of a colour `j` lie
  on the closed half-circle of radius `idx j · rad` (closed arcs, the endpoints of
  the diameter included: the algorithm puts the colour `c_k` there, p.12).
* **Preconditions of the sources, not recorded by the survey (D4, O5).**  "We
  assume that all the robots are initially located in distinct locations, and that
  each color in C is held by more than one robot" ([Flocchini2025Separation] p.184;
  the same in [Pyati2026Separation] p.3); the colours come from "a totally ordered
  set H known by all the robots" (p.184; [Pyati2026Separation] pp.3, 11); in
  `opaque` the robots have "no knowledge about the total number of robots n"
  ([Pyati2026Separation] p.3).  These restrict the admitted starts and the
  knowledge of the algorithm, so they belong to the **model** of each variant
  (PENDING: the generator task of the family), not to the goal.
* **O1, the movement of `opaque`.**  [Pyati2026Separation] p.4: "The movement is
  rigid, where a robot never stops before it reaches its destination."  The
  survey records no `movement` for `opaque`, so `opaqueAssumptions` keeps the
  level-0 value `non-rigid` until the survey's data is corrected (coordinator
  batch); a claim over a non-rigid model is stronger than the paper's.
* **R1, [Seike2023Separation].**  The source was not read (no open copy).  Per
  [Flocchini2025Separation] p.184 and [Pyati2026Separation] p.2 its positive result
  is the separation into **concentric circles** by oblivious robots with common
  **chirality** under **SSYNC**: a different scheduler, frame and shape from the
  variant `async` (ASYNC, one axis, parallel lines), so the row is proposed NOT
  STATED (`scripts/formalize.py`, `RESULT_NOT_STATED`); the survey's precondition
  "synchronous setting" is not carried by the generated obligation.
* **R3.**  [Flocchini2025Separation] proves one impossibility, Theorem 1 (p.185),
  with `n ≥ 6` robots and **no** axis agreement; the exclusion of a uniquely
  coloured robot is an assumption (abstract p.183), and the recorded bound is false
  for `n = 1` ("a single robot already satisfies the separation predicate", p.189).

[Seike2023Separation]: https://doi.org/10.1007/978-3-031-44274-2_24
[Flocchini2025Separation]: https://doi.org/10.1109/CANDARW64572.2024.00037
[Pyati2026Separation]: https://doi.org/10.1007/978-3-032-16632-6_5
-/

namespace MobilityMatters.Survey.Separation

open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Specs
open MobilityMatters.Formalization

variable {n m : ℕ}

/-! ## The colours -/

/-- The **colour class** of the colour `j`: the set of the robots that carry it.
The colour of a robot is fixed, and the other robots see it while the robot
itself does not: the robot is **unconscious** of its own colour
([Flocchini2025Separation], abstract p.183). -/
def ColourClass (col : Fin n → Fin m) (j : Fin m) : Set (Fin n) :=
  {i | col i = j}

/-- The robots of the colour class `j` are the ones the colour `j` is given to. -/
theorem colourClass_mem {col : Fin n → Fin m} {j : Fin m} {i : Fin n} (h : col i = j) :
    i ∈ ColourClass col j := h

/-- Two colour classes are **disjoint**: a robot carries one colour, and one
only. -/
theorem colourClass_disjoint {col : Fin n → Fin m} {j j' : Fin m} (hne : j ≠ j') :
    Disjoint (ColourClass col j) (ColourClass col j') := by
  refine Set.disjoint_left.mpr fun i h1 h2 => ?_
  have h1' : col i = j := h1
  have h2' : col i = j' := h2
  exact hne (h1'.symm.trans h2')

/-! ## The regions the colour classes are separated into -/

/-- The **line** with the normal `a` at the offset `b`: the set of the points `q`
with `a 0 * q 0 + a 1 * q 1 = b`.  For a normal `a` that is not the zero vector
this is a straight line, and two such lines with the same normal are **parallel**:
they have the same direction and are disjoint when their offsets differ
(`parallelLines_disjoint`). -/
def Line (a : Fin 2 → ℝ) (b : ℝ) : Set P :=
  {q | a 0 * q 0 + a 1 * q 1 = b}

/-- The family of **parallel lines** with the normal `a`: the lines of the plane
that are parallel to one another.  The separation of the colour classes into
parallel lines asks for one line per colour class, and the lines of two distinct
colour classes must be disjoint -- which they are when their offsets differ. -/
def ParallelLines (a : Fin 2 → ℝ) : Set (Set P) :=
  {R | ∃ b : ℝ, R = Line a b}

/-- Two lines with the same normal and different offsets are **disjoint**. -/
theorem parallelLines_disjoint {a : Fin 2 → ℝ} {b b' : ℝ} (hne : b ≠ b') :
    Disjoint (Line a b) (Line a b') := by
  refine Set.disjoint_left.mpr fun q hq1 hq2 => ?_
  have hq1' : a 0 * q 0 + a 1 * q 1 = b := hq1
  have hq2' : a 0 * q 0 + a 1 * q 1 = b' := hq2
  exact hne (hq1'.symm.trans hq2')

/-- The normal of the lines perpendicular to the agreed axis: the vector
`(0, 1)`. -/
def northNormal : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1

/-- The **horizontal line** at the height `b`: the line perpendicular to the
agreed axis (`y`) at the point `b` of it. -/
def HLine (b : ℝ) : Set P := {q | q 1 = b}

/-- The horizontal line at the height `b` is the line with the normal
`northNormal` at the offset `b`. -/
theorem line_northNormal (b : ℝ) : Line northNormal b = HLine b := by
  ext q
  simp only [Line, HLine, Set.mem_ofPred_eq]
  simp [northNormal]

/-- The **semicircular arc** of radius `r` centred at `o`, on the side of the
line through `o` perpendicular to the agreed axis that lies below `o`.  This is
the semicircle whose **diameter is perpendicular to the `y`-axis** of
[Pyati2026Separation], Definition 1: "a set of `k` concentric semicircles whose
diameter is perpendicular to the `y`-axis". -/
def Semicircle (o : P) (r : ℝ) : Set P :=
  {q | dist q o = r ∧ q 1 ≤ o 1}

/-- The family of **concentric semicircles** centred at `o`: the semicircular arcs
with the same centre and different radii.  The separation of the colour classes
into concentric semicircles asks for one semicircle per colour class, and the
semicircles of two distinct colour classes must be disjoint -- which they are
when their radii differ (`concentricSemicircles_disjoint`). -/
def ConcentricSemicircles (o : P) : Set (Set P) :=
  {R | ∃ r : ℝ, 0 < r ∧ R = Semicircle o r}

/-- Two concentric semicircles of different radii are **disjoint**. -/
theorem concentricSemicircles_disjoint {o : P} {r r' : ℝ} (hne : r ≠ r') :
    Disjoint (Semicircle o r) (Semicircle o r') := by
  refine Set.disjoint_left.mpr fun q ⟨hq1, _⟩ ⟨hq2, _⟩ => ?_
  exact hne (hq1.symm.trans hq2)

/-- The **closed half-circle** of radius `r` centred at `o`, on the side `up` of
the diameter through `o` perpendicular to the agreed `y`-axis: above the diameter
(`up = true`) or below it (`up = false`).  [Pyati2026Separation], Definition 1
(p.4), fixes the direction of the diameter and not the side; the endpoints of the
diameter belong to the arc. -/
def HalfCircle (o : P) (up : Bool) (r : ℝ) : Set P :=
  {q | dist q o = r ∧ (if up then o 1 ≤ q 1 else q 1 ≤ o 1)}

/-- The half-circle below the diameter is the semicircle `Semicircle`. -/
theorem halfCircle_false (o : P) (r : ℝ) : HalfCircle o false r = Semicircle o r := by
  ext q
  simp [HalfCircle, Semicircle]

/-- The family of the **concentric half-circles** centred at `o` on the side `up`
of the diameter, with positive radii. -/
def ConcentricHalfCircles (o : P) (up : Bool) : Set (Set P) :=
  {R | ∃ r : ℝ, 0 < r ∧ R = HalfCircle o up r}

/-- Two concentric half-circles on one side, of different radii, are
**disjoint**. -/
theorem halfCircles_disjoint {o : P} {up : Bool} {r r' : ℝ} (hne : r ≠ r') :
    Disjoint (HalfCircle o up r) (HalfCircle o up r') := by
  refine Set.disjoint_left.mpr fun q hq1 hq2 => ?_
  exact hne (hq1.1.symm.trans hq2.1)

/-! ## The goal of the family -/

/-- The **separation** of a single configuration: the robots of each colour class
stand in their own region, the regions are of the allowed kind and are pairwise
disjoint.  This is the specification `Specs.Separates`, read on a configuration. -/
def SeparatedAt {n m : ℕ} (col : Fin n → Fin m) (Shape : Set (Set P))
    (cfg : Config n) : Prop :=
  Specs.Separates col Shape (fun _ => cfg)

/-- The **separation** of the colour classes into regions of the allowed kind
`Shape`: from some round `T` on the robots do not move any more, and in the
configuration of the round `T` each colour class stands in its own region; the
regions are of the allowed kind and are pairwise disjoint.

The separation is evaluated **at the stationarity round** `T`, as in both sources:
"∃t: (∀t' > t, P(t') = P(t)) and (∀ c_i ∃ L_{c_i}: ...)" ([Flocchini2025Separation]
p.185, SepL; [Pyati2026Separation], Definition 1, p.4) (audit #314, D1).  The
separation part is the **specification of the family**, `Specs.Separates`
(`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: separation`), read on that
configuration (`SeparatedAt`) and not restated. -/
def Separated {n m : ℕ} (col : Fin n → Fin m) (Shape : Set (Set P))
    (c : ℕ → Config n) : Prop :=
  ∃ T, (∀ t ≥ T, c t = c T) ∧ SeparatedAt col Shape (c T)

/-- The specification of the family, read on a run: the colour classes are
separated at some round of the run. -/
theorem separates_iff_exists_separatedAt {n m : ℕ} (col : Fin n → Fin m)
    (Shape : Set (Set P)) (c : ℕ → Config n) :
    Specs.Separates col Shape c ↔ ∃ t, SeparatedAt col Shape (c t) := by
  constructor
  · rintro ⟨T, R, hR, hpair, hmem⟩
    exact ⟨T, ⟨T, R, hR, hpair, hmem⟩⟩
  · rintro ⟨t, ⟨t', R, hR, hpair, hmem⟩⟩
    exact ⟨t, R, hR, hpair, hmem⟩

/-- The goal of the family **is** the specification of the family: the separation
of the colour classes into the regions of the allowed kind. -/
theorem separated_imp_separates {n m : ℕ} {col : Fin n → Fin m} {Shape : Set (Set P)}
    {c : ℕ → Config n} (h : Separated col Shape c) : Specs.Separates col Shape c := by
  obtain ⟨T, _, t', R, hR, hpair, hmem⟩ := h
  exact ⟨T, R, hR, hpair, hmem⟩

/-- In a separated run the colour classes are separated at the round from which
the run is stationary, and at every later round. -/
theorem separated_stationary {n m : ℕ} {col : Fin n → Fin m} {Shape : Set (Set P)}
    {c : ℕ → Config n} (h : Separated col Shape c) :
    ∃ T, (∀ t ≥ T, c t = c T) ∧ ∀ t ≥ T, SeparatedAt col Shape (c t) := by
  obtain ⟨T, hT, hsep⟩ := h
  refine ⟨T, hT, fun t ht => ?_⟩
  rw [hT t ht]
  exact hsep

/-- A separated run is **eventually constant**: from the round at which the
colour classes are separated, the configuration does not change any more. -/
theorem separated_eventuallyConstant {n m : ℕ} {col : Fin n → Fin m}
    {Shape : Set (Set P)} {c : ℕ → Config n} (h : Separated col Shape c) :
    ∃ T, ∀ t ≥ T, c t = c T := by
  obtain ⟨T, hT, _⟩ := h
  exact ⟨T, hT⟩

/-! ## The goal variants of the family -/

/-- **The goal of the variant `async`**: the colour classes are separated into
**parallel lines**.  This is the separation into parallel lines of
[Flocchini2025Separation], under the asynchronous scheduler and an agreement on
one axis; the direction of the lines is the one the algorithm chooses. -/
def GoalAsync (col : Fin n → Fin m) (c : ℕ → Config n) : Prop :=
  ∃ a : Fin 2 → ℝ, a ≠ 0 ∧ Separated col (ParallelLines a) c

/-- The **present colours** of a colouring: the colours that some robot carries. -/
def PresentColours (col : Fin n → Fin m) : Finset (Fin m) :=
  Finset.univ.image col

/-- An **index of the present colours**: a map that sends the `k` present colours
**bijectively** onto `1, ..., k` -- injective on them, with image `{1, ..., k}`.
It numbers the semicircles `s_1, ..., s_k` of [Pyati2026Separation],
Definition 1. -/
def IsColourIndex (col : Fin n → Fin m) (idx : Fin m → ℕ) : Prop :=
  Set.InjOn idx (PresentColours col : Set (Fin m)) ∧
    (PresentColours col).image idx = Finset.Icc 1 (PresentColours col).card

/-- The **separated configuration** of [Pyati2026Separation], Definition 1 (p.4),
read on one configuration: "`k` concentric semicircles whose diameter is
perpendicular to the `y`-axis.  The radius of the semicircle `s_i` is
`rad_i = i·rad`."  There are a centre `o`, a unit `rad > 0`, a side `up` of the
diameter and an index `idx` of the present colours onto `1, ..., k`, and every
robot lies on the closed half-circle of radius `idx (col i) · rad`.  The
semicircles of two present colours are disjoint because their radii differ
(`semicirclesAt_imp_separatedAt`). -/
def SemicirclesAt (col : Fin n → Fin m) (cfg : Config n) : Prop :=
  ∃ (o : P) (rad : ℝ) (up : Bool) (idx : Fin m → ℕ), 0 < rad ∧ IsColourIndex col idx ∧
    ∀ i, cfg i ∈ HalfCircle o up ((idx (col i) : ℝ) * rad)

/-- **The goal of the variant `opaque`**: the colour classes are separated into
**concentric semicircles** of radii `rad, 2·rad, ..., k·rad`.  This is the
separated configuration of [Pyati2026Separation], Definition 1 (p.4): from some
round `T` on the robots do not move any more, and in the configuration of the
round `T` the robots of the `i`-th present colour lie on the semicircle `s_i` of
radius `i·rad` (audit #314, O3).  The collision-freedom of
[Pyati2026Separation], Theorem 1, is **not** part of the goal (NOT FORMALISED). -/
def GoalOpaque (col : Fin n → Fin m) (c : ℕ → Config n) : Prop :=
  ∃ T, (∀ t ≥ T, c t = c T) ∧ SemicirclesAt col (c T)

/-- The radius index of a colour, extended to the absent colours: the index of a
present colour, and `k + 1 + j` for an absent colour `j`, so that the absent
colours get radii of their own, larger than those of the present ones. -/
def extendIndex (col : Fin n → Fin m) (idx : Fin m → ℕ) (j : Fin m) : ℕ :=
  if j ∈ PresentColours col then idx j else (PresentColours col).card + 1 + j.val

/-- **The separated configuration of the variant `opaque` is a separation** in the
sense of the specification of the family: the colour classes stand on pairwise
disjoint concentric half-circles. -/
theorem semicirclesAt_imp_separatedAt {col : Fin n → Fin m} {cfg : Config n}
    (h : SemicirclesAt col cfg) :
    ∃ (o : P) (up : Bool), SeparatedAt col (ConcentricHalfCircles o up) cfg := by
  obtain ⟨o, rad, up, idx, hrad, ⟨hinj, himg⟩, hmem⟩ := h
  have hIcc : ∀ j, j ∈ PresentColours col → idx j ∈ Finset.Icc 1 (PresentColours col).card :=
    fun j hj => by
      rw [← himg]
      exact Finset.mem_image_of_mem idx hj
  refine ⟨o, up, ?_⟩
  show Specs.Separates col (ConcentricHalfCircles o up) (fun _ => cfg)
  refine ⟨0, fun j => HalfCircle o up ((extendIndex col idx j : ℝ) * rad), ?_, ?_, ?_⟩
  · intro j
    refine ⟨(extendIndex col idx j : ℝ) * rad, ?_, rfl⟩
    have hr : 1 ≤ extendIndex col idx j := by
      by_cases hj : j ∈ PresentColours col
      · simp only [extendIndex, hj, ↓reduceIte]
        exact (Finset.mem_Icc.mp (hIcc j hj)).1
      · simp only [extendIndex, hj, ↓reduceIte]
        omega
    have hr' : (1 : ℝ) ≤ (extendIndex col idx j : ℝ) := by exact_mod_cast hr
    exact mul_pos (by linarith) hrad
  · intro j j' hne
    apply halfCircles_disjoint
    intro heq
    have hreal : (extendIndex col idx j : ℝ) = (extendIndex col idx j' : ℝ) :=
      mul_right_cancel₀ (ne_of_gt hrad) heq
    have hnat : extendIndex col idx j = extendIndex col idx j' := by exact_mod_cast hreal
    by_cases hj : j ∈ PresentColours col <;> by_cases hj' : j' ∈ PresentColours col
    · simp only [extendIndex, hj, hj', ↓reduceIte] at hnat
      exact hne (hinj (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hj') hnat)
    · simp only [extendIndex, hj, hj', ↓reduceIte] at hnat
      have := (Finset.mem_Icc.mp (hIcc j hj)).2
      omega
    · simp only [extendIndex, hj, hj', ↓reduceIte] at hnat
      have := (Finset.mem_Icc.mp (hIcc j' hj')).2
      omega
    · simp only [extendIndex, hj, hj', ↓reduceIte] at hnat
      exact hne (Fin.ext (by omega))
  · intro i
    have hi : col i ∈ PresentColours col :=
      Finset.mem_image_of_mem col (Finset.mem_univ i)
    have he : extendIndex col idx (col i) = idx (col i) := by
      simp [extendIndex, hi]
    show cfg i ∈ HalfCircle o up ((extendIndex col idx (col i) : ℝ) * rad)
    rw [he]
    exact hmem i

/-- **The goal of the variant `opaque` is the specification of the family**, read
with concentric half-circles: the colour classes are separated, at the round from
which the run is stationary, into pairwise disjoint concentric half-circles. -/
theorem goalOpaque_imp_separates {col : Fin n → Fin m} {c : ℕ → Config n}
    (h : GoalOpaque col c) :
    ∃ (o : P) (up : Bool), Separated col (ConcentricHalfCircles o up) c := by
  obtain ⟨T, hT, hsc⟩ := h
  obtain ⟨o, up, hsep⟩ := semicirclesAt_imp_separatedAt hsc
  exact ⟨o, up, T, hT, hsep⟩

/-- An **instance** of the separation problem: the colour of every robot, and the
configuration the robots start in.  The colours are **given**: they are part of
the instance, and the algorithm does not choose them. -/
structure Instance (n m : ℕ) where
  /-- the colour of every robot: fixed, visible to the others, not to the robot itself -/
  col : Fin n → Fin m
  /-- the configuration the robots start in -/
  start : Config n

/-- The goal of an **instance** of the family, for the variant `async`: the run
starts at the configuration of the instance and separates the colour classes into
parallel lines. -/
def Instance.goalAsync (inst : Instance n m) (c : ℕ → Config n) : Prop :=
  c 0 = inst.start ∧ GoalAsync inst.col c

/-- The goal of an **instance** of the family, for the variant `opaque`: the run
starts at the configuration of the instance and separates the colour classes into
concentric semicircles of radii `i·rad`. -/
def Instance.goalOpaque (inst : Instance n m) (c : ℕ → Config n) : Prop :=
  c 0 = inst.start ∧ GoalOpaque inst.col c

/-! ## The goals on an execution of the Look–Compute–Move engine -/

/-- The **positions** of the entities of an execution of the Look–Compute–Move
engine: the run that the goals of the family are about. -/
def ExecutionPositions {ι : Type*} {sys : Common.System ι} {S : Type*}
    {alg : Common.Algorithm sys S} (e : Common.Execution sys alg) : ℕ → ι → sys.Pos :=
  fun t i => (e.conf t i).1.1

/-- The goal of the variant `async`, read on an execution of the Look–Compute–Move
engine whose positions are points of the plane.  The hypothesis `hpos` says that the
positions of the system are points of the plane; for the plane's own system
(`Plane.planeSystem`, in `Plane/LCM.lean`) it holds by definition, and the goal
layer does not depend on that file. -/
def ExecGoalAsync {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    {alg : Common.Algorithm sys S} (e : Common.Execution sys alg)
    (col : Fin n → Fin m) (hpos : sys.Pos = P) : Prop :=
  GoalAsync col (fun t i => Eq.mpr hpos.symm ((e.conf t i).1.1))

/-- The goal of the variant `opaque`, read on an execution of the Look–Compute–Move
engine whose positions are points of the plane. -/
def ExecGoalOpaque {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    {alg : Common.Algorithm sys S} (e : Common.Execution sys alg)
    (col : Fin n → Fin m) (hpos : sys.Pos = P) : Prop :=
  GoalOpaque col (fun t i => Eq.mpr hpos.symm ((e.conf t i).1.1))

/-! ## The measures -/

/-- The **separation time**: the first round at which the colour classes are
separated.  This is the survey's measure `time` for this family ("rounds (FSYNC,
SSYNC) or epochs (ASYNC) until the task is done"), counted in **rounds**; it is
the time of first success of `Common/Goals.lean`.  Both sources count **epochs**,
[Pyati2026Separation] under SSYNC too (p.4): the `O(n)` of its Theorem 1 is `O(n)`
epochs, and `O(n)` rounds is **not** what it proves.  The **epoch** measure, for
SSYNC and ASYNC, is PENDING, in `MobilityMatters/Common/Goals.lean`, next to
`FirstTime` and `StopTime` (audit #314, O2). -/
noncomputable abbrev SeparationTime {n m : ℕ} (col : Fin n → Fin m) (Shape : Set (Set P))
    (c : ℕ → Config n) (h : ∃ t, SeparatedAt col Shape (c t)) : ℕ :=
  Measures.firstTime (P := SeparatedAt col Shape) (c := c) h

/-- In the round of the separation time the colour classes are separated. -/
theorem separationTime_spec {n m : ℕ} {col : Fin n → Fin m} {Shape : Set (Set P)}
    {c : ℕ → Config n} {h : ∃ t, SeparatedAt col Shape (c t)} :
    SeparatedAt col Shape (c (SeparationTime col Shape c h)) :=
  Measures.firstTime_spec (P := SeparatedAt col Shape) (c := c) (h := h)

/-- The separation time is the least round at which the colour classes are
separated. -/
theorem separationTime_min {n m : ℕ} {col : Fin n → Fin m} {Shape : Set (Set P)}
    {c : ℕ → Config n} {h : ∃ t, SeparatedAt col Shape (c t)} {t : ℕ}
    (ht : SeparatedAt col Shape (c t)) : SeparationTime col Shape c h ≤ t :=
  Measures.firstTime_le (P := SeparatedAt col Shape) (c := c) (h := h) ht

/-- The **colour classes** of an instance: the number `m` of colours the robots
carry, the general count `Common.Memory.colours` of the shared layer read on the
type `Fin m`.  The colours are **input** (`Instance.col`), given and not chosen.

This is **not** the survey's measure `colours` of the family, which is "colours of
the light per robot (0 for oblivious robots)": the robots carry no light, so that
measure is `0` in every row of the family (audit #314, D2). -/
def ColourClasses (m : ℕ) : ℕ := Common.colours (L := Fin m)

/-- **Deprecated**: the measure is now called `ColourClasses`; it counts the
colour classes of the *input*, and not the colours of a light. -/
@[deprecated ColourClasses (since := "2026-10-22")]
abbrev Colours := ColourClasses

/-- The colour classes of the family are the number of colours. -/
theorem colours_eq (m : ℕ) : ColourClasses m = m := Common.colours_fin m

/-! ## The unconscious robots -/

/-- The **unconscious** condition: the view a robot takes never depends on its own
colour.  The colour of a robot is visible to the other robots and not to the
robot itself ([Flocchini2025Separation], abstract p.183: each robot has a colour
"from a finite set, visible by the other robots, but not by itself"). -/
def Unconscious {ι : Type*} {sys : Common.System ι} : Prop :=
  ∀ (adv : sys.Adv) (c c' : ι → sys.Pos × sys.Light) (i : ι),
    (∀ j, (c j).1 = (c' j).1) →
    (∀ j, j ≠ i → (c j).2 = (c' j).2) →
    sys.look adv c i = sys.look adv c' i

/-- The **external light** model of the plane -- the robot reads the lights of the
others and not its own -- is the **unconscious** model of the family: the view of
a robot does not depend on its own colour.  This is why the family's statement
fixes the `memory` axis at `fcom` (`Plane.FCOM`), the value the survey's data
does not record. -/
theorem unconscious_of_fcom {ι : Type*} {sys : Common.System ι}
    (h : Common.LightConstraint .others sys) : Unconscious (sys := sys) := by
  intro adv c c' i hpos hlight
  refine h adv c c' i hpos ?_
  intro j hj
  exact hlight j (Ne.symm hj)

/-! ## The defaults of the family -/

/-- The **level-0 value** of every axis of the model `mobile-robots-in-the-plane`:
the value that assumes nothing (`data/models/mobile-robots-in-the-plane.json`,
`axes`), in the order the survey records the axes (`axis_order`).  These are the
values the axes that a variant of the family does not record take. -/
def planeDefaults : Assumptions :=
  [("body", "fat"), ("visibility", "limited"), ("opacity", "opaque"),
    ("faults", "byzantine"), ("scheduler", "async"), ("memory", "oblivious"),
    ("frames", "none"), ("movement", "non-rigid"), ("multiplicity", "none"),
    ("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **axes** of the model `mobile-robots-in-the-plane`: the names of the axes
of `planeDefaults`. -/
def planeAxes : List String := planeDefaults.map Prod.fst

/-- The **assumptions** of the variant `async`: the ones the survey records for
it, completed by the level-0 value of every axis it does not record. -/
def asyncAssumptions : Assumptions :=
  [("body", "point"), ("visibility", "unlimited"), ("opacity", "transparent"),
    ("faults", "none"), ("scheduler", "async"), ("memory", "oblivious"),
    ("frames", "one-axis"), ("movement", "non-rigid"), ("multiplicity", "none"),
    ("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **assumptions** of the variant `opaque`: the ones the survey records for
it, completed by the level-0 value of every axis it does not record. -/
def opaqueAssumptions : Assumptions :=
  [("body", "point"), ("visibility", "unlimited"), ("opacity", "opaque"),
    ("faults", "none"), ("scheduler", "ssync"), ("memory", "oblivious"),
    ("frames", "one-axis"), ("movement", "non-rigid"), ("multiplicity", "none"),
    ("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **standard variant** of the family: `async`, the one the survey marks
`standard` (`data/problems/separation.json`). -/
def standardVariant : String := "async"

/-- The **default assumptions** of the family: the assumptions of the standard
variant, completed by the level-0 value of every axis the standard variant does
not record. -/
def standardAssumptions : Assumptions := asyncAssumptions

/-- The **axes the family ignores**: none.  The survey's data records no ignored
axis for this family (`data/problems/separation.json`, `ignore_axes` is the empty
list): the axes a variant does not fix take the level-0 value of the axis, and
those values are `planeDefaults` above. -/
def ignoredAxes : List String := []

/-- The assumptions that the **statement of the family** fixes, and that the
survey's data does not record: the robots read the colours of the **others** and
not their own -- the *unconscious* condition, which is the external light of the
plane, `Plane.FCOM`.  The colours are also **fixed**: a robot never changes its
own colour. -/
def fixedAssumptions : Assumptions := [("memory", "fcom")]

/-- Every axis of the model has a value in a list of assumptions whose axes are
the axes of the model: the value is the one the list gives to that axis. -/
theorem exists_value_of_same_axes {l : Assumptions} (hkeys : l.map Prod.fst = planeAxes)
    {a : String} (ha : a ∈ planeAxes) : ∃ v, (a, v) ∈ l := by
  obtain ⟨p, hp, hpa⟩ := List.mem_map.mp (hkeys ▸ ha)
  rcases p with ⟨k, v⟩
  have hka : k = a := hpa
  subst k
  exact ⟨v, hp⟩

/-- **Every axis of the model has a value** in the assumptions of the variant
`async`: the ones the survey records keep their value, and the others take the
level-0 value of the axis. -/
theorem asyncAssumptions_has_every_axis :
    ∀ a ∈ planeAxes, ∃ v, (a, v) ∈ asyncAssumptions := by
  intro a ha
  exact exists_value_of_same_axes (l := asyncAssumptions) (by rfl) ha

/-- **Every axis of the model has a value** in the assumptions of the variant
`opaque`. -/
theorem opaqueAssumptions_has_every_axis :
    ∀ a ∈ planeAxes, ∃ v, (a, v) ∈ opaqueAssumptions := by
  intro a ha
  exact exists_value_of_same_axes (l := opaqueAssumptions) (by rfl) ha

/-- The default assumptions of the family record nothing on the axes the family
ignores: those are fixed by the family's statement, not by the variant. -/
theorem standardAssumptions_no_ignored_axis :
    ∀ p ∈ standardAssumptions, p.1 ∉ ignoredAxes := by
  simp [standardAssumptions, ignoredAxes, asyncAssumptions]

/-- The axes the family ignores are not among the axes of the model: the family
ignores no axis at all. -/
theorem ignoredAxes_no_axis : ∀ a ∈ ignoredAxes, a ∉ planeAxes := by
  simp [ignoredAxes, planeAxes, planeDefaults]

/-! ## The trivial instances -/

/-- The colours of the trivial instance: the first robot is red and the second is
blue. -/
def twoColours : Fin 2 → Fin 2 := fun i => i

/-- The configuration of the trivial instance of the variant `async`: the two
robots stand one unit apart on the `y`-axis, so that each of them stands on one
of two parallel lines. -/
def twoLines : Config 2 := fun i => if i.val = 0 then !₂[0, 0] else !₂[0, 1]

/-- The regions of the trivial instance of the variant `async`: the two
horizontal lines at the heights `0` and `1`. -/
def twoLineRegions : Fin 2 → Set P := fun j => Line northNormal (j.val : ℝ)

/-- The two horizontal lines of the trivial instance are **disjoint**: they are
two distinct lines of the same family of parallel lines. -/
theorem twoLineRegions_disjoint {j j' : Fin 2} (hne : j ≠ j') :
    Disjoint (twoLineRegions j) (twoLineRegions j') := by
  refine Set.disjoint_left.mpr fun q hq1 hq2 => ?_
  have hne' : j.val ≠ j'.val := fun h => hne (Fin.ext h)
  simp only [twoLineRegions, Line, Set.mem_ofPred_eq] at hq1 hq2
  simp [northNormal] at hq1 hq2
  have hcast : (j.val : ℝ) = (j'.val : ℝ) := hq1.symm.trans hq2
  exact absurd (Nat.cast_injective hcast) hne'

/-- The configuration of the trivial instance of the variant `opaque`: the two
robots stand on two concentric semicircles -- the first one at distance `1` from
the origin, the second one at distance `2`. -/
def twoArcs : Config 2 := fun i => if i.val = 0 then !₂[1, 0] else !₂[0, -2]

/-- The regions of the trivial instance of the variant `opaque`: the two
semicircles of radius `1` and `2` centred at the origin. -/
def twoArcRegions : Fin 2 → Set P :=
  fun j => Semicircle (!₂[0, 0]) (j.val + 1 : ℝ)

/-- The two semicircles of the trivial instance are **disjoint**: they are two
concentric semicircles of different radii. -/
theorem twoArcRegions_disjoint {j j' : Fin 2} (hne : j ≠ j') :
    Disjoint (twoArcRegions j) (twoArcRegions j') := by
  refine Set.disjoint_left.mpr fun q hq1 hq2 => ?_
  have hne' : j.val ≠ j'.val := fun h => hne (Fin.ext h)
  have hd1 : dist q (!₂[0, 0]) = (j.val : ℝ) + 1 := hq1.1
  have hd2 : dist q (!₂[0, 0]) = (j'.val : ℝ) + 1 := hq2.1
  have hcast : (j.val : ℝ) + 1 = (j'.val : ℝ) + 1 := hd1.symm.trans hd2
  have hcast' : (j.val : ℝ) = (j'.val : ℝ) := by
    have h := congrArg (fun x : ℝ => x - 1) hcast
    simpa using h
  exact absurd (Nat.cast_injective hcast') hne'

/-- The two robots of the trivial instance stand at the same point: they are never
separated, whatever the shape of the regions is. -/
def togetherRun : ℕ → Config 2 := fun _ _ => !₂[0, 0]

/-- The distance between the origin and the point one unit to the east. -/
theorem dist_origin_eastOne : dist (!₂[0, 0] : P) (!₂[1, 0] : P) = 1 := by
  have h2 : dist (!₂[0, 0] : P) (!₂[1, 0] : P) ^ 2 = (1 : ℝ) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    norm_num
  have h0 : 0 ≤ dist (!₂[0, 0] : P) (!₂[1, 0] : P) := dist_nonneg
  nlinarith [sq_nonneg (dist (!₂[0, 0] : P) (!₂[1, 0] : P) - 1)]

/-- The distance between the origin and the point two units to the south. -/
theorem dist_origin_southTwo : dist (!₂[0, 0] : P) (!₂[0, -2] : P) = 2 := by
  have h2 : dist (!₂[0, 0] : P) (!₂[0, -2] : P) ^ 2 = (2 : ℝ) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    norm_num
  have h0 : 0 ≤ dist (!₂[0, 0] : P) (!₂[0, -2] : P) := dist_nonneg
  nlinarith [sq_nonneg (dist (!₂[0, 0] : P) (!₂[0, -2] : P) - 2)]

/-- The point one unit to the east of the origin lies on the semicircle of radius
`1` centred at the origin. -/
theorem mem_semicircle_east : (!₂[1, 0] : P) ∈ Semicircle (!₂[0, 0]) 1 := by
  refine ⟨by rw [dist_comm]; exact dist_origin_eastOne, ?_⟩
  simp

/-- The point two units to the south of the origin lies on the semicircle of
radius `2` centred at the origin. -/
theorem mem_semicircle_south : (!₂[0, -2] : P) ∈ Semicircle (!₂[0, 0]) 2 := by
  refine ⟨by rw [dist_comm]; exact dist_origin_southTwo, ?_⟩
  simp

/-! ## Sanity: the goals can be met, and they are not met by every run -/

/-- The two robots of the trivial instance are separated into two distinct
parallel lines: the first one stands on the horizontal line at height `0`, the
second one on the horizontal line at height `1`. -/
theorem separates_twoLines :
    Specs.Separates twoColours (ParallelLines northNormal) (Goals.constRun twoLines) := by
  refine ⟨0, twoLineRegions, ?_, ?_, ?_⟩
  · -- the regions are lines of the family of the parallel lines
    intro j
    exact ⟨j.val, rfl⟩
  · -- the two regions are disjoint
    intro j j' hne
    exact twoLineRegions_disjoint hne
  · -- each robot stands on the line of its colour
    intro i
    refine Fin.cases ?_ ?_ i
    · have hmem : (!₂[0, 0] : P) ∈ Line northNormal 0 := by
        simp [Line, northNormal]
      simpa [twoLineRegions, twoColours, twoLines, Goals.constRun] using hmem
    · have hmem : (!₂[0, 1] : P) ∈ Line northNormal 1 := by
        simp [Line, northNormal]
      simpa [twoLineRegions, twoColours, twoLines, Goals.constRun] using hmem

/-- **The goal of the variant `async` is satisfiable**: the two robots of the
trivial instance stand on two distinct parallel lines, one per colour, and stay
there. -/
theorem goalAsync_twoLines : GoalAsync twoColours (Goals.constRun twoLines) := by
  refine ⟨northNormal, ?_, ?_⟩
  · -- the normal is not the zero vector
    intro h
    have h1 := congrFun h 1
    simp [northNormal] at h1
  · refine ⟨0, ?_, ?_⟩
    · -- the configuration does not change from round `0` on
      intro t _
      rfl
    · -- the colour classes are separated at the stationarity round `0`
      exact separates_twoLines

/-- The two robots of the trivial instance are separated into two distinct
concentric semicircles: the first one on the semicircle of radius `1`, the second
one on the semicircle of radius `2`, both centred at the origin. -/
theorem separates_twoArcs :
    Specs.Separates twoColours (ConcentricSemicircles (!₂[0, 0]))
      (Goals.constRun twoArcs) := by
  refine ⟨0, twoArcRegions, ?_, ?_, ?_⟩
  · -- the regions are semicircles of the family of the concentric semicircles
    intro j
    refine ⟨(j.val : ℝ) + 1, ?_⟩
    refine ⟨?_, rfl⟩
    · -- the radius is positive
      have h0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      linarith
  · -- the two regions are disjoint
    intro j j' hne
    exact twoArcRegions_disjoint hne
  · -- each robot stands on the semicircle of its colour
    intro i
    refine Fin.cases ?_ ?_ i
    · have hmem : (!₂[1, 0] : P) ∈ Semicircle (!₂[0, 0]) 1 := mem_semicircle_east
      simpa [twoArcRegions, twoColours, twoArcs, Goals.constRun] using hmem
    · have hmem : (!₂[0, -2] : P) ∈ Semicircle (!₂[0, 0]) 2 := mem_semicircle_south
      simpa [twoArcRegions, twoColours, twoArcs, Goals.constRun, one_add_one_eq_two] using hmem

/-- **The goal of the variant `opaque` is satisfiable**: the two robots of the
trivial instance stand on two distinct concentric semicircles, one per colour, and
stay there. -/
theorem goalOpaque_twoArcs : GoalOpaque twoColours (Goals.constRun twoArcs) := by
  refine ⟨0, ?_, !₂[0, 0], 1, false, fun j => j.val + 1, one_pos, ⟨?_, ?_⟩, ?_⟩
  · -- the configuration does not change from round `0` on
    intro t _
    rfl
  · -- the index `j ↦ j + 1` is injective
    intro a _ b _ h
    have h' : a.val + 1 = b.val + 1 := h
    exact Fin.ext (by omega)
  · -- and sends the two present colours onto `{1, 2}`
    decide
  · -- each robot stands on the semicircle of its colour, of radius `1` or `2`
    intro i
    rw [halfCircle_false]
    refine Fin.cases ?_ ?_ i
    · simpa [twoColours, twoArcs, Goals.constRun] using mem_semicircle_east
    · simpa [twoColours, twoArcs, Goals.constRun, one_add_one_eq_two] using mem_semicircle_south

/-- **The goal of the variant `async` is not met by every run**: two robots of
different colours that stand at the same point are never separated, because the
two regions would have to be disjoint and would both contain that point. -/
theorem not_goalAsync_together : ¬ GoalAsync twoColours togetherRun := by
  rintro ⟨a, ha, T, hT, T', R, hR, hpair, hmem⟩
  have hp0 : (!₂[0, 0] : P) ∈ R (twoColours 0) := hmem 0
  have hp1 : (!₂[0, 0] : P) ∈ R (twoColours 1) := hmem 1
  have hd : Disjoint (R (twoColours 0)) (R (twoColours 1)) := hpair (by decide)
  exact (Set.disjoint_left.mp hd) hp0 hp1

/-- **The goal of the variant `opaque` is not met by every run**: the same two
robots, at the same point, would lie on two semicircles of the same radius, while
the index of the two present colours is injective. -/
theorem not_goalOpaque_together : ¬ GoalOpaque twoColours togetherRun := by
  rintro ⟨T, _, o, rad, up, idx, hrad, ⟨hinj, _⟩, hmem⟩
  have h0 : dist (!₂[0, 0] : P) o = (idx (twoColours 0) : ℝ) * rad := (hmem 0).1
  have h1 : dist (!₂[0, 0] : P) o = (idx (twoColours 1) : ℝ) * rad := (hmem 1).1
  have hreal : (idx (twoColours 0) : ℝ) = (idx (twoColours 1) : ℝ) :=
    mul_right_cancel₀ (ne_of_gt hrad) (h0.symm.trans h1)
  have hnat : idx (twoColours 0) = idx (twoColours 1) := by exact_mod_cast hreal
  have hm : ∀ i : Fin 2, twoColours i ∈ (PresentColours twoColours : Set (Fin 2)) :=
    fun i => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hne : twoColours 0 ≠ twoColours 1 := by decide
  exact hne (hinj (hm 0) (hm 1) hnat)

/-- **The goal of the variant `async` is not true of every run.** -/
theorem goalAsync_not_trivial : ¬ (∀ c : ℕ → Config 2, GoalAsync twoColours c) :=
  fun h => not_goalAsync_together (h togetherRun)

/-- **The goal of the variant `opaque` is not true of every run.** -/
theorem goalOpaque_not_trivial : ¬ (∀ c : ℕ → Config 2, GoalOpaque twoColours c) :=
  fun h => not_goalOpaque_together (h togetherRun)

end MobilityMatters.Survey.Separation
