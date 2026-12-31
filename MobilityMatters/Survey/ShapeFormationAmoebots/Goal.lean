module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Round
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Matter.Amoebots
public import MobilityMatters.Matter.LCM
public import MobilityMatters.Specs.Matter
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/ShapeFormationAmoebots/Models.lean`.
-/

/-!
# Shape formation in programmable matter: the goal of the family, its measures and its defaults

The survey's family `shape-formation-amoebots`
(`data/problems/shape-formation-amoebots.json`) is the family of **programmable
matter** that must rearrange itself into a **target shape**.  The **particles**
are the anonymous, **silent** entities of the amoebot model
([Derakhshandeh2014Amoebot], §2): each of them occupies one **node** of the
**triangular lattice** (**contracted**) or two neighbouring nodes (**expanded**),
and it moves by an **expansion** into an empty neighbour followed by a
**contraction** into one of its two nodes.

The survey's statement of the family is:

> From a connected initial **configuration** (the set of nodes occupied by
> particles) of $n$ particles, the particles must reach a configuration forming a
> given **target shape** (at a scale depending on $n$).  **Time** is in rounds;
> **moves** counts expansions and contractions.

The specification of the family is already written down in the repository:
`MobilityMatters.Specs.FormsShape` (`MobilityMatters/Specs/Matter.lean`, tagged
`-- problem: shape-formation-amoebots`), "the particles (or tiles) form the target
shape `F`, up to translation, and stay".  The goals below are built on that
predicate, not on a second copy of it.

## The model

An **instance** of the family is the configuration the `n` particles start in and
the **target shape** they must form; a **run** is the sequence
`c : ℕ → Set Node` of the sets of nodes the particles occupy, one per round.

The particles of the amoebot model are **anonymous** (one program for all of
them), **silent** (they carry no light: `Matter.amoebaSystem` has
`Light := Unit`), of **constant memory** ([Derakhshandeh2015Leader], §2: a
particle is a finite-state machine that reads and writes one flag per incident
edge), and they act only with their **neighbours**.  Their **orientation** -- the
**port** labelling of the six directions around a particle -- is the *orientation*
axis of the model; the **scheduler** -- which particle is activated next, and
whether the activation is atomic -- is the *scheduler* axis; the **shape** of the
initial configuration (whether it encloses a hole) is the *shape* axis; and
whether the configuration may **disconnect** during the run is the *connectivity*
axis.

The **time** of the family is counted in **rounds**: "a round is a span of time in
which each particle is activated at least once" ([DiLuna2020Shape], §2, "Measuring
movements and rounds").  The engine of `MobilityMatters.Common.Round` is
round-based, but its rounds are atomic and its schedules are the ones of
`MobilityMatters.Common.Schedule`; the relation between an asynchronous schedule
and the rounds it induces is **PENDING** (the model layer).

The **moves** of the family are the **expansions and contractions** the
particles perform ([DiLuna2020Shape], §2: "the total number of contraction and
expansion operations that all the particles collectively perform through the
entire execution").

## The goals

The family has one goal in three readings; the readings differ in how much they
demand, and they are ordered.

| goal | the survey's words | the Lean definition | the variants that use it |
|---|---|---|---|
| shape formation | "the particles must reach a configuration forming a given **target shape**" | `Goal` (the specification `Specs.FormsShape`, tagged `-- problem: shape-formation-amoebots`) | `deterministic`, and the instance goal of `universal` |
| universal shape formation | "**Any shape** made of a constant number of triangles" ([Derakhshandeh2016Universal]) | `GoalEveryShape` | `universal` |
| line formation | "The target shape is a **line**" ([Navarra2023Line], Definition 2) | `GoalLine` | `silbot-chirality`, `silbot-line` |
| line formation, any axis | "all the particles are contracted, connected and **aligned**" ([Navarra2023Line], Definition 2, p. 4: aligned on any of the three axes) | `GoalAxisLine` on the occupied nodes (`axisLine n a` for the three axes `a`; hub task 316, L1); on an execution `ExecGoalAxisLine`, which also states that every particle is **contracted** from the formation on (L1-c) | `silbot-line`, once the per-variant goal of the generator is applied (until then its model reads the family goal) |

Two remarks on the shape of the goal.

* The **target shape is scaled**: "the final configuration will be an appropriate
  scaled-up copy of `SF` depending on `n`" ([DiLuna2020Shape], Abstract).  The
  scale is therefore not a freedom of the goal: it is fixed by the instance, and
  the instance carries the *scaled* target (`Instance.target`, of `n` nodes).
* The specification records that the **configuration** is kept (`S t = S T` from
  some round on), which is the survey's formulation; the papers ask in addition
  that "no particle ever contracts or expands after that stage"
  ([DiLuna2020Shape], §2).  The second, stronger condition is about the
  particles and not about the set of occupied nodes, so it is the business of the
  model layer, which sees the particles and not only their configuration.

The variant `deterministic` has no reading of its own: its goal is the goal of
the family.  What the variant adds is the **obstruction** of
[DiLuna2020Shape], Theorem 1: a configuration that is **unbreakably
$k$-symmetric** -- symmetric under a turn of a half or a third of a circle about
a point that is not a node -- can only reach configurations with the same
symmetry, so a line of three is never formed from a small triangle.  This is a
**precondition** of the results of the variant (the start is not symmetric), not
a change of the goal.

## The variants, their assumptions, and their Lean components

The second column is what the survey's data records for the variant
(`data/problems/shape-formation-amoebots.json`); the axes the variant does not
mention take the value of the **defaults** below.  The last column gives, for
every axis, the Lean component that realises the value: an existing definition
of `Common`, `Matter` or `Specs`, or PENDING with the layer file it will come
from.

| variant | assumptions (JSON) | Lean component or PENDING (with the layer file) |
|---|---|---|
| `deterministic` (the **standard** variant) | memory = constant; scheduler = strong; shape = simply-connected | goal `Goal`; memory → `Matter.ConstantMemoryRule`; scheduler → `Matter.StrongScheduler`; shape → `Matter.SimplyConnectedShape`; the axes the variant leaves out: orientation → `Matter.NoOrientation`; algorithm → `Matter.DeterministicRule`; connectivity → `Matter.StaysConnected`; measures `FormationTime`, `Moves`; the **round index** of an asynchronous schedule → **PENDING** `MobilityMatters/Common/Goals.lean`; the **assembler** of the matter model → **PENDING** `MobilityMatters/Assemble/Matter.lean`; the **model** → **PENDING** `MobilityMatters/Survey/ShapeFormationAmoebots/Deterministic.lean` |
| `universal` | memory = constant; scheduler = sequential; orientation = chirality; algorithm = randomized; shape = simply-connected | goal `GoalEveryShape`; memory → `Matter.ConstantMemoryRule`; scheduler → `Matter.SequentialScheduler`; orientation → `Matter.CommonChirality`; algorithm → `Matter.RandomizedRule`; shape → `Matter.SimplyConnectedShape`; the axis the variant leaves out: connectivity → `Matter.StaysConnected`; the **randomized engine** (the coins of the particles and the probability semantics of the guarantees) → **PENDING** `MobilityMatters/Common/Round.lean`; the **model** → **PENDING** `MobilityMatters/Survey/ShapeFormationAmoebots/Universal.lean` |
| `silbot-chirality` | memory = oblivious; scheduler = weak; orientation = chirality; connectivity = may-disconnect | goal `GoalLine`; memory → `Matter.ObliviousRule`; scheduler → `Matter.WeakScheduler`; orientation → `Matter.CommonChirality`; connectivity → `Matter.ConnectedAtEnds`; the axes the variant leaves out: algorithm → `Matter.DeterministicRule`; shape → `Matter.ConnectedShape`; the **2-hop view** of SILBOT (the amoeba system's view is one hop) → **PENDING** `MobilityMatters/Matter/LCM.lean`; the **non-atomic actions** of the weak scheduler → **PENDING** `MobilityMatters/Common/Round.lean`; the **model** → **PENDING** `MobilityMatters/Survey/ShapeFormationAmoebots/SilbotChirality.lean` |
| `silbot-line` | memory = oblivious; scheduler = weak; orientation = full; connectivity = may-disconnect | goal `GoalLine`; memory → `Matter.ObliviousRule`; scheduler → `Matter.WeakScheduler`; orientation → `Matter.FullOrientation`; connectivity → `Matter.ConnectedAtEnds`; the axes the variant leaves out: algorithm → `Matter.DeterministicRule`; shape → `Matter.ConnectedShape`; the **2-hop view** of SILBOT → **PENDING** `MobilityMatters/Matter/LCM.lean`; the **non-atomic actions** of the weak scheduler → **PENDING** `MobilityMatters/Common/Round.lean`; the **model** → **PENDING** `MobilityMatters/Survey/ShapeFormationAmoebots/SilbotLine.lean` |

The JSON records only the axes that a variant fixes; the ones in brackets are
the level-0 values of the axes of the model *programmable matter*
(`data/models/programmable-matter.json`): `orientation = none`,
`scheduler = weak`, `memory = oblivious`, `algorithm = deterministic`,
`shape = holes` (connected, holes allowed) and `connectivity = connected`.  The
family **ignores no axis**: its `ignore_axes` is empty, so every axis is either
recorded by the variant or fixed by the defaults.

Two of the six axes are **not** modelled by the engine of `Common/Round.lean`,
and are marked **PENDING** above: the **2-hop view** of SILBOT
([DAngelo2020Silent]: the amoeba system's `AmpView` sees the six neighbours of
the head, one hop), and the **non-atomic actions** of the weak scheduler (the
engine's rounds are atomic).

## The measures

* the **time** (the survey's measure `time`): "asynchronous rounds".  It is
  `FormationTime`, the round at which the particles first form the target shape.
* the **moves** (the survey's measure `moves`): "total expansions and
  contractions (work)".  It is `Moves`, the number of moves the particles perform
  in an execution in which they come to a stop.

The framework of `MobilityMatters/Formalization/Framework.lean` has a single
time measure (`Model.time`), and the generator maps both time-like measures of
the survey onto it: the result of [DiLuna2020Shape] records **both** a time and
a number of moves, so it is stated twice, once for each
(`obligation_DiLuna2020Shape_deterministic_0` and
`obligation_DiLuna2020Shape_deterministic_0_moves`).  The model of a variant
must therefore choose the measure it carries in `Model.time`: the variants
whose tight bound is on the **moves** (`deterministic`, `silbot-line`) should
carry `Moves`, and the variant whose tight bound is on the **rounds**
(`universal`) should carry `FormationTime`.

The **colours** measure is not one of the measures of this family, but the
framework has one: the particles of the amoebot model are **silent**
([DAngelo2020Silent]), so they carry no colour at all and the `colours` field of
the model is `0`.

## What is proved here

* the goal of the family **is** the specification `Specs.FormsShape`
  (`goal_iff_specs`), and it implies the temporal goal of `Common/Goals.lean`
  "from some round on the configuration is a translate of the target shape"
  (`goal_imp_eventuallyForever`);
* the readings are ordered: the goal of an instance gives the goal of the family
  (`instanceGoal_imp_goal`), the goal of the variant `universal` gives the goal
  of every one of its instances (`goalEveryShape_imp_goal`), and the goal of the
  SILBOT variants is the goal of the family on a line target
  (`goalLine_iff_goal`);
* the goal on an execution of the amoeba system: `ExecGoal`;
* the measures: the **time** is the first success (`formationTime_spec`,
  `formationTime_le`), and the **moves** are the number of expansions and
  contractions of an execution (`roundMoves`, `movesUpTo`, `Moves`, and
  `movesUpTo_eq_of_stopped`, which says that the moves of an execution that has
  stopped are counted once and for all);
* **sanity**: every goal of the family is met on a trivial instance -- the
  particles that start in the target shape and do not move (`goal_satisfiable`,
  `goalLine_satisfiable`, `goalEveryShape_satisfiable`,
  `instanceGoal_satisfiable`) -- and none of them is met by every run: the
  particles that all stand on one node never form a line of two or more nodes
  (`goal_not_trivial`, `goalLine_not_trivial`, `goalEveryShape_not_trivial`).

The survey's results themselves -- which shapes are formable from which starts
([DiLuna2020Shape], Theorems 1 and 9), the `Θ(√n)` rounds of the randomized
algorithm ([Derakhshandeh2016Universal]), the impossibility of line formation for
silent particles with a common chirality ([Navarra2023Line], Theorem 1) and the
`Θ(n²)` moves of `WRain` ([Navarra2023Line], Theorems 2 and 3) -- are **not**
proved here: they are statements about *algorithms*, and the models of the
variants, with their schedules, their orientations and their views, are built in
the layer above this one
(`MobilityMatters/Survey/ShapeFormationAmoebots/<Variant>.lean`).

[Derakhshandeh2014Amoebot]: https://doi.org/10.1145/2612669.2612712
[Derakhshandeh2015Leader]: https://arxiv.org/abs/1503.07991
[Derakhshandeh2016Universal]: https://doi.org/10.1145/2935764.2935784
[DiLuna2020Shape]: https://arxiv.org/abs/1705.03538
[DAngelo2020Silent]: https://doi.org/10.1109/ACCESS.2020.3038174
[Navarra2023Line]: https://arxiv.org/abs/2307.16731
[Navarra2025Scattering]: https://doi.org/10.1016/j.jpdc.2025.105129
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Matter
open MobilityMatters.Specs

variable {n : ℕ}

noncomputable section

/-! ## The goal of the family -/

/-- **The goal of the family `shape-formation-amoebots`**: the particles reach a
configuration that forms the **target shape** `F` -- up to a translation -- and
keep it.

This is the specification of the family, `MobilityMatters.Specs.FormsShape`
(tagged `-- problem: shape-formation-amoebots`); it is reused, not restated.  A
system of particles *forms* a shape `S` when "the vertices of `G` that are
occupied by particles correspond exactly to the vertices of the drawing that lie
in `S`" ([DiLuna2020Shape], §2, "Shapes"); the specification of the survey asks
for the shape up to a translation.

The arguments are the run `c : ℕ → Set Node` and the target shape `F : Set Node`; there are no further hypotheses. The conclusion is exactly `FormsShape c F`, which unfolds to: there is a round `T` with `IsTranslateOf (c T) F` and `∀ t ≥ T, c t = c T`. -/
-- problem: shape-formation-amoebots
def Goal (c : ℕ → Set Node) (F : Set Node) : Prop :=
  FormsShape c F

/-- The goal of the family **is** the specification of the family: nothing is
restated, the spec predicate is reused. -/
theorem goal_iff_specs {c : ℕ → Set Node} {F : Set Node} : Goal c F ↔ FormsShape c F :=
  Iff.rfl

/-- The goal of the family implies the temporal goal of `Common/Goals.lean`:
from some round on, the configuration is a translate of the target shape.  The
converse does not hold: the specification asks the configuration to be *kept*, and
the temporal goal only asks every later configuration to be a translate of the
target. -/
theorem goal_imp_eventuallyForever {c : ℕ → Set Node} {F : Set Node} (h : Goal c F) :
    EventuallyForever c (fun cfg => IsTranslateOf cfg F) := by
  obtain ⟨T, hT, hstay⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  rw [hstay t ht]
  exact hT

/-! ## The instances -/

/-- An **instance** of shape formation: `n` particles start in the configuration
`start` and must form the **target shape** `target`, which uses all the `n`
particles.

The target shape is given by a constant-size description and scaled up so that it
uses all the particles ([DiLuna2020Shape], Abstract: "The final configuration will
be an appropriate scaled-up copy of `SF` depending on `n`"), which is why the
instance carries the *scaled* target and not a shape together with a scale. -/
structure Instance (n : ℕ) where
  /-- the initial configuration: the set of nodes the particles occupy -/
  start : Set Node
  /-- the target shape -/
  target : Finset Node
  /-- the target shape uses all the `n` particles -/
  uses_all : target.card = n

/-- The **goal of an instance**: the run starts in the configuration of the
instance and forms its target shape.  The condition `c 0 = inst.start` is the
hypothesis that the run *is* the execution of the instance; it is a condition on
the model of the variant, and not on the goal. -/
def Instance.goal (inst : Instance n) (c : ℕ → Set Node) : Prop :=
  c 0 = inst.start ∧ Goal c (inst.target : Set Node)

/-- A **family of runs** of the family: the run of each instance -- a start
configuration and a target shape. -/
abbrev Runs : Type := Set Node → Finset Node → ℕ → Set Node

/-! ## The readings of the goal -/

/-- **The goal of the variant `universal`**: every target shape of `n` nodes is
formed.

The universality of the variant ([Derakhshandeh2016Universal]: "any shape made of
a constant number of triangles" can be formed) is the quantifier over the target
shapes; the run of an instance is the run for its start and its target.  The
restriction of the survey -- the shapes are made of a constant number of
triangles, and the start is *well-initialised* -- is a **precondition** of the
results of the variant, and is read in the model layer, which fixes the
instances the algorithm must solve.

The arguments are the particle number `n : ℕ` and the family of runs `runs : Runs`, where `Runs` is `Set Node → Finset Node → ℕ → Set Node`. The only hypothesis in the conclusion is `target.card = n` for the quantified `start : Set Node` and `target : Finset Node`; the conclusion is `Goal (runs start target) (target : Set Node)`. No restriction to constant-triangle shapes or well-initialised starts occurs in the definition itself. -/
-- problem: shape-formation-amoebots
def GoalEveryShape (n : ℕ) (runs : Runs) : Prop :=
  ∀ start : Set Node, ∀ target : Finset Node, target.card = n →
    Goal (runs start target) (target : Set Node)

/-- The **line** of `n` particles: `n` nodes of the triangular lattice in a row.
This is the target shape of the two SILBOT variants of the family, whose task is
"a configuration where all the particles are contracted, connected and aligned"
([Navarra2023Line], Definition 2). -/
def lineShape (n : ℕ) : Finset Node :=
  (Finset.range n).image (fun k : ℕ => ((k : ℤ), 0))

/-- The nodes of the line of `n` particles. -/
theorem mem_lineShape {n : ℕ} {x : Node} :
    x ∈ lineShape n ↔ ∃ k : ℕ, k < n ∧ ((k : ℤ), 0) = x := by
  rw [lineShape, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, Finset.mem_range.mp hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, Finset.mem_range.mpr hk, rfl⟩

/-- The line of `n` particles has `n` nodes. -/
theorem card_lineShape (n : ℕ) : (lineShape n).card = n := by
  have hinj : Function.Injective (fun k : ℕ => ((k : ℤ), (0 : ℤ))) := by
    intro a b hab
    have h : (a : ℤ) = (b : ℤ) := congrArg Prod.fst hab
    exact Nat.cast_inj.mp h
  have hcard : (lineShape n).card = (Finset.range n).card := by
    rw [lineShape]
    exact Finset.card_image_iff.mpr (Set.injOn_of_injective hinj)
  rw [hcard, Finset.card_range n]

/-- **The goal of the SILBOT variants**: the particles form a **line** of `n`
nodes and keep it.

The target shape of the two SILBOT variants of the family is a line
([Navarra2023Line], Definition 2), so their goal is the goal of the family on a
line target.

The arguments are the run `c : ℕ → Set Node` and the particle number `n : ℕ`; there are no further hypotheses. The conclusion is exactly `Goal c (lineShape n : Set Node)`, hence `FormsShape c (lineShape n : Set Node)`. -/
-- problem: shape-formation-amoebots
def GoalLine (c : ℕ → Set Node) (n : ℕ) : Prop :=
  Goal c (lineShape n : Set Node)

/-- The goal of the SILBOT variants **is** the goal of the family, on the target
shape of those variants. -/
theorem goalLine_iff_goal {c : ℕ → Set Node} {n : ℕ} :
    GoalLine c n ↔ Goal c (lineShape n : Set Node) := Iff.rfl

/-! ## Line formation on any axis (hub task 316, L1)

[Navarra2023Line], Definition 2 (p. 4): "a configuration where all the particles are
contracted, connected and aligned", aligned along any of the three axes of the triangular
lattice (the algorithm WRain ends on the "floor", Definitions 4-5).  The line of `n` nodes
along the axis `a` is `axisLine n a`; the axis `0` is `lineShape n`. -/

/-- The **direction of the axis** `a` of the triangular lattice: the lattice directions
`dirVec 0 = (1, 0)`, `dirVec 1 = (0, 1)` and `dirVec 2 = (-1, 1)` (`Matter/Amoebots.lean`);
the other three directions are their opposites and give the same axes. -/
def axisVec : Fin 3 → Node
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)

/-- The **line of `n` nodes along the axis `a`**: the nodes `k • axisVec a`, `k < n`. -/
def axisLine (n : ℕ) (a : Fin 3) : Finset Node :=
  (Finset.range n).image (fun k : ℕ => ((k : ℤ) * (axisVec a).1, (k : ℤ) * (axisVec a).2))

/-- The line along the axis `0` is the line `lineShape n`. -/
theorem axisLine_zero (n : ℕ) : axisLine n 0 = lineShape n := by
  simp [axisLine, lineShape, axisVec]

/-- The nodes of a line along an axis are distinct. -/
theorem axisLine_injective (a : Fin 3) :
    Function.Injective
      (fun k : ℕ => ((k : ℤ) * (axisVec a).1, (k : ℤ) * (axisVec a).2)) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  fin_cases a <;> simp [axisVec] at h <;> omega

/-- The line of `n` nodes along any axis has `n` nodes. -/
theorem card_axisLine (n : ℕ) (a : Fin 3) : (axisLine n a).card = n := by
  rw [axisLine, Finset.card_image_of_injective _ (axisLine_injective a), Finset.card_range]

/-- **Line formation on some axis, on the occupied nodes** (hub task 316, L1): the
occupied nodes form a line of `n` nodes along **some** axis, up to a translation, and
keep it.  This predicate does **not** say that the particles are contracted: counting
would need the particles to stay on distinct nodes, and no library lemma shows that
under the `weak` scheduler (its rounds are not atomic in the sense of
`runAdmissible_physicallyValid`).  The goal of the variant `silbot-line` is therefore
`ExecGoalAxisLine`, which adds the contraction explicitly ([Navarra2023Line],
Definition 2: "contracted, connected and aligned"; condition L1-c of the coordinator
ruling of 25 Nov 2026).  The paper's termination (no particle moves afterwards) is
read on the occupied set, as for `Goal`; the contraction is in `ExecGoalAxisLine`.

The arguments are the run `c : ℕ → Set Node` and the particle number `n : ℕ`; there are no further hypotheses. The conclusion is `∃ a : Fin 3, Goal c (axisLine n a : Set Node)`: some axis `a`, with the line `axisLine n a` read up to translation and then kept, as in `Goal`. -/
-- problem: shape-formation-amoebots
def GoalAxisLine (c : ℕ → Set Node) (n : ℕ) : Prop :=
  ∃ a : Fin 3, Goal c (axisLine n a : Set Node)

/-- The goal of the SILBOT variants on the horizontal line gives the goal on some axis. -/
theorem goalLine_imp_goalAxisLine {c : ℕ → Set Node} {n : ℕ} (h : GoalLine c n) :
    GoalAxisLine c n :=
  ⟨0, by rw [axisLine_zero]; exact h⟩

/-- The goal of an instance gives the goal of the family: the run of an instance
forms the target shape of the instance. -/
theorem instanceGoal_imp_goal {inst : Instance n} {c : ℕ → Set Node}
    (h : inst.goal c) : Goal c (inst.target : Set Node) := h.2

/-- The goal of the variant `universal` gives the goal of each of its instances:
the run for a start and a target forms that target. -/
theorem goalEveryShape_imp_goal {runs : Runs} (h : GoalEveryShape n runs)
    (start : Set Node) (target : Finset Node) (ht : target.card = n) :
    Goal (runs start target) (target : Set Node) := h start target ht

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The **nodes occupied** by the particles of an execution of the amoeba system,
in round `t`. -/
def occupiedSet {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) (t : ℕ) : Set Node :=
  occupiedNodes fun i => (e.conf t i).1.1

/-- The goal of the family, read on an execution of the amoeba system: the
particles form the target shape and keep it. -/
def ExecGoal {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) (F : Set Node) : Prop :=
  Goal (fun t => occupiedSet e t) F

/-- **The goal of the variant `silbot-line` on an execution, met at the round `T`** (hub
task 316, L1 with the contraction condition L1-c of the coordinator ruling of 25 Nov 2026):
at `T` the occupied nodes are a translate of the line of `n` nodes along some axis, they
stay the same from `T` on, and every particle is **contracted** from `T` on
([Navarra2023Line], Definition 2, p. 4: "all the particles are contracted, connected and
aligned").  The contraction is stated, not derived by counting (see `GoalAxisLine`). -/
def ExecGoalAxisLineAt {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) (n T : ℕ) : Prop :=
  (∃ a : Fin 3, IsTranslateOf (occupiedSet e T) (axisLine n a : Set Node)) ∧
    (∀ t ≥ T, occupiedSet e t = occupiedSet e T) ∧
    ∀ t ≥ T, ∀ i, ((e.conf t i).1.1).tail = none

/-- **The goal of the variant `silbot-line` on an execution** (hub task 316, L1 and L1-c):
from some round on, the particles are contracted and aligned on some axis, and stay so.

The arguments are an execution `e` of `amoebaSystem ι` under the algorithm `alg`, and the particle number `n : ℕ`; there are no further hypotheses. The conclusion is `∃ T, ExecGoalAxisLineAt e n T`, which unpacks to three conjuncts at that `T`: some `a : Fin 3` has `IsTranslateOf (occupiedSet e T) (axisLine n a : Set Node)`; `∀ t ≥ T, occupiedSet e t = occupiedSet e T`; and `∀ t ≥ T, ∀ i, ((e.conf t i).1.1).tail = none`. -/
-- problem: shape-formation-amoebots
def ExecGoalAxisLine {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) (n : ℕ) : Prop :=
  ∃ T, ExecGoalAxisLineAt e n T

/-- The goal of the variant `silbot-line` on an execution gives line formation on some axis
on its occupied nodes. -/
theorem execGoalAxisLine_imp_goalAxisLine {ι : Type*} {S : Type*}
    {alg : Algorithm (amoebaSystem ι) S} {e : Execution (amoebaSystem ι) alg} {n : ℕ}
    (h : ExecGoalAxisLine e n) : GoalAxisLine (fun t => occupiedSet e t) n := by
  obtain ⟨T, ⟨a, hT⟩, hstay, -⟩ := h
  exact ⟨a, T, hT, hstay⟩

/-! ## The deterministic goal: a shape equivalent to the base shape (hub task 316, D2 as amended)

[DiLuna2020Shape], pp. 8-10: the particles must form "a shape equivalent to SF", where two
shapes are equivalent when they differ by "a translation, a rotation, an isotropic scaling by a
positive factor, and an optional reflection".  The maximal segments of a lattice shape lie on
lattice directions, so between lattice shapes the rotations are multiples of 60°, the
reflections are lattice reflections, and the scale of a formed shape is an integer multiple of
the **base shape** (its minimal representative; Lemma 1).  The target `F` of an instance is read
as that base shape (`BaseShape F`: finite, connected, with at least one edge, and **minimal**: no
shape scaled by `s ≥ 2` is congruent to it), and the goal (`GoalEquiv`) asks for a lattice
congruent copy of `scaledComplex s F` for some `s ≥ 1`.  For a minimal target this is the paper's
equivalence, scaling down as well as up: a shape equivalent to `F` is a scale of the minimal
representative, which is `F` itself (independent review of 25 Nov 2026, finding 9, option (i)).
The final particles may be expanded ("the particles do not have to be contracted to form a
shape", p. 13), so there is no contraction conjunct, and the number of particles is not tied to
the size of `F` (the scale absorbs it).

CAVEAT: a `Set Node` target cannot say whether a triangle whose three corners are in `F` is a
face of the shape (the paper's shapes are "unions of finitely many edges and faces");
`scaledComplex` reads `F` as its induced closed complex, in which every such triangle is a face.
NOT FORMALISED: the constant base size `m` and `n ≥ Θ(m³)` (Theorem 9), the symmetry condition
of Theorem 1, and termination, which is read on the occupied set ("stays equal from `T` on")
rather than as "no particle contracts or expands afterwards".  This section only defines the
goal; the variant `deterministic` is moved onto it by a later generator step. -/

/-- The **rotation by 60°** of the triangular lattice, `(x, y) ↦ (-y, x + y)`: it maps the
direction `dirVec d` to `dirVec (d + 1)` (`latRot_dirVec`). -/
def latRot (p : Node) : Node := (-p.2, p.1 + p.2)

/-- The **reflection** of the triangular lattice that swaps `dirVec 0` and `dirVec 1`,
`(x, y) ↦ (y, x)` (it maps `dirVec 2` to `-dirVec 2`). -/
def latRefl (p : Node) : Node := (p.2, p.1)

/-- The rotation turns each lattice direction into the next one. -/
theorem latRot_dirVec : ∀ d : ZMod 6, latRot (dirVec d) = dirVec (d + 1) := by decide

/-- The reflection swaps the first two lattice directions. -/
theorem latRefl_dirVec : latRefl (dirVec 0) = dirVec 1 ∧ latRefl (dirVec 1) = dirVec 0 ∧
    latRefl (dirVec 2) = dirVec 5 := by decide

/-- The **linear part of a lattice congruence**: an optional reflection, then `r` rotations by
60°. -/
def latLinear (r : Fin 6) (b : Bool) (p : Node) : Node :=
  latRot^[r.val] (if b then latRefl p else p)

/-- The 60° lattice rotation `latRot` is injective.  It is used to show that `latLinear` is injective
(`latLinear_injective`). -/
theorem latRot_injective : Function.Injective latRot := by
  intro p q h
  simp only [latRot, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  exact Prod.ext (by omega) (by omega)

/-- The lattice reflection `latRefl` (a coordinate swap) is injective.  It is used to show that
`latLinear` is injective (`latLinear_injective`). -/
theorem latRefl_injective : Function.Injective latRefl := by
  intro p q h
  simp only [latRefl, Prod.mk.injEq] at h
  exact Prod.ext h.2 h.1

/-- The linear part `latLinear r b` of a lattice congruence is injective: it is an optional reflection
followed by iterated rotations, each injective.  It is used in `not_latticeCongruent_singleNode`,
and in the `Deterministic` and `Universal` assumption files, to cancel `latLinear r b` from an
equality of two images under a congruence. -/
theorem latLinear_injective (r : Fin 6) (b : Bool) : Function.Injective (latLinear r b) := by
  intro p q h
  have h' := (latRot_injective.iterate r.val) h
  cases b
  · simpa using h'
  · exact latRefl_injective (by simpa using h')

/-- **Lattice congruence**: `A` is the image of `B` under a lattice isometry, `latLinear r b`
followed by a translation by `v`. -/
def LatticeCongruent (A B : Set Node) : Prop :=
  ∃ (r : Fin 6) (b : Bool) (v : Node), A = (fun p => latLinear r b p + v) '' B

/-- **The closed complex of `F`, scaled by `s`**: the nodes `s • u` (`u ∈ F`); the nodes
`s • u + j • dirVec d`, `j ≤ s`, of every edge `{u, u + dirVec d} ⊆ F`; and the nodes
`s • u + i • dirVec d + j • dirVec (d + 1)`, `i + j ≤ s`, of every triangle
`{u, u + dirVec d, u + dirVec (d + 1)} ⊆ F` (read as a face; see the caveat above). -/
def scaledComplex (s : ℕ) (F : Set Node) : Set Node :=
  {p | (∃ u ∈ F, p = s • u) ∨
    (∃ u ∈ F, ∃ d : ZMod 6, u + dirVec d ∈ F ∧ ∃ j ≤ s, p = s • u + j • dirVec d) ∨
    (∃ u ∈ F, ∃ d : ZMod 6, u + dirVec d ∈ F ∧ u + dirVec (d + 1) ∈ F ∧
      ∃ i j : ℕ, i + j ≤ s ∧ p = s • u + i • dirVec d + j • dirVec (d + 1))}

/-- The shape `F` **contains an edge**: two of its nodes are neighbours.  The paper's shapes
are unions of edges and faces, so a one-node target is not a shape. -/
def HasEdge (F : Set Node) : Prop := ∃ u ∈ F, ∃ d : ZMod 6, u + dirVec d ∈ F

/-- The shape `F` is **minimal** (a base shape): no shape scaled by a factor `s ≥ 2` is lattice
congruent to it.  A shape equivalent to `F` with a scale factor below one would make `F` a
scale `s ≥ 2` of another shape, so for a minimal `F` "equivalent to `F`" is "congruent to a
scale `s ≥ 1` of `F`". -/
def MinimalTarget (F : Set Node) : Prop :=
  ∀ (F' : Set Node) (s : ℕ), 2 ≤ s → ¬ LatticeCongruent (scaledComplex 1 F) (scaledComplex s F')

/-- **The target of the variant `deterministic`** (D2 as amended): the base shape SF, finite,
connected, with at least one edge, and minimal.  The start is contracted (p. 8); that condition
is on the instance, not on the target. -/
def BaseShape (F : Set Node) : Prop :=
  F.Finite ∧ ConnectedShape F ∧ HasEdge F ∧ MinimalTarget F

/-- **The goal of the variant `deterministic` on a run, met at round `T`** (D2 as amended): at
`T` the occupied nodes are lattice congruent to `scaledComplex s F` for some scale `s ≥ 1`, and
they stay the same from `T` on. -/
def GoalEquivAt (c : ℕ → Set Node) (F : Set Node) (T : ℕ) : Prop :=
  (∃ s : ℕ, 1 ≤ s ∧ LatticeCongruent (c T) (scaledComplex s F)) ∧ ∀ t ≥ T, c t = c T

/-- **The goal of the variant `deterministic` on a run** (D2 as amended): from some round on,
the particles occupy a shape equivalent to the base shape `F`, and keep it.

The arguments are the run `c : ℕ → Set Node` and the target `F : Set Node`; the definition itself does not assume `BaseShape F`. The conclusion is `∃ T, GoalEquivAt c F T`, which unpacks to: some scale `s` with `1 ≤ s` has `LatticeCongruent (c T) (scaledComplex s F)`, and `∀ t ≥ T, c t = c T`. -/
-- problem: shape-formation-amoebots
def GoalEquiv (c : ℕ → Set Node) (F : Set Node) : Prop := ∃ T, GoalEquivAt c F T

/-- `GoalEquivAt` on an execution of the amoeba system. -/
def ExecGoalEquivAt {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) (F : Set Node) (T : ℕ) : Prop :=
  GoalEquivAt (fun t => occupiedSet e t) F T

/-- **The goal of the variant `deterministic` on an execution** (D2 as amended). -/
def ExecGoalEquiv {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) (F : Set Node) : Prop :=
  ∃ T, ExecGoalEquivAt e F T

/-! ## The measures -/

/-- The **formation time** of a run: the first round at which the particles form
the target shape.  This is the survey's measure `time` for this family
("asynchronous rounds"); a round is "a span of time in which each particle is
activated at least once" ([DiLuna2020Shape], §2, "Measuring movements and
rounds"). -/
noncomputable abbrev FormationTime (c : ℕ → Set Node) (F : Set Node)
    (h : ∃ t, IsTranslateOf (c t) F) : ℕ :=
  Measures.firstTime (P := fun cfg : Set Node => IsTranslateOf cfg F) (c := c) h

/-- In the round of the **formation time** the particles form the target shape. -/
theorem formationTime_spec {c : ℕ → Set Node} {F : Set Node}
    {h : ∃ t, IsTranslateOf (c t) F} :
    IsTranslateOf (c (FormationTime c F h)) F :=
  Measures.firstTime_spec (P := fun cfg : Set Node => IsTranslateOf cfg F) (c := c) (h := h)

/-- The **formation time** is the least round at which the particles form the
target shape. -/
theorem formationTime_le {c : ℕ → Set Node} {F : Set Node}
    {h : ∃ t, IsTranslateOf (c t) F} {t : ℕ} (ht : IsTranslateOf (c t) F) :
    FormationTime c F h ≤ t :=
  Measures.firstTime_le (P := fun cfg : Set Node => IsTranslateOf cfg F) (c := c) (h := h) ht

/-- A particle **moves** between two configurations when the set of nodes it
occupies changes.  A particle that expands into an empty neighbour and a particle
that contracts into one of the two nodes it occupies each perform one **move**;
a particle that stays put performs none. -/
def moved (before after : Amp) : Prop := before.occupied ≠ after.occupied

/-- The number of **moves** performed in one round: the number of particles that
move.  A **handover** -- "an expanded particle can *pull* a neighboring
contracted particle to a cell occupied by it thereby expanding that particle to
that cell, which allows `p` to contract to its other cell"
([Derakhshandeh2015Leader], §2) -- is the contraction of the pulling particle
and the expansion of the pulled one, so it counts as two moves, one in each
round in which the two halves happen ([DiLuna2020Shape], §2: the moves are "the
total number of contraction and expansion operations"). -/
noncomputable def roundMoves {ι : Type*} [Fintype ι] {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) (adv : ι → LocalOrientation)
    (c : Configuration (amoebaSystem ι) S) (active : Set ι) : ℕ :=
  ∑ i ∈ (Finset.univ : Finset ι),
    if i ∈ active ∧ moved (c i).1.1 (step (amoebaSystem ι) alg active adv c i).1.1
    then 1 else 0

/-- The number of **moves** performed in the first `T` rounds of an execution. -/
noncomputable def movesUpTo {ι : Type*} [Fintype ι] {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) (e : Execution (amoebaSystem ι) alg)
    (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, roundMoves alg (e.adv t) (e.conf t) (e.sched t)

/-- The particles of an execution **have stopped** after the round `T` if none of
them moves any more.  This is the condition the papers put on the end of a
successful run ([DiLuna2020Shape], §2: "no particle ever contracts or expands
after that stage"). -/
def stoppedAfter {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) (T : ℕ) : Prop :=
  ∀ t ≥ T, ∀ i, (e.conf (t + 1) i).1.1 = (e.conf t i).1.1

/-- In a round in which no particle moves, no move is counted. -/
theorem roundMoves_eq_zero_of_stopped {ι : Type*} [Fintype ι] {S : Type*}
    {alg : Algorithm (amoebaSystem ι) S} {e : Execution (amoebaSystem ι) alg}
    {T : ℕ} (hT : stoppedAfter e T) {t : ℕ} (ht : T ≤ t) :
    roundMoves alg (e.adv t) (e.conf t) (e.sched t) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hno : (step (amoebaSystem ι) alg (e.sched t) (e.adv t) (e.conf t) i).1.1
      = (e.conf t i).1.1 := by
    have hstep := e.step_eq t
    rw [← hstep]
    exact hT t ht i
  by_cases h : i ∈ e.sched t ∧
      moved (e.conf t i).1.1
        (step (amoebaSystem ι) alg (e.sched t) (e.adv t) (e.conf t) i).1.1
  · obtain ⟨-, hmv⟩ := h
    rw [hno] at hmv
    exact absurd hmv (fun hm => hm rfl)
  · simp [h]

/-- The number of moves of the first `T + 1` rounds is the number of moves of the
first `T` rounds together with the moves of round `T`. -/
theorem movesUpTo_succ {ι : Type*} [Fintype ι] {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) (e : Execution (amoebaSystem ι) alg)
    (T : ℕ) :
    movesUpTo alg e (T + 1) = movesUpTo alg e T
      + roundMoves alg (e.adv T) (e.conf T) (e.sched T) := by
  unfold movesUpTo
  rw [Finset.sum_range_succ]

/-- The number of moves of an execution in which the particles have stopped does
not depend on how far past the stop one counts: the particles move in no later
round. -/
theorem movesUpTo_eq_of_stopped {ι : Type*} [Fintype ι] {S : Type*}
    {alg : Algorithm (amoebaSystem ι) S} {e : Execution (amoebaSystem ι) alg}
    {T T' : ℕ} (hT : stoppedAfter e T) (hT' : T ≤ T') :
    movesUpTo alg e T' = movesUpTo alg e T := by
  induction T' generalizing T with
  | zero =>
      have h0 : T = 0 := by omega
      subst h0
      rfl
  | succ T' ih =>
      by_cases h : T ≤ T'
      · have hzero : roundMoves alg (e.adv T') (e.conf T') (e.sched T') = 0 :=
          roundMoves_eq_zero_of_stopped hT h
        have hrec : movesUpTo alg e T' = movesUpTo alg e T := ih hT h
        rw [movesUpTo_succ, hzero, add_zero, hrec]
      · have hT'' : T = T' + 1 := by omega
        subst hT''
        rfl

/-- The first round after which the particles of an execution do not move any
more. -/
noncomputable abbrev stopTime {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) (h : ∃ T, stoppedAfter e T) : ℕ :=
  Measures.firstTime (P := fun T => stoppedAfter e T) (c := fun T => T) h

/-- The **number of moves** of an execution: the total number of expansions and
contractions the particles perform.  This is the survey's measure `moves` ("total
expansions and contractions (work)").  (The family counts the moves by the *shapes*
the particles take, not by their actions, so this measure is not the shared
`Matter.Moves` of `MobilityMatters/Matter/LCM.lean`.) -/
noncomputable def Moves {ι : Type*} [Fintype ι] {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) (e : Execution (amoebaSystem ι) alg)
    (h : ∃ T, stoppedAfter e T) : ℕ :=
  movesUpTo alg e (stopTime e h)

/-! ## The defaults of the family -/

/-- The assumptions the survey records for the four variants of the family
(`data/problems/shape-formation-amoebots.json`).  The list of a variant is the
one the generated file `Claims.shape_formation_amoebots` records, in the same
order. -/
def surveyAssumptions : String → Formalization.Assumptions
  | "deterministic" =>
      [("memory", "constant"), ("scheduler", "strong"), ("shape", "simply-connected")]
  | "universal" =>
      [("algorithm", "randomized"), ("memory", "constant"), ("orientation", "chirality"),
        ("scheduler", "sequential"), ("shape", "simply-connected")]
  | "silbot-chirality" =>
      [("connectivity", "may-disconnect"), ("memory", "oblivious"), ("orientation", "chirality"),
        ("scheduler", "weak")]
  | "silbot-line" =>
      [("connectivity", "may-disconnect"), ("memory", "oblivious"), ("orientation", "full"),
        ("scheduler", "weak")]
  | _ => []

/-- The **defaults** of the family: the value of every axis that a variant of the
family does not record.  They are the level-`0` values of the axes of the model
*programmable matter* (`data/models/programmable-matter.json`): the particles
have no common orientation, the scheduler is weak, the particles are oblivious,
the algorithm is deterministic, the initial configuration may have holes, and the
configuration must stay connected.

The family **ignores no axis**: the `ignore_axes` of
`shape-formation-amoebots.json` is the empty list, so every axis of the model is
read by the model of a variant. -/
def defaultsFor : String → Formalization.Assumptions
  | "deterministic" =>
      [("algorithm", "deterministic"), ("connectivity", "connected"), ("orientation", "none")]
  | "universal" => [("connectivity", "connected")]
  | "silbot-chirality" =>
      [("algorithm", "deterministic"), ("shape", "holes")]
  | "silbot-line" => [("algorithm", "deterministic"), ("shape", "holes")]
  | _ => []

/-- The **assumptions of a variant**: the ones the survey records, together with
the defaults of the axes it does not record. -/
def variantAssumptions (v : String) : Formalization.Assumptions :=
  surveyAssumptions v ++ defaultsFor v

/-- The **standard values** of the family: the assumptions of the survey's
standard variant `deterministic`, together with the defaults of the axes it does
not mention. -/
def standardAssumptions : Formalization.Assumptions := variantAssumptions "deterministic"

/-- The **ignored axes** of the family: it ignores none. -/
def ignoredAxes : Formalization.Assumptions := []

/-- The **standard values** of the family are the assumptions of the standard
variant `deterministic`: the particles have constant memory, the scheduler is
strong, the initial configuration is simply connected, together with the defaults
of the axes the variant does not mention (no common orientation, a deterministic
algorithm, and a configuration that stays connected). -/
theorem standardAssumptions_agree :
    ("memory", "constant") ∈ standardAssumptions ∧
      ("scheduler", "strong") ∈ standardAssumptions ∧
      ("shape", "simply-connected") ∈ standardAssumptions ∧
      ("orientation", "none") ∈ standardAssumptions ∧
      ("algorithm", "deterministic") ∈ standardAssumptions ∧
      ("connectivity", "connected") ∈ standardAssumptions := by
  simp [standardAssumptions, variantAssumptions, surveyAssumptions, defaultsFor]

/-- The family ignores no axis. -/
theorem ignoredAxes_empty : ignoredAxes = [] := rfl

/-! ## The trivial instances -/

/-- The **configuration of a single particle**: the node `(0, 0)` alone. -/
def singleNode : Set Node := Set.singleton (0, 0)

/-- The **trivial instance** of the family: the particles start in the target
shape itself, and the target shape uses all the `n` particles. -/
def trivialInstance (n : ℕ) (target : Finset Node) (h : target.card = n) : Instance n :=
  { start := (target : Set Node), target := target, uses_all := h }

/-- A set is a translate of itself: the translation by the origin. -/
theorem isTranslateOf_refl (F : Set Node) : IsTranslateOf F F := by
  refine ⟨(0, 0), ?_⟩
  have h : (· + (0, 0)) '' F = id '' F :=
    Set.image_congr fun _ _ => Prod.ext_iff.mpr ⟨by simp, by simp⟩
  rw [h, Set.image_id]

/-- The run in which the particles stay in the target shape. -/
def stayAt (F : Set Node) : ℕ → Set Node := constRun F

/-! ## Sanity: the goals can be met -/

/-- **The goal of the family is satisfiable**: the particles that already occupy
the target shape form it, and keep it. -/
theorem goal_satisfiable (F : Set Node) : Goal (stayAt F) F :=
  ⟨0, isTranslateOf_refl F, fun _ _ => rfl⟩

/-- **The goal of an instance is satisfiable**: the trivial instance -- the
particles start in the target shape -- is solved by a run that does not move. -/
theorem instanceGoal_satisfiable {n : ℕ} {target : Finset Node} (h : target.card = n) :
    Instance.goal (trivialInstance n target h) (stayAt (target : Set Node)) :=
  ⟨rfl, goal_satisfiable _⟩

/-- **The goal of the SILBOT variants is satisfiable**: the particles that
already occupy a line of `n` nodes form it, and keep it. -/
theorem goalLine_satisfiable (n : ℕ) : GoalLine (stayAt (lineShape n : Set Node)) n :=
  goal_satisfiable _

/-- **The goal of the variant `universal` is satisfiable**: the family of runs in
which the particles stay in the target shape forms every target shape. -/
theorem goalEveryShape_satisfiable (n : ℕ) :
    GoalEveryShape n (fun _ target => stayAt (target : Set Node)) := by
  intro _ target _
  exact goal_satisfiable _

/-! ## Sanity: the goals are not trivial -/

/-- If a configuration of a single node is a translate of `F`, then `F` is a
single node: the translation is injective. -/
theorem isTranslateOf_singleton {F : Set Node}
    (h : IsTranslateOf singleNode F) : ∃ x : Node, F = Set.singleton x := by
  obtain ⟨v, hF⟩ := h
  have key : ∀ y ∈ F, y + v = (0, 0) := by
    intro y hy
    have hmem : y + v ∈ (· + v) '' F := (Set.mem_image (· + v) F (y + v)).mpr ⟨y, hy, rfl⟩
    rw [← hF] at hmem
    exact Set.mem_singleton_iff.mp hmem
  have inj : Function.Injective (fun y : Node => y + v) := by
    intro a b hab
    apply Prod.ext
    · exact add_right_cancel (congrArg Prod.fst hab)
    · exact add_right_cancel (congrArg Prod.snd hab)
  have hmem : (0, 0) ∈ (· + v) '' F := by
    rw [← hF]
    exact Set.mem_singleton_iff.mpr rfl
  obtain ⟨x, hxF, hxv⟩ := (Set.mem_image (· + v) F (0, 0)).mp hmem
  have hsub : ∀ y ∈ F, y = x := by
    intro y hy
    have hyv : y + v = x + v := by
      rw [key y hy, hxv]
    exact inj hyv
  refine ⟨x, Set.ext_iff.mpr fun y => ?_⟩
  constructor
  · intro hyF
    rw [hsub y hyF]
    exact Set.mem_singleton_iff.mpr rfl
  · intro hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hxF

/-- A configuration of a single node is never a translate of a shape that has
two distinct nodes. -/
theorem not_isTranslateOf_two {t : Finset Node}
    (h1 : ∃ x y : Node, x ∈ t ∧ y ∈ t ∧ x ≠ y) :
    ¬ IsTranslateOf singleNode (t : Set Node) := by
  intro h
  obtain ⟨z, hz⟩ := isTranslateOf_singleton h
  obtain ⟨x, y, hx, hy, hxy⟩ := h1
  have hx' : x ∈ (t : Set Node) := Finset.mem_coe.mpr hx
  have hy' : y ∈ (t : Set Node) := Finset.mem_coe.mpr hy
  rw [hz] at hx' hy'
  have hxz : x = z := Set.mem_singleton_iff.mp hx'
  have hyz : y = z := Set.mem_singleton_iff.mp hy'
  exact hxy (hxz.trans hyz.symm)

/-- The configuration of a single node is never a translate of a line of two
nodes or more. -/
theorem not_isTranslateOf_point {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsTranslateOf singleNode (lineShape n : Set Node) := by
  refine not_isTranslateOf_two ?_
  refine ⟨(0, 0), ((1 : ℤ), 0), ?_, ?_, ?_⟩
  · rw [mem_lineShape]
    exact ⟨0, by omega, rfl⟩
  · rw [mem_lineShape]
    exact ⟨1, by omega, rfl⟩
  · decide

/-- **The goal of the family is not trivial**: the particles that all stand on
one node never form a line of two or more nodes. -/
theorem goal_not_trivial {n : ℕ} (hn : 2 ≤ n) :
    ¬ Goal (stayAt singleNode) (lineShape n : Set Node) := by
  rintro ⟨T, hT, -⟩
  exact not_isTranslateOf_point hn hT

/-- **The goal of the SILBOT variants is not trivial**: the particles that all
stand on one node never form a line of two or more nodes. -/
theorem goalLine_not_trivial {n : ℕ} (hn : 2 ≤ n) :
    ¬ GoalLine (stayAt singleNode) n :=
  goal_not_trivial hn

/-- **The goal on any axis is satisfiable**: the particles that stand on a line along an
axis form it. -/
theorem goalAxisLine_satisfiable (n : ℕ) (a : Fin 3) :
    GoalAxisLine (stayAt (axisLine n a : Set Node)) n :=
  ⟨a, goal_satisfiable _⟩

/-- **The goal on any axis is not trivial**: the particles that all stand on one node
never form a line of two or more nodes, along any axis. -/
theorem goalAxisLine_not_trivial {n : ℕ} (hn : 2 ≤ n) :
    ¬ GoalAxisLine (stayAt singleNode) n := by
  rintro ⟨a, T, hT, -⟩
  refine not_isTranslateOf_two ?_ hT
  have hmem : ∀ k < n,
      ((k : ℤ) * (axisVec a).1, (k : ℤ) * (axisVec a).2) ∈ axisLine n a :=
    fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
  refine ⟨_, _, hmem 0 (by omega), hmem 1 (by omega), fun h => ?_⟩
  have := axisLine_injective a h
  omega

/-- **The goal of the variant `universal` is not trivial**: the family of runs in
which the particles all stand on one node forms no target shape of two nodes or
more. -/
theorem goalEveryShape_not_trivial :
    ¬ GoalEveryShape 2 (fun _ _ => stayAt singleNode) := by
  intro h
  obtain ⟨T, hT, -⟩ := h singleNode ({(0, 0), ((1 : ℤ), 0)} : Finset Node) (by decide)
  have htwo : ∃ x y : Node, x ∈ ({(0, 0), ((1 : ℤ), 0)} : Finset Node) ∧
      y ∈ ({(0, 0), ((1 : ℤ), 0)} : Finset Node) ∧ x ≠ y := by
    refine ⟨(0, 0), ((1 : ℤ), 0), ?_, ?_, ?_⟩ <;> decide
  exact not_isTranslateOf_two htwo hT

/-! ## Sanity: the deterministic goal (D2 as amended) -/

/-- Every lattice direction has a nonzero coordinate. -/
theorem dirVec_coord_ne_zero : ∀ d : ZMod 6, (dirVec d).1 ≠ 0 ∨ (dirVec d).2 ≠ 0 := by decide

/-- A set is lattice congruent to itself. -/
theorem latticeCongruent_refl (A : Set Node) : LatticeCongruent A A := by
  refine ⟨0, false, 0, ?_⟩
  have h : (fun p => latLinear 0 false p + 0) = id := by
    funext p
    simp [latLinear]
  rw [h, Set.image_id]

/-- **The deterministic goal is satisfiable**: the particles that already occupy the complex
of the target form it, and keep it. -/
theorem goalEquiv_satisfiable (F : Set Node) : GoalEquiv (stayAt (scaledComplex 1 F)) F :=
  ⟨0, ⟨1, le_refl 1, latticeCongruent_refl _⟩, fun _ _ => rfl⟩

/-- A scale `s ≥ 1` of a shape with an edge has two distinct nodes. -/
theorem scaledComplex_two_nodes {F : Set Node} (hF : HasEdge F) {s : ℕ} (hs : 1 ≤ s) :
    ∃ x ∈ scaledComplex s F, ∃ y ∈ scaledComplex s F, x ≠ y := by
  obtain ⟨u, hu, d, hd⟩ := hF
  refine ⟨s • u, Or.inl ⟨u, hu, rfl⟩, s • u + s • dirVec d,
    Or.inr (Or.inl ⟨u, hu, d, hd, s, le_refl s, rfl⟩), ?_⟩
  intro h
  have h0 : s • dirVec d = 0 :=
    (add_left_cancel (a := s • u) (b := 0) (c := s • dirVec d) (by rwa [add_zero])).symm
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [nsmul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
  have hs' : (s : ℤ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  rcases dirVec_coord_ne_zero d with h3 | h3
  · exact h3 ((mul_eq_zero.mp h1).resolve_left hs')
  · exact h3 ((mul_eq_zero.mp h2).resolve_left hs')

/-- One node is congruent to no scale `s ≥ 1` of a shape with an edge. -/
theorem not_latticeCongruent_singleNode {F : Set Node} (hF : HasEdge F) {s : ℕ} (hs : 1 ≤ s) :
    ¬ LatticeCongruent singleNode (scaledComplex s F) := by
  rintro ⟨r, b, v, h⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := scaledComplex_two_nodes hF hs
  have hx' : latLinear r b x + v ∈ singleNode := by
    rw [h]; exact Set.mem_image_of_mem (fun p => latLinear r b p + v) hx
  have hy' : latLinear r b y + v ∈ singleNode := by
    rw [h]; exact Set.mem_image_of_mem (fun p => latLinear r b p + v) hy
  have ex : latLinear r b x + v = (0, 0) := hx'
  have ey : latLinear r b y + v = (0, 0) := hy'
  exact hxy (latLinear_injective r b (add_right_cancel (ex.trans ey.symm)))

/-- **The deterministic goal is not trivial**: the particles that all stand on one node never
form a shape equivalent to a target with an edge. -/
theorem goalEquiv_not_trivial {F : Set Node} (hF : HasEdge F) :
    ¬ GoalEquiv (stayAt singleNode) F := by
  rintro ⟨T, ⟨s, hs, hc⟩, -⟩
  exact not_latticeCongruent_singleNode hF hs hc

/-- The target of row 3 of `deterministic`, one edge, contains an edge. -/
theorem hasEdge_edge : HasEdge ({(0, 0), (1, 0)} : Set Node) :=
  ⟨(0, 0), by simp, 0, by simp [dirVec]⟩

end

end MobilityMatters.Survey.ShapeFormationAmoebots
