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
# Convex hull formation: the goal of the family, its measures and its defaults

The survey's family `convex-hull-amoebots` (model `programmable-matter`) is the
problem of **sealing an object with particles**.  A **particle** of the
**amoebot** model ([Derakhshandeh2014Amoebot], §2) is an anonymous computing unit
of constant size that occupies one **node** of the **triangular lattice** `G_Δ`,
or two neighbouring nodes while it moves; it moves by an **expansion** into an
empty neighbouring node and a **contraction** into one of its two nodes.  A
fixed **object** `O` is a connected set of nodes of the lattice that the
particles cannot enter; `B` is the length of the object's **boundary**, the walk
around its outside.  The particles must form the **strong `O_Δ`-hull** of the
object: the **region** bounded by the six **half-planes**, in the three
orientations of the lattice, that contain the object; the particles must occupy
the nodes outside the object that are **adjacent** to that region -- the closed
curve `H(O)` of [Daymude2020Hull], §1.1.

The result of the family is [Daymude2020Hull], §1.2: "We give a distributed,
local algorithm for convex hull formation and prove that it runs in `O(B)`
asynchronous rounds, where `B` is the length of the object's boundary.  Within
the same asymptotic runtime, this algorithm can be extended to also form the
object's (weak) `O_Δ`-hull, which uses the same number of particles but
minimizes the area enclosed by the hull."  The algorithm uses **distributed
binary counters**: the leader keeps the distances to the six **walls** of the
hull, and the counters are stored one bit per particle in the chain behind it.

This file gives the family its **goal**, its **measures** and its **defaults**,
once; the variants of the family differ in their *assumptions*.

| variant | the goal | the Lean definition |
|---|---|---|
| `basic` (**standard**), "No orientation" | the particles form the **strong `O_Δ`-hull** of the object | `FormsConvexHull` |
| `basic`, the paper's reading ([Daymude2020Hull], p.5) | every node of `H(O)` is occupied by a **contracted** particle, from some round on | `CoversHullContracted` |

The goal of the family **is** the specification of the family,
`MobilityMatters.Specs.FormsConvexHull` (`MobilityMatters/Specs/Matter.lean`,
tagged `-- problem: convex-hull-amoebots`), which is *reused* here and not
restated: "the particles occupy exactly the nodes of the strong `O_Δ`-hull
`H(O)` of the object -- the closed curve of nodes around it".

## The model

An **instance** of the family is a finite, connected system of initially
contracted **particles** and an **object** `O`, a connected set of nodes of the
triangular lattice.  A **run** of the family is the sequence
`S : ℕ → Set Node` of the occupied nodes, one configuration per round.

The family is a **round** model: the particles take one atomic
Look–Compute–Move cycle per round, under the **scheduler** of the variant.  The
particles are **anonymous** (one program for all of them), they have **constant
memory** (the `memory` axis of the variant `basic`), they have **no common
orientation** (the `orientation` axis), they are **deterministic**, they start
from a **connected** configuration, and the system **stays connected**.  The
**object** is impenetrable in the paper: the particles never enter it, and they
tell object nodes from particles ([Daymude2020Hull], p.4).  The generated engine
does not model this (engine finding E7, see *Engine readings* below).

The survey's data records **no** ignored axis for this family (the key
`ignore_axes` is absent from `data/problems/convex-hull-amoebots.json`, so the
family ignores no axis): every axis of the model *programmable matter* means
something for a convex hull.  The axes a variant does not record take the
level-0 value of the axis -- the model's "nothing is assumed" value -- which is
`matterDefaults` below.

## The variants, their assumptions, and their Lean components

The second column is what the survey's data records for the variant
(`data/problems/convex-hull-amoebots.json`); the axes it does not mention take
the level-0 value of the axis.  The last column gives, for every axis, the
Lean component that realises the value.

| variant | assumptions recorded by the survey | the Lean components |
|---|---|---|
| `basic` (**standard**) | memory = constant; scheduler = strong | goal → `Survey.ConvexHullAmoebots.FormsConvexHull` (the spec predicate `Specs.FormsConvexHull`); memory = constant → `Matter.ConstantMemoryRule`; scheduler = strong → `Matter.StrongScheduler`; orientation = none (the default) → `Matter.NoOrientation`; algorithm = deterministic (the default) → `Matter.DeterministicRule`; shape = holes (the default) → `Matter.ConnectedShape`; connectivity = connected (the default) → `Matter.StaysConnected`; the model → `Survey.ConvexHullAmoebots.model_basic` (generated, `MobilityMatters/Survey/ConvexHullAmoebots/Models/Basic.lean`) |

The components live in the layers of `DESIGN.md`: `Matter.ConstantMemoryRule`,
`Matter.StrongScheduler`, `Matter.NoOrientation`, `Matter.DeterministicRule`,
`Matter.ConnectedShape` and `Matter.StaysConnected` in
`MobilityMatters/Matter/Amoebots.lean`; the Look–Compute–Move system of the
amoebot model, `Matter.amoebaSystem`, in `MobilityMatters/Matter/LCM.lean`; the
goal of the family in this file; and the specification `Specs.FormsConvexHull`
in `MobilityMatters/Specs/Matter.lean`.

## Engine readings (audit task 190, 20 Nov 2026)

The model of the variant, `model_basic`, is generated
(`MobilityMatters/Survey/ConvexHullAmoebots/Models/Basic.lean`, through
`scripts/generate_models.py`) from the matter assembler
(`MobilityMatters/Assemble/Matter.lean`); the asynchronous round is read by
`MatterEpochs` (`MobilityMatters/Assemble/Matter/Amoebot/Base.lean`).  The audit
of the variant against [Daymude2020Hull] (arXiv 1805.06149v2) found these
differences between the paper and the engine; they are the reasons why the
survey's result (Theorem 33, p.30: `O(B)` asynchronous rounds) is recorded as
NOT STATED for the variant until the engine follow-up (hub task 144):

* **E1, no communication**: the paper's particles have a memory "it and its
  neighbors can directly read from and write to" (p.3), and the binary counters
  are held one bit per particle (§3, §4); the engine gives no neighbour
  read/write.
* **E2, orientation**: the paper's port offsets are fixed per particle (p.3,
  Fig. 1c); the engine re-chooses the orientation in every round and also admits
  reflections.
* **E3, expanded starts**: the paper starts from "initially contracted
  particles" (p.5); the engine admits expanded particles at the start.
* **E5, rounds**: `MatterEpochs` reads the paper's asynchronous round, "complete
  once every particle has been activated at least once" (p.4) -- a match.
* **E7, the object is invisible and penetrable**: `MatterInstance.object` is read
  only by goals, the view of a particle is occupancy only, and an expansion needs
  only a node empty of particles; the paper's object is "a finite, static, simply
  connected set of nodes" that particles distinguish from particles (p.4) and do
  not enter.  Consequence (checked in the audit): one particle cannot tell the
  object `{(5,5)}` from `{(-5,-5)}`, the two hulls differ, so the generated row
  was false over the model.
* **C2, no leader**: the paper assumes "a unique leader particle `ℓ` initially
  adjacent to `O`" and `|P| > log₂ |H(O)|` (p.5); the engine has one initial state
  for every particle and no leader field (without the leader the paper gives only
  a w.h.p. result, footnote 5, p.5).
* **C5, the time bound**: the paper's bound is `O(B)`, `B = |B(O)|`; `B` is not a
  measure of the model.
* **C6, the goal**: the paper's goal (p.5) asks every node of `H(O)` to be
  occupied by a **contracted** particle; it leaves the extra particles off the
  hull when `|P| > |H(O)|` and forms only a partial hull when `|P| < |H(O)|`
  (Theorems 25 and 33).  `FormsConvexHull` asks the occupied set to *equal*
  `H(O)` and does not ask for contracted particles.  The paper's reading is
  `CoversHullContracted`; the two agree when every particle is contracted and
  `|P| = |H(O)|` (`coversHullContracted_iff_formsConvexHull`).

The survey's **moves** measure has no slot in `Formalization.Model`; it is
`movesOf` here and `model_basic.onMoves` in the generated model.

The **strong `O_Δ`-hull** of [Daymude2020Hull], §1.1 -- the paper's convex
hull, the six half-planes in the three directions of the lattice -- is
formalised in `MobilityMatters/Specs/Matter.lean`, as
`Specs.strongODeltaHull` (the region) and `Specs.oDeltaHullNodes` (the paper's
`H(O)`, the nodes of `V \ O` adjacent to that region); the goal
`Specs.FormsConvexHull` is the paper's goal.  The *ordinary* convex hull of
the embedded object is kept, under an honest name, as
`Specs.euclideanHullNodes` and `Specs.FormsEuclideanConvexHull`: it is
contained in the strong `O_Δ`-hull, and the two differ, because the ordinary
convex hull of a lattice object may have sides in other directions.

## The measures

The family records two measures (`data/problems/convex-hull-amoebots.json`,
§measures):

* the **time**: "asynchronous rounds".  For the round-based engine this is
  `HullTime`, the time of first success of `MobilityMatters.Common.Goals`: the
  first round in which the particles stand on the hull *and stay there*.  The
  **asynchronous round** of the generated model is `MatterEpochs`
  (`MobilityMatters/Assemble/Matter/Amoebot/Base.lean`);
* the **moves**: "total expansions and contractions (work)".  This is
  `movesOf`, the total **work** of the actions of an execution of the amoebot
  model up to the round in which the task is done: an **expansion** and a
  **contraction** cost one each, a **handover** (which combines the expansion of
  one particle with the contraction of another) costs two, and standing still
  costs nothing.

## What is proved here

* the goal of the family **is** the specification `Specs.FormsConvexHull`
  (`formsConvexHull_iff_specs`), and it says that the particles stand on the
  **strong `O_Δ`-hull** `H(O)` of the object and stay there
  (`formsConvexHull_iff_oDeltaHull`, `formsConvexHull_eventuallyConstant`,
  `formsConvexHull_eventuallyForever`);
* the goal on an execution of the Look–Compute–Move engine: `ExecGoal`;
* the paper's reading of the goal, `CoversHullContracted` (every node of `H(O)`
  occupied by a contracted particle from some round on, [Daymude2020Hull], p.5):
  satisfiable for every object (`coversHullContracted_hullRun`), not met by every
  run (`not_coversHullContracted_of_isEmpty`, `coversHullContracted_not_trivial`),
  it puts the particles on the hull (`hull_subset_occupied_of_coversHullContracted`),
  and it is `FormsConvexHull` when every particle is contracted and
  `|P| = |H(O)|` (`coversHullContracted_iff_formsConvexHull`);
* the **time** measure `HullTime` is the time of first success of
  `Common/Goals.lean`, with `hullTime_spec`, `hullTime_le` and
  `hullTime_le_of_formsConvexHull`; the **moves** measure is `movesOf`, the
  work of the actions, with `actionWork` and `movesOf_eq_zero_of_emptySched`;
* the **defaults** of the family: the assumptions the survey records for the
  variant (`surveyAssumptions`, checked against the generated file by
  `surveyAssumptions_agree`), the level-0 values of the axes the variant does
  not record (`defaultsFor`), and the **standard values** of the family
  (`standardAssumptions`, checked by `standardAssumptions_agree` and
  `basicAssumptions_has_every_axis`);
* the **hulls**: the strong `O_Δ`-hull contains the object
  (`Specs.strongODeltaHull_contains`) and it contains the *ordinary* convex
  hull of the embedded object (`Specs.euclideanHullNodes_subset_strongODeltaHull`);
  on the L-shaped object the two differ -- the strong `O_Δ`-hull is the
  nine-node rhombus `strongODeltaHull_lObject`, the ordinary convex hull the
  six-node set `euclideanHullNodes_lObject`
  (`strongODeltaHull_ne_euclideanHull_lObject`), and the paper's hull `H(O)`
  the fourteen-node curve `oDeltaHull_lObject_fourteen`;
* **sanity**: the goal of the family is satisfiable on a trivial instance --
  the L-shaped object of five nodes, with the particles on the curve `H(O)`
  (`formsConvexHull_lObject`, with the hull computed in
  `strongODeltaHull_lObject` and `oDeltaHull_lObject`) -- and it is not met by
  every run: a particle that stands on a node of the object never forms the
  hull, because the hull is *outside* the object
  (`not_formsConvexHull_of_onObject`, `formsConvexHull_not_trivial`).

No result of the survey is proved here: the results of the family are
statements about *algorithms*, and the models of the variants -- with their
schedules, their orientations and their states -- are built in the layer above
this one (`MobilityMatters/Survey/ConvexHullAmoebots/Models/Basic.lean`).

[Derakhshandeh2014Amoebot]: https://arxiv.org/abs/1405.3033
[Daymude2020Hull]: https://arxiv.org/abs/1805.06149
-/

namespace MobilityMatters.Survey.ConvexHullAmoebots

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Matter
open MobilityMatters.Formalization

noncomputable section

/-! ## The goal of the family -/

/-- The **strong `O_Δ`-hull** `H(O)` of the object `O`: the nodes of `V \ O`
that are **adjacent** to the strong `O_Δ`-hull of the object, that is, the
closed curve of nodes around the object that the particles have to occupy
([Daymude2020Hull], §1.1: "the strong `O∆`-hull of object `O`, denoted `H(O)`,
is the set of nodes in `V \ O` adjacent to the strong `O`-hull of `O` in
`ℝ²`"). -/
def oDeltaHull (O : Set Node) : Set Node :=
  Specs.oDeltaHullNodes O

/-- **The goal of the family `convex-hull-amoebots`**: the particles form the
strong `O_Δ`-hull of the object: they occupy exactly the nodes of the hull
`H(O)` around the object, and they stay there.

This is the specification of the family, `MobilityMatters.Specs.FormsConvexHull`
(tagged `-- problem: convex-hull-amoebots`); it is *reused*, not restated. -/
def FormsConvexHull (O : Set Node) (S : ℕ → Set Node) : Prop :=
  Specs.FormsConvexHull O S

/-- The goal of the family **is** the specification of the family: nothing is
restated, the spec predicate is reused. -/
theorem formsConvexHull_iff_specs {O : Set Node} {S : ℕ → Set Node} :
    FormsConvexHull O S ↔ Specs.FormsConvexHull O S := Iff.rfl

/-- The goal of the family, read with the **hull `H(O)`**: from some round on
the particles stand on the hull of the object, and they do not move any more. -/
theorem formsConvexHull_iff_oDeltaHull {O : Set Node} {S : ℕ → Set Node} :
    FormsConvexHull O S ↔ ∃ T, (S T = oDeltaHull O) ∧ ∀ t ≥ T, S t = S T := by
  rfl

/-- The goal of the family in the vocabulary of `Common/Goals.lean`: the
particles stand on the hull of the object from some round on. -/
theorem formsConvexHull_eventuallyForever {O : Set Node} {S : ℕ → Set Node}
    (h : FormsConvexHull O S) :
    EventuallyForever S (fun cfg => cfg = oDeltaHull O) := by
  obtain ⟨T, hT, hstay⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  have hst : S t = S T := hstay t ht
  rw [hst]
  exact hT

/-- The goal of the family is a **terminating** one: the configuration does not
change any more from the round at which the particles stand on the hull. -/
theorem formsConvexHull_eventuallyConstant {O : Set Node} {S : ℕ → Set Node}
    (h : FormsConvexHull O S) : ∃ T, ∀ t ≥ T, S t = S T := by
  obtain ⟨T, -, hstay⟩ := h
  exact ⟨T, hstay⟩

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The **nodes occupied** by the particles of an execution of the amoebot
model. -/
def occupiedOf {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) : ℕ → Set Node :=
  fun t => occupiedNodes (fun i => (e.conf t i).1.1)

/-- The goal of the family, read on an execution of the amoebot model: the
particles occupy the hull of the object, and they stay there. -/
def ExecGoal {n : ℕ} {S : Type*} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (O : Set Node) : Prop :=
  FormsConvexHull O (occupiedOf e)

/-! ## The measures -/

/-- The hull of the object is **formed and kept** in the round `t`: the
particles stand on the hull, and they do not move any more from that round on.
This is the predicate the **time** measure counts. -/
def HullFormedAt (O : Set Node) (S : ℕ → Set Node) (t : ℕ) : Prop :=
  S t = oDeltaHull O ∧ ∀ t' ≥ t, S t' = S t

/-- The **hull formation time**: the first round in which the particles stand
on the hull and keep standing there.  This is the survey's
`time` measure for the round-based schedulers ("asynchronous rounds",
`data/problems/convex-hull-amoebots.json`, §measures), read on the rounds of the
Look–Compute–Move engine: it is the time of first success of
`MobilityMatters.Common.Goals`, on the *rounds* rather than on the
configurations.  The *asynchronous round* of the generated model is
`MatterEpochs` (`MobilityMatters/Assemble/Matter/Amoebot/Base.lean`). -/
noncomputable abbrev HullTime (O : Set Node) (S : ℕ → Set Node)
    (h : ∃ t, HullFormedAt O S t) : ℕ :=
  Measures.firstTime (P := HullFormedAt O S) (c := fun t => t) h

/-- In the round of the hull formation time the particles stand on the hull
of the object, and they keep standing there. -/
theorem hullTime_spec {O : Set Node} {S : ℕ → Set Node}
    {h : ∃ t, HullFormedAt O S t} :
    HullFormedAt O S (HullTime O S h) :=
  Measures.firstTime_spec (P := HullFormedAt O S) (c := fun t => t) (h := h)

/-- The hull formation time is the *least* round in which the particles stand
on the hull and keep standing there. -/
theorem hullTime_le {O : Set Node} {S : ℕ → Set Node} {h : ∃ t, HullFormedAt O S t}
    {t : ℕ} (ht : HullFormedAt O S t) : HullTime O S h ≤ t :=
  Measures.firstTime_le (P := HullFormedAt O S) (c := fun t => t) (h := h) ht

/-- The goal of the family gives a round at which the hull is **formed and
kept**: the particles stand on the hull, and they do not move any more from that
round on. -/
theorem formsConvexHull_hullFormedAt {O : Set Node} {S : ℕ → Set Node}
    (h : FormsConvexHull O S) : ∃ T, HullFormedAt O S T := by
  obtain ⟨T, hT, hstay⟩ := h
  exact ⟨T, hT, hstay⟩

/-- The hull formation time of a run that forms the hull is no later than the
round at which the hull is formed: the task is done by then. -/
theorem hullTime_le_of_formsConvexHull {O : Set Node} {S : ℕ → Set Node}
    (h : FormsConvexHull O S) {T : ℕ} (hT : HullFormedAt O S T) :
    HullTime O S (formsConvexHull_hullFormedAt h) ≤ T :=
  hullTime_le (h := formsConvexHull_hullFormedAt h) hT

/-- The **work** of an action of a particle: the number of primitive actions it
costs.  An **expansion** and a **contraction** ([Derakhshandeh2014Amoebot], §2)
cost one each; a **handover** combines the expansion of one particle with the
contraction of another, so it costs two; standing still costs nothing.

This is *not* the shared measure `Matter.actionWork` of
`MobilityMatters/Matter/LCM.lean`, which counts a handover as one move: the
handover is the contraction of the acting particle, and the expansion of the
neighbour is counted in the neighbour's own round.  The two readings are
different, so the two measures are kept apart. -/
def actionWork : AmpAction → ℕ
  | .expand _ => 1
  | .contractHead => 1
  | .contractTail => 1
  | .handover _ => 2
  | .stay => 0

/-- The **work** done by the particles in one round of an execution of the
amoebot model. -/
noncomputable def roundWork {n : ℕ} {S : Type*} (alg : Algorithm (amoebaSystem (Fin n)) S)
    (e : Execution (amoebaSystem (Fin n)) alg) (t : ℕ) : ℕ :=
  ∑ i : Fin n, if i ∈ e.sched t then
      actionWork ((alg.compute (e.conf t i).2
        (amoebaLook (e.adv t) (fun j => (e.conf t j).1.1) i)).2.2)
    else 0

/-- The **moves** of an execution of the amoebot model up to the round `T`: the
total number of expansions and contractions the particles perform in the first
`T` rounds.  This is the survey's `moves` measure for the family ("total
expansions and contractions (work)", `data/problems/convex-hull-amoebots.json`,
§measures); `T` is the round in which the task is done. -/
noncomputable def movesOf {n : ℕ} {S : Type*} (alg : Algorithm (amoebaSystem (Fin n)) S)
    (e : Execution (amoebaSystem (Fin n)) alg) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, roundWork alg e t

/-- An execution in which no particle ever acts performs **no work**: the
moves measure of the family is `0`. -/
theorem movesOf_eq_zero_of_emptySched {n : ℕ} {S : Type*}
    (alg : Algorithm (amoebaSystem (Fin n)) S) (e : Execution (amoebaSystem (Fin n)) alg)
    (h : ∀ t, e.sched t = ∅) : movesOf alg e T = 0 := by
  classical
  simp [movesOf, roundWork, h]

/-! ## The defaults of the family -/

/-- The **level-0 value** of every axis of the model `programmable-matter`:
the value that assumes nothing (`data/models/programmable-matter.json`, §axes),
in the order the survey records the axes (§axis_order).  These are the values
the axes that a variant of the family does not record take. -/
def matterDefaults : Assumptions :=
  [("memory", "oblivious"), ("scheduler", "weak"), ("orientation", "none"),
    ("algorithm", "deterministic"), ("shape", "holes"), ("connectivity", "connected")]

/-- The **axes** of the model `programmable-matter`: the names of the axes of
`matterDefaults`. -/
def matterAxes : List String := matterDefaults.map Prod.fst

/-- The **assumptions** the survey records for the variant `basic`
(`data/problems/convex-hull-amoebots.json`): the particles have constant
memory, and the scheduler is strong. -/
def surveyAssumptions : String → Formalization.Assumptions
  | "basic" => [("memory", "constant"), ("scheduler", "strong")]
  | _ => []

/-- The **defaults** of the family: the value of every axis that the variant
does not record.  They are the level-`0` values of the axes of the model
*programmable matter*: the particles are oblivious, the scheduler is weak, they
agree on no orientation, they are deterministic, the initial shape may have
holes, and the system stays connected. -/
def defaultsFor : String → Formalization.Assumptions
  | "basic" => [("orientation", "none"), ("algorithm", "deterministic"),
      ("shape", "holes"), ("connectivity", "connected")]
  | _ => []

/-- The **assumptions of a variant**: the ones the survey records, together with
the defaults of the axes it does not record. -/
def variantAssumptions (v : String) : Formalization.Assumptions :=
  surveyAssumptions v ++ defaultsFor v

/-- The **standard variant** of the family: `basic`, the one the survey marks
`standard` (`data/problems/convex-hull-amoebots.json`). -/
def standardVariant : String := "basic"

/-- The **standard values** of the family: the assumptions of the standard
variant `basic`, completed by the defaults of the axes it does not mention. -/
def standardAssumptions : Assumptions := variantAssumptions "basic"

/-- The **axes the family ignores**: none.  The survey's data records no
ignored axis for this family (the key `ignore_axes` is absent from
`data/problems/convex-hull-amoebots.json`): the axes a variant does not fix
take the level-0 value of the axis, and those values are `matterDefaults`
above. -/
def ignoredAxes : List String := []

/-- The **standard values** of the family are the assumptions of the standard
variant `basic`: the particles have constant memory, the scheduler is strong,
and the axes the variant does not mention take their level-0 value (no
orientation, deterministic, holes allowed, the system stays connected). -/
theorem standardAssumptions_agree :
    ("memory", "constant") ∈ standardAssumptions ∧
      ("scheduler", "strong") ∈ standardAssumptions ∧
      ("orientation", "none") ∈ standardAssumptions ∧
      ("algorithm", "deterministic") ∈ standardAssumptions ∧
      ("shape", "holes") ∈ standardAssumptions ∧
      ("connectivity", "connected") ∈ standardAssumptions := by
  simp [standardAssumptions, variantAssumptions, surveyAssumptions, defaultsFor]

/-- Every axis of the model has a value in a list of assumptions whose axes are
the axes of the model: the value is the one the list gives to that axis. -/
theorem exists_value_of_same_axes {l : Assumptions} (hkeys : l.map Prod.fst = matterAxes)
    {a : String} (ha : a ∈ matterAxes) : ∃ v, (a, v) ∈ l := by
  obtain ⟨p, hp, hpa⟩ := List.mem_map.mp (hkeys ▸ ha)
  rcases p with ⟨k, v⟩
  have hka : k = a := hpa
  subst k
  exact ⟨v, hp⟩

/-- **Every axis of the model has a value** in the assumptions of the variant
`basic`: the ones the survey records keep their value, and the others take the
level-0 value of the axis. -/
theorem basicAssumptions_has_every_axis : ∀ a ∈ matterAxes, ∃ v, (a, v) ∈ standardAssumptions := by
  intro a ha
  exact exists_value_of_same_axes (l := standardAssumptions) (by rfl) ha

/-- The default assumptions of the family record nothing on the axes the family
ignores: those are fixed by the family's statement, not by the variant. -/
theorem standardAssumptions_no_ignored_axis :
    ∀ p ∈ standardAssumptions, p.1 ∉ ignoredAxes := by
  simp [standardAssumptions, ignoredAxes, variantAssumptions, surveyAssumptions, defaultsFor]

/-- The axes the family ignores are not among the axes of the model: the family
ignores no axis at all. -/
theorem ignoredAxes_no_axis : ∀ a ∈ ignoredAxes, a ∉ matterAxes := by
  simp [ignoredAxes, matterAxes, matterDefaults]

/-! ## The trivial instance -/

/-- The **object** of the trivial instance: an L of five nodes of the
triangular lattice, with the node `(1,1)` in the notch of the L.  The object is
connected, as the objects of the family are
([Daymude2020Hull], §1.1: "An object is a finite, static, simply connected set
of nodes"). -/
def lObject : Set Node := {(0,0), (1,0), (2,0), (2,1), (2,2)}

/-- The six nodes of the **ordinary convex hull** of the object `lObject`: the
five nodes of the object and the node `(1,1)`, which lies in the notch of the
L. -/
def sixNodes : Set Node := {(0,0), (1,0), (2,0), (1,1), (2,1), (2,2)}

/-- The **region** that contains the convex hull of the object `lObject`: the
triangle with the vertices `(0,0)`, `(2,0)` and `(3,√3)` in the plane
coordinates of the lattice.  It is convex, and the only lattice nodes it
contains are the six nodes of the hull. -/
def hullRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | 0 ≤ q 1 ∧ 3 * q 1 ≤ Real.sqrt 3 * q 0 ∧ Real.sqrt 3 * q 0 - q 1 ≤ 2 * Real.sqrt 3}

/-- The region of the hull is **convex**: it is the intersection of three
half-planes. -/
theorem convex_hullRegion : Convex ℝ hullRegion := by
  intro x hx y hy a b ha hb hab
  simp only [hullRegion, Set.mem_ofPred_eq] at hx hy ⊢
  have hx0 := hx.1
  have hx1 := hx.2.1
  have hx2 := hx.2.2
  have hy0 := hy.1
  have hy1 := hy.2.1
  have hy2 := hy.2.2
  constructor
  · change 0 ≤ a * x 1 + b * y 1
    have h1 : 0 ≤ a * x 1 := mul_nonneg ha hx0
    have h2 : 0 ≤ b * y 1 := mul_nonneg hb hy0
    linarith
  constructor
  · change 3 * (a * x 1 + b * y 1) ≤ Real.sqrt 3 * (a * x 0 + b * y 0)
    have h1 : a * (3 * x 1) ≤ a * (Real.sqrt 3 * x 0) := mul_le_mul_of_nonneg_left hx1 ha
    have h2 : b * (3 * y 1) ≤ b * (Real.sqrt 3 * y 0) := mul_le_mul_of_nonneg_left hy1 hb
    ring_nf at h1 h2 ⊢
    linarith
  · change Real.sqrt 3 * (a * x 0 + b * y 0) - (a * x 1 + b * y 1) ≤ 2 * Real.sqrt 3
    have h1 : a * (Real.sqrt 3 * x 0 - x 1) ≤ a * (2 * Real.sqrt 3) :=
      mul_le_mul_of_nonneg_left hx2 ha
    have h2 : b * (Real.sqrt 3 * y 0 - y 1) ≤ b * (2 * Real.sqrt 3) :=
      mul_le_mul_of_nonneg_left hy2 hb
    have hab' : 2 * Real.sqrt 3 * a + 2 * Real.sqrt 3 * b = 2 * Real.sqrt 3 := by
      calc 2 * Real.sqrt 3 * a + 2 * Real.sqrt 3 * b
          = 2 * Real.sqrt 3 * (a + b) := by ring
        _ = 2 * Real.sqrt 3 := by rw [hab]; ring
    ring_nf at h1 h2 ⊢
    linarith

/-- `√3` is positive. -/
theorem sqrt_three_pos : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

/-- The first coordinate of the embedding of a node.  (The embedding `Specs.embed`
is the one of the `Specs` layer; the two lemmas below and the computation of the
hull of the trivial instance belong to that layer as well.) -/
theorem embed_coord_zero (x : Node) : (Specs.embed x).ofLp 0 = (x.1 : ℝ) + (x.2 : ℝ) / 2 := rfl

/-- The second coordinate of the embedding of a node. -/
theorem embed_coord_one (x : Node) : (Specs.embed x).ofLp 1 = (x.2 : ℝ) * Real.sqrt 3 / 2 := rfl

/-- The five nodes of the object `lObject` are in the region of the hull. -/
theorem embed_lObject_mem_hullRegion : Specs.embed '' lObject ⊆ hullRegion := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := hq
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    simp only [hullRegion, Set.mem_ofPred_eq] <;>
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [Specs.embed] <;> nlinarith [sqrt_three_pos]

/-- The convex hull of the object `lObject` contains only the six nodes of the
hull: a node of the hull satisfies `0 ≤ b ≤ a ≤ 2` in the coordinates of the
lattice. -/
theorem euclideanHullNodes_lObject_subset : Specs.euclideanHullNodes lObject ⊆ sixNodes := by
  intro x hx
  obtain ⟨x1, x2⟩ := x
  have hsub : convexHull ℝ (Specs.embed '' lObject) ⊆ hullRegion :=
    (Convex.convexHull_subset_iff (convex_hullRegion)).2 embed_lObject_mem_hullRegion
  have hmem : Specs.embed (x1, x2) ∈ hullRegion := hsub (by simpa [Specs.euclideanHullNodes] using hx)
  simp only [hullRegion, Set.mem_ofPred_eq] at hmem
  have h0 := hmem.1
  have h1 := hmem.2.1
  have h2 := hmem.2.2
  rw [embed_coord_one] at h0
  rw [embed_coord_one, embed_coord_zero] at h1
  rw [embed_coord_one, embed_coord_zero] at h2
  have hsqrt : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb0 : (0:ℝ) ≤ (x2 : ℝ) := by
    have := mul_le_mul_of_nonneg_left h0 (le_of_lt sqrt_three_pos)
    nlinarith
  have hba : (x2 : ℝ) ≤ (x1 : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt sqrt_three_pos)
    nlinarith
  have ha2 : (x1 : ℝ) ≤ 2 := by
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt sqrt_three_pos)
    nlinarith
  have hb0z : 0 ≤ x2 := by exact_mod_cast hb0
  have hbaz : x2 ≤ x1 := by exact_mod_cast hba
  have ha2z : x1 ≤ 2 := by exact_mod_cast ha2
  have ha0 : (0:ℝ) ≤ (x1 : ℝ) := by linarith
  have ha0z : 0 ≤ x1 := by exact_mod_cast ha0
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = x1 := by
    refine ⟨x1.toNat, ?_⟩
    rw [Int.toNat_of_nonneg ha0z]
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = x2 := by
    refine ⟨x2.toNat, ?_⟩
    rw [Int.toNat_of_nonneg hb0z]
  have ha2n : a ≤ 2 := by
    have h : (a : ℤ) ≤ 2 := by rw [ha]; exact ha2z
    exact_mod_cast h
  have hban : b ≤ a := by
    have h : (b : ℤ) ≤ (a : ℤ) := by rw [hb, ha]; exact hbaz
    exact_mod_cast h
  have hb2n : b ≤ 2 := by omega
  rw [← ha, ← hb]
  interval_cases a <;> interval_cases b <;> simp [sixNodes]

/-- The six nodes of the hull are in the convex hull of the object `lObject`:
the five nodes of the object are in it, and the node `(1,1)` is the middle of
the segment that joins the nodes `(0,0)` and `(2,2)`. -/
theorem sixNodes_subset_euclideanHullNodes : sixNodes ⊆ Specs.euclideanHullNodes lObject := by
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Specs.euclideanHullNodes, Set.mem_ofPred_eq]
    exact subset_convexHull ℝ _ ⟨_, by simp [lObject], rfl⟩
  · simp only [Specs.euclideanHullNodes, Set.mem_ofPred_eq]
    exact subset_convexHull ℝ _ ⟨_, by simp [lObject], rfl⟩
  · simp only [Specs.euclideanHullNodes, Set.mem_ofPred_eq]
    exact subset_convexHull ℝ _ ⟨_, by simp [lObject], rfl⟩
  · simp only [Specs.euclideanHullNodes, Set.mem_ofPred_eq]
    have h : Specs.embed (0,0) ∈ convexHull ℝ (Specs.embed '' lObject) :=
      subset_convexHull ℝ _ ⟨_, by simp [lObject], rfl⟩
    have h2 : Specs.embed (2,2) ∈ convexHull ℝ (Specs.embed '' lObject) :=
      subset_convexHull ℝ _ ⟨_, by simp [lObject], rfl⟩
    have hconv : Convex ℝ (convexHull ℝ (Specs.embed '' lObject)) := convex_convexHull ℝ _
    have hmid : (1/2 : ℝ) • Specs.embed (0,0) + (1/2 : ℝ) • Specs.embed (2,2)
        ∈ convexHull ℝ (Specs.embed '' lObject) :=
      hconv h h2 (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    have heq : Specs.embed (1,1) =
        (1/2 : ℝ) • Specs.embed (0,0) + (1/2 : ℝ) • Specs.embed (2,2) := by
      rw [WithLp.ext_iff]
      funext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> simp [Specs.embed] <;> ring
    rw [heq]
    exact hmid
  · simp only [Specs.euclideanHullNodes, Set.mem_ofPred_eq]
    exact subset_convexHull ℝ _ ⟨_, by simp [lObject], rfl⟩
  · simp only [Specs.euclideanHullNodes, Set.mem_ofPred_eq]
    exact subset_convexHull ℝ _ ⟨_, by simp [lObject], rfl⟩

/-- The **convex hull** of the object `lObject` is the set of the six nodes
`sixNodes`: the five nodes of the object and the node `(1,1)`, which lies in
the notch of the L. -/
theorem euclideanHullNodes_lObject : Specs.euclideanHullNodes lObject = sixNodes :=
  Set.eq_of_subset_of_subset euclideanHullNodes_lObject_subset sixNodes_subset_euclideanHullNodes

/-- The nine nodes of the **strong `O_Δ`-hull** of the object `lObject`: the
rhombus of the nodes `0 ≤ a ≤ 2`, `0 ≤ b ≤ 2` in the coordinates of the
lattice.  The object fills five of them; the other four -- `(0,1)`, `(0,2)`,
`(1,1)`, `(1,2)` -- lie in the notch of the L. -/
def nineNodes : Set Node :=
  {(0,0), (1,0), (2,0), (0,1), (1,1), (2,1), (0,2), (1,2), (2,2)}

/-- The bounds of the rhombus `nineNodes`: its nodes have first and second
coordinate between `0` and `2`. -/
theorem nineNodes_bounds : ∀ x ∈ nineNodes, 0 ≤ x.1 ∧ x.1 ≤ 2 ∧ 0 ≤ x.2 ∧ x.2 ≤ 2 := by
  intro x hx
  simp only [nineNodes, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with h | h | h | h | h | h | h | h | h <;> subst h <;> simp

/-- The **strong `O_Δ`-hull** of the object `lObject` is the nine-node rhombus
`nineNodes`: the object lies between the lines `a = 0` and `a = 2`, between
`b = 0` and `b = 2` and between `a + b = 0` and `a + b = 4`, which are the six
lattice lines that bound the hull. -/
theorem strongODeltaHull_lObject : Specs.strongODeltaHull lObject = nineNodes := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, b⟩ := x
    have ha_le : a ≤ 2 := by
      rcases hx.1 with ⟨y, hy, hle⟩
      simp only [lObject, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega
    have ha_ge : 0 ≤ a := by
      rcases hx.2.1 with ⟨y, hy, hle⟩
      simp only [lObject, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega
    have hb_le : b ≤ 2 := by
      rcases hx.2.2.1 with ⟨y, hy, hle⟩
      simp only [lObject, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega
    have hb_ge : 0 ≤ b := by
      rcases hx.2.2.2.1 with ⟨y, hy, hle⟩
      simp only [lObject, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega
    have ha0 : 0 ≤ a := ha_ge
    have ha2 : a ≤ 2 := ha_le
    have hb0 : 0 ≤ b := hb_ge
    have hb2 : b ≤ 2 := hb_le
    interval_cases a <;> interval_cases b <;> simp [nineNodes]
  · intro hx
    obtain ⟨a, b⟩ := x
    have hb := nineNodes_bounds (⟨a, b⟩ : Node) hx
    have ha0 : 0 ≤ a := hb.1
    have ha2 : a ≤ 2 := hb.2.1
    have hb0 : 0 ≤ b := hb.2.2.1
    have hb2 : b ≤ 2 := hb.2.2.2
    refine ⟨⟨(2,0), by simp [lObject], by omega⟩, ⟨(0,0), by simp [lObject], by omega⟩,
      ⟨(2,2), by simp [lObject], by omega⟩, ⟨(0,0), by simp [lObject], by omega⟩,
      ⟨(2,2), by simp [lObject], by omega⟩, ⟨(0,0), by simp [lObject], by omega⟩⟩

/-- The **strong `O_Δ`-hull** of the object `lObject` and the **ordinary convex
hull** of the embedded object are *different*: the node `(0,1)` lies in the
former and not in the latter.  The ordinary convex hull of the L-shaped object
is the triangle `(0,0)`, `(2,0)`, `(3,√3)`, whose sides are not in the three
orientations of the lattice. -/
theorem strongODeltaHull_ne_euclideanHull_lObject :
    (0,1) ∈ Specs.strongODeltaHull lObject ∧ (0,1) ∉ Specs.euclideanHullNodes lObject := by
  constructor
  · rw [strongODeltaHull_lObject]
    simp [nineNodes]
  · rw [euclideanHullNodes_lObject]
    simp [sixNodes]

/-- The **strong `O_Δ`-hull** `H(O)` of the object `lObject` is the closed
curve of nodes around the rhombus `nineNodes`: the nodes outside the rhombus
that are **adjacent** to it ([Daymude2020Hull], §1.1). -/
theorem oDeltaHull_lObject :
    oDeltaHull lObject = {x | x ∉ nineNodes ∧ ∃ y ∈ nineNodes, lattice.Adj x y} := by
  ext x
  constructor
  · intro hx
    simp only [oDeltaHull, Specs.oDeltaHullNodes, Set.mem_ofPred_eq] at hx
    rw [strongODeltaHull_lObject] at hx
    exact hx
  · intro hx
    simp only [oDeltaHull, Specs.oDeltaHullNodes, Set.mem_ofPred_eq]
    rw [strongODeltaHull_lObject]
    exact hx

/-- The fourteen nodes of the curve `H(O)` around the rhombus `nineNodes`: the
nodes of the lattice that are **adjacent** to the rhombus and outside it. -/
def fourteenNodes : Set Node :=
  {(-1,0), (-1,1), (-1,2), (-1,3), (0,-1), (0,3), (1,-1), (1,3),
    (2,-1), (2,3), (3,-1), (3,0), (3,1), (3,2)}

/-- The neighbours of the rhombus `nineNodes` are the rhombus itself and the
fourteen nodes of the curve `fourteenNodes` around it. -/
theorem neighbours_nineNodes :
    ∀ x : Node, (∃ y ∈ nineNodes, lattice.Adj x y) → x ∈ nineNodes ∪ fourteenNodes := by
  intro x hx
  obtain ⟨y, hy, ⟨d, hd⟩⟩ := hx
  have hxy : x = y - dirVec d := by
    calc x = x + dirVec d - dirVec d := by abel
      _ = y - dirVec d := by rw [hd]
  rw [hxy]
  simp only [nineNodes, fourteenNodes, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases d <;> simp [dirVec] <;> decide

/-- The **strong `O_Δ`-hull** `H(O)` of the object `lObject` is the curve of the
fourteen nodes `fourteenNodes` around the nine-node rhombus. -/
theorem oDeltaHull_lObject_fourteen : oDeltaHull lObject = fourteenNodes := by
  ext x
  constructor
  · intro hx
    rw [oDeltaHull_lObject] at hx
    have hne : x ∉ nineNodes := hx.1
    have hmem : x ∈ nineNodes ∪ fourteenNodes := neighbours_nineNodes x hx.2
    rcases hmem with h | h
    · exact absurd h hne
    · exact h
  · intro hx
    rw [oDeltaHull_lObject]
    refine ⟨?_, ?_⟩
    · simp only [fourteenNodes, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl | rfl <;> simp [nineNodes]
    · simp only [fourteenNodes, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl | rfl
      · exact ⟨(0,0), by simp [nineNodes], ⟨0, rfl⟩⟩
      · exact ⟨(0,1), by simp [nineNodes], ⟨0, rfl⟩⟩
      · exact ⟨(0,2), by simp [nineNodes], ⟨0, rfl⟩⟩
      · exact ⟨(0,2), by simp [nineNodes], ⟨5, rfl⟩⟩
      · exact ⟨(0,0), by simp [nineNodes], ⟨1, rfl⟩⟩
      · exact ⟨(0,2), by simp [nineNodes], ⟨4, rfl⟩⟩
      · exact ⟨(1,0), by simp [nineNodes], ⟨1, rfl⟩⟩
      · exact ⟨(1,2), by simp [nineNodes], ⟨4, rfl⟩⟩
      · exact ⟨(2,0), by simp [nineNodes], ⟨1, rfl⟩⟩
      · exact ⟨(2,2), by simp [nineNodes], ⟨4, rfl⟩⟩
      · exact ⟨(2,0), by simp [nineNodes], ⟨2, rfl⟩⟩
      · exact ⟨(2,0), by simp [nineNodes], ⟨3, rfl⟩⟩
      · exact ⟨(2,1), by simp [nineNodes], ⟨3, rfl⟩⟩
      · exact ⟨(2,2), by simp [nineNodes], ⟨3, rfl⟩⟩

/-- **The goal of the family is satisfiable**: on the trivial instance, the
particles stand on the curve `H(O)` around the L-shaped object, and they stay
there. -/
theorem formsConvexHull_lObject : FormsConvexHull lObject (fun _ => oDeltaHull lObject) := by
  rw [formsConvexHull_iff_oDeltaHull]
  refine ⟨0, ?_, ?_⟩
  · rfl
  · intro t _
    rfl

/-- **The goal of the family is satisfiable for every object**: the particles
stand on the hull of the object, and they stay there. -/
theorem formsConvexHull_of_hullRun (O : Set Node) :
    FormsConvexHull O (fun _ => oDeltaHull O) := by
  rw [formsConvexHull_iff_oDeltaHull]
  refine ⟨0, ?_, ?_⟩
  · rfl
  · intro t _
    rfl

/-- **The goal of the family is not met by every run**: a particle that stands
on a node of the object never forms the hull, because the hull is *outside* the
object ([Daymude2020Hull], §1.1). -/
theorem not_formsConvexHull_of_onObject {O : Set Node} {x : Node} (hx : x ∈ O) :
    ¬ FormsConvexHull O (fun _ => {x}) := by
  rintro ⟨T, hT, -⟩
  have hT' : (fun _ : ℕ => ({x} : Set Node)) T = oDeltaHull O := hT
  have hmem : x ∈ oDeltaHull O := by
    rw [← hT']
    exact Set.mem_singleton x
  exact Specs.not_mem_oDeltaHullNodes_of_mem O hx hmem

/-- **The goal of the family is not true of every run.** -/
theorem formsConvexHull_not_trivial :
    ¬ (∀ (O : Set Node) (S : ℕ → Set Node), FormsConvexHull O S) := by
  intro h
  exact not_formsConvexHull_of_onObject (O := lObject) (x := (0, 0)) (by simp [lObject])
    (h lObject (fun _ => {(0, 0)}))


/-! ## The paper's reading of the goal: a hull of contracted particles -/

/-- **The paper's goal** ([Daymude2020Hull], p.5): "`P` is reconfigured so that
every node of `H(O)` is occupied by a contracted particle", made stable: from some
round on, every node of the hull `H(O)` is the head of a **contracted** particle.
Extra particles may stand off the hull (p.19); compare `FormsConvexHull`, which asks
the occupied nodes to be exactly `H(O)` (audit task 190, reading C6). -/
def CoversHullContracted {ι : Type*} (O : Set Node) (C : ℕ → ι → Amp) : Prop :=
  ∃ T, ∀ t ≥ T, ∀ x ∈ oDeltaHull O, ∃ i, (C t i).head = x ∧ (C t i).tail = none

/-- The configuration with one contracted particle on every node of the hull. -/
def hullConf (O : Set Node) : oDeltaHull O → Amp := fun i => ⟨i.1, none⟩

/-- **Sanity: the paper's goal is satisfiable for every object**: one contracted
particle on every node of `H(O)`, standing still. -/
theorem coversHullContracted_hullRun (O : Set Node) :
    CoversHullContracted O (fun _ => hullConf O) :=
  ⟨0, fun _ _ x hx => ⟨⟨x, hx⟩, rfl, rfl⟩⟩

/-- **Sanity: the paper's goal is not met by every run**: with no particle, a
nonempty hull is never covered. -/
theorem not_coversHullContracted_of_isEmpty {ι : Type*} [IsEmpty ι] {O : Set Node}
    (hO : (oDeltaHull O).Nonempty) (C : ℕ → ι → Amp) : ¬ CoversHullContracted O C := by
  rintro ⟨T, hT⟩
  obtain ⟨x, hx⟩ := hO
  obtain ⟨i, -⟩ := hT T le_rfl x hx
  exact IsEmpty.false i

/-- The hull of the L-shaped object is nonempty. -/
theorem oDeltaHull_lObject_nonempty : (oDeltaHull lObject).Nonempty := by
  rw [oDeltaHull_lObject_fourteen]
  exact ⟨(-1, 0), by simp [fourteenNodes]⟩

/-- **The paper's goal is not true of every run.** -/
theorem coversHullContracted_not_trivial :
    ¬ (∀ (O : Set Node) (C : ℕ → Empty → Amp), CoversHullContracted O C) := fun h =>
  not_coversHullContracted_of_isEmpty oDeltaHull_lObject_nonempty (fun _ => isEmptyElim)
    (h lObject _)

/-- The nodes occupied by contracted particles are their heads. -/
theorem occupiedNodes_of_contracted {ι : Type*} (c : ι → Amp) (hc : ∀ i, (c i).tail = none) :
    occupiedNodes c = Set.range (fun i => (c i).head) := by
  ext x
  simp only [occupiedNodes, Set.mem_range, Amp.occupied_of_contracted _ (hc _),
    Finset.mem_singleton]
  exact exists_congr fun i => eq_comm

/-- The paper's goal puts the particles on the whole hull from some round on. -/
theorem hull_subset_occupied_of_coversHullContracted {ι : Type*} {O : Set Node}
    {C : ℕ → ι → Amp} (hC : CoversHullContracted O C) :
    ∃ T, ∀ t ≥ T, oDeltaHull O ⊆ occupiedNodes (C t) := by
  obtain ⟨T, hT⟩ := hC
  refine ⟨T, fun t ht x hx => ?_⟩
  obtain ⟨i, hi, -⟩ := hT t ht x hx
  exact ⟨i, hi ▸ Amp.mem_occupied_head _⟩

/-- **The paper's goal and the family goal agree** when every particle is
contracted (from some round `T₀` on) and there are exactly `|H(O)|` particles
(`|P| = |H(O)|`, the case of Theorem 25 in which the paper's particles are all on
the hull). -/
theorem coversHullContracted_iff_formsConvexHull {ι : Type*} [Finite ι] {O : Set Node}
    {C : ℕ → ι → Amp} {T₀ : ℕ} (hcon : ∀ t ≥ T₀, ∀ i, (C t i).tail = none)
    (hcard : Nat.card ι = (oDeltaHull O).ncard) :
    CoversHullContracted O C ↔ FormsConvexHull O (fun t => occupiedNodes (C t)) := by
  constructor
  · rintro ⟨T, hT⟩
    have key : ∀ t ≥ max T T₀, occupiedNodes (C t) = oDeltaHull O := by
      intro t ht
      have h1 : t ≥ T := le_trans (le_max_left _ _) ht
      have h2 : t ≥ T₀ := le_trans (le_max_right _ _) ht
      rw [occupiedNodes_of_contracted _ (hcon t h2)]
      symm
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_range _)
      · intro x hx
        obtain ⟨i, hi, -⟩ := hT t h1 x hx
        exact ⟨i, hi⟩
      · rw [← hcard, ← Set.image_univ, ← Set.ncard_univ ι]
        exact Set.ncard_image_le Set.finite_univ
    refine ⟨max T T₀, key _ le_rfl, fun t ht => ?_⟩
    exact (key t ht).trans (key _ le_rfl).symm
  · rintro ⟨T, hT, hstay⟩
    refine ⟨max T T₀, fun t ht x hx => ?_⟩
    have h1 : t ≥ T := le_trans (le_max_left _ _) ht
    have h2 : t ≥ T₀ := le_trans (le_max_right _ _) ht
    have hx' : x ∈ occupiedNodes (C t) := by
      have : occupiedNodes (C t) = oDeltaHull O := (hstay t h1).trans hT
      rw [this]; exact hx
    rw [occupiedNodes_of_contracted _ (hcon t h2)] at hx'
    obtain ⟨i, hi⟩ := hx'
    exact ⟨i, hi, hcon t h2 i⟩

end

end MobilityMatters.Survey.ConvexHullAmoebots
