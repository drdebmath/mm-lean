module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Round
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Matter.Amoebots
public import MobilityMatters.Problems.Other
public import MobilityMatters.Specs.Matter
public import MobilityMatters.Common.Measures
public import MobilityMatters.Formalization.Claims.HybridShapeFormation.Planar
public import MobilityMatters.Formalization.Claims.HybridShapeFormation.Space

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/HybridShapeFormation/Models.lean`.
-/

/-!
# Shape formation by hybrid programmable matter: the goal of the family, its measures
# and its defaults

The survey's family `hybrid-shape-formation` (`data/problems/hybrid-shape-formation.json`)
is the **hybrid** model of programmable matter: a finite set of `n` **passive
hexagonal tiles** (rhombic dodecahedra in three dimensions) occupies the nodes of a
**lattice** and forms a **connected** structure, and a single **active agent** -- a
deterministic finite automaton -- rearranges the tiles into a **target shape**: a
**line**, a **triangle**, or an intermediate structure such as a **block** or a
**tree** ([Gmyr2020Tile], §1.1 and §3; [Hinnenthal2024Shape3D], §1.3 and §1.4).

The model of the family, in the terms of the survey:

* the **tiles** are passive: they never move on their own, they are lifted, carried
  and placed by the **agent**;
* the **agent** is the only active entity.  It stands on or next to a tile, it sees
  its own node and the six (twelve in three dimensions) neighbouring nodes, it carries
  at most one tile, and in each **round** it either moves to an adjacent node, lifts
  the tile at its node, or places the tile it carries;
* the **structure** -- the set of tiles, the carried tile counted at the agent's node
  -- must stay **connected**;
* the **time** is counted in **rounds**: one Look-Compute-Move step of the agent per
  round.

The family has **two variants**, which differ in the **space** the tiles live in: the
**planar** one -- the triangular lattice, hexagonal tiles, the **standard** variant --
and the **three-dimensional** one -- the face-centred cubic lattice, rhombic
dodecahedral tiles.

This file fixes the **goal** of the family, its **measures**, its **defaults** and its
**ignored axes**, **once**, and gives **one definition per goal variant**.  It is
built on

* `MobilityMatters.Common.Goals`, the temporal vocabulary shared by every model
  (`EventuallyForever`, `FirstTime`);
* `MobilityMatters.Common.Round`, the Look--Compute--Move engine, whose executions
  are the runs the goal is stated about (`Execution`);
* the **specification** of the family, `Specs.FormsShape`
  (`MobilityMatters/Specs/Matter.lean`, tagged `-- problem: hybrid-shape-formation`),
  which is **reused** and not restated: it is the goal of the **planar** variant.

## The goal, once

| goal variant | the survey's words | the Lean definition |
|---|---|---|
| the goal of the family | "It must rearrange the tiles into a target shape (a line, a triangle, or an intermediate structure such as a block or a tree)" | `Goal` |
| `planar` (the **standard** variant) | the same, on the **triangular lattice** | `GoalPlanar` (= `Specs.FormsShape`, the specification of the family) |
| `space` (three-dimensional) | the same, on the **face-centred cubic lattice** | `GoalSpace` |

The goal of the family is the specification of the family: the tiles form the target
shape **up to a translation** of the lattice, and they **keep** it.  Two remarks:

* the two variants ask for the **same** goal, read in the two spaces: what the
  `space` axis changes is the *lattice*, not the task.  `goalSpace_triToFCC` makes
  this precise: a structure of the triangular lattice, embedded in the
  face-centred cubic lattice, forms the embedded target shape exactly when it forms
  the target shape in the plane.  This is the sense in which the survey's `space`
  axis records the three-dimensional lattice as an **extension** of the planar one
  ("planar structures are a special case").
* the **agent** is not part of the goal: the goal is a statement about the
  **structure** -- the set of the nodes the tiles occupy -- and about the runs of
  structures.  Whether the agent *halts* when the shape is formed is a property of
  the **model** (the papers' agent "terminates", [Gmyr2020Tile], §1.1), and it is
  recorded there, not here.

## The measures

The survey records **one** measure for this family (`hybrid-shape-formation.json`,
`measures`): the **time**, in **rounds** -- "in each round the agent performs one
Look-Compute-Move step".  It is `ShapeFormationTime`, the first round at which the
tiles form the target shape.

The **diameter** `D` of the initial structure -- "the largest lattice distance
between two tiles of the initial structure", the parameter in which the `O(nD)`
bounds of [Gmyr2020Tile] are written -- is not a measure of the survey but a
**parameter** of the instances; `diameter` below computes it.

## The defaults and the ignored axes

The family reads **one** axis of its own, `space`, and **ignores** the six axes of
the model *programmable matter* (`data/models/programmable-matter.json`): the survey
records them in `ignore_axes`, so the goal layer does not read them.  Their level-0
values are the `defaults` of the family, and the **standard values** are the
assumptions the survey records for the standard variant `planar`, together with
those defaults.

## The variants, and the Lean component of each assumption

The second column is what the survey's data records for the variant
(`data/problems/hybrid-shape-formation.json`); the axes the variant does not mention
are the **ignored axes**, whose default values are listed below.  The last column
gives, for every axis, the Lean component that realises the value: an existing
definition of `Common`, `Matter`, `Problems` or `Specs`, or **PENDING** with the
file it will come from.

| variant | assumptions (JSON) | Lean component or PENDING (with the layer file) |
|---|---|---|
| `planar` (the **standard** variant) | `space = 2d` | goal→`GoalPlanar` (= `Specs.FormsShape`); space 2d→the triangular lattice `Matter.Node`, `Matter.lattice` (`Matter/Amoebots.lean`) and its embedding into the face-centred cubic lattice `Problems.triToFCC` (`Problems/Other.lean`); the ignored axes→`Matter.NoOrientation`, `Matter.WeakScheduler`, `Matter.ObliviousRule`, `Matter.DeterministicRule`, `Matter.ConnectedShape`, `Matter.StaysConnected` (`Matter/Amoebots.lean`); measures→`ShapeFormationTime`, `diameter`; the **model** of the variant→**PENDING** `MobilityMatters/Survey/HybridShapeFormation/Planar.lean` |
| `space` (three-dimensional) | `space = 3d` | goal→`GoalSpace`; space 3d→the face-centred cubic lattice `FCC`, `Problems.FCCNode` (`Problems/Other.lean`); the ignored axes as in `planar`; the **model** of the variant→**PENDING** `MobilityMatters/Survey/HybridShapeFormation/Space.lean` |

Four things are still missing for this family, and they are the business of the layer
named:

* the **Look--Compute--Move system of the hybrid model** -- the `System` of
  `Common/Round.lean` in which the entity is the *agent* and the action is a **lift**,
  a **place** or a **move**, the tiles being carried and not computed with -- is
  **PENDING** (`MobilityMatters/Matter/LCM.lean`).  It does not fit the generic
  engine as it stands: the engine's configuration holds the *entities'* positions and
  lights, and the passive tiles and the structure they form are not entities of it.
  The goal layer therefore states the goal over a **run of structures**, and the
  model layer reads the structure of an execution off its own system;
* the **assembler** of the model *programmable matter*, `assemble : <axis values> →
  Formalization.Model` in `MobilityMatters/Assemble/Matter.lean` (**PENDING**; the
  only assembler that exists is `MobilityMatters/Assemble/Search.lean`);
* the **models of the two variants**, in
  `MobilityMatters/Survey/HybridShapeFormation/<Variant>.lean` (**PENDING**);
* the **diameter** `D` as a *parameter of the model*: the model of
  `MobilityMatters/Formalization/Framework.lean` knows the **size** of an instance
  (the number of tiles) but not its diameter, and the `O(nD)` bounds of
  [Gmyr2020Tile] are written in terms of `D`; the model layer has to say how `D`
  enters the parameters of the model.

## The assumptions the papers make and the survey does not

These are **preconditions** of the results, not part of the model; the model layer
records them as hypotheses of the corresponding obligation.

* [Gmyr2020Tile] (their §1.1) assumes that the initial position of the robot is
  **occupied by a tile**, that the tiles form a **connected** configuration, and that
  the robot **terminates** (it performs no further state transition once it is in a
  final state).  The agent needs **no compass**: "it is enough for the robot to be
  able to maintain its orientation with respect to its initial orientation" (their
  §1.1), which is a precondition of the result of the variant `planar`; the
  `orientation` axis of the model has no such value, so the model layer has to say
  how the agent keeps its orientation.
* [Gmyr2020Tile] (their §1.1) also assumes that the robot **carries at most one
  tile**, and that the structure stays connected: "if the robot does not carry a
  tile, we require the subgraph of `G` induced by `T` to be connected; otherwise the
  subgraph induced by `T ∪ {p}` must be connected" (their §1.1) -- the carried tile
  keeps the structure together.
* [Hinnenthal2024Shape3D] (their §1.3) assumes a **consistent compass** ("its
  initial rotation and chirality can be arbitrary, but we assume that it remains
  consistent throughout the execution"), that the agent **initially carries a tile**,
  and that the agent **may pass through tiles** while carrying one.  The survey
  records the three of them as assumptions of the result of the variant `space`.

## What is proved here

* the goal of the **planar** variant **is** the specification of the family,
  `Specs.FormsShape`, and it is the goal of the family read in the triangular
  lattice (`goalPlanar_iff_goal`);
* the goal of the family is the temporal goal of `Common/Goals.lean`: from some round
  on the configuration of the tiles is **frozen** and it is a translate of the target
  shape (`goal_iff_eventuallyForever`);
* the two variants' goals are the **same** goal in the two spaces, and a planar
  structure embedded in the face-centred cubic lattice forms the embedded target
  shape exactly when it forms the target shape in the plane
  (`goalSpace_triToFCC`, with `triToFCC_injective` and `triToFCC_add`);
* a translate of a shape of the face-centred cubic lattice is translated by a
  **vector of the lattice** (`translate_vector_on_lattice`): the goal of the
  three-dimensional variant, which allows any vector, is faithful;
* the **measure** `time` is the first success (`shapeFormationTime_spec`,
  `shapeFormationTime_le`), and the **diameter** `D` of the initial structure is the
  parameter of the `O(nD)` bounds (`le_diameter`);
* the **standard values** of the family are the ones the survey records for the
  standard variant `planar`, together with the defaults of the six ignored axes
  (`standardAssumptions_eq`), and the family reads the axis `space` only
  (`defaults_are_ignored`, `space_not_ignored`);
* the **variants** of the family, their assumptions (`Variant.assumptions`) and their
  goal (`Variant.goal`) are fixed, and the assumptions of the standard variant are
  the ones the survey records (`standardVariant_assumptions`,
  `spaceVariant_assumptions`);
* the **instances** of the family: the initial structure, the target shape, the
  number of tiles and the connectedness of the start (`Instance`,
  `Instance.goal`), with the trivial instance `trivialInstance`;
* **non-vacuity**: the goal of the **planar** variant is met by the trivial
  instance -- a single tile, which is already the target shape
  (`goalPlanar_satisfiable`, `instanceGoalPlanar_satisfiable`) -- and the goal of the
  **three-dimensional** variant is met by the same instance on the
  face-centred cubic lattice (`goalSpace_satisfiable`);
* **the sources' goals and instances** (hub task 133, APPROVAL #133, P2): `FormsShapeIn`
  (some shape of a class, kept), `IsNSLine` (the north–south line of [Gmyr2020Tile]
  Theorem 3), `FormsExact` (the exact target of [Friemel2026Tile] §2.1), the
  reconfiguration instances `ReconfInstance` and their supply `ReconfInstance.supply`
  (`m = |I \ T|`), each with a satisfiability lemma (`formsShapeIn_satisfiable`,
  `isNSLine_single`, `formsExact_satisfiable`, `reconfGoal_satisfiable`) and, for the
  goals, a non-triviality lemma.  The generated models do not read them: the models are
  amoebot models, not the hybrid model, and the six rows of the family are NOT STATED
  (`RESULT_NOT_STATED` of `scripts/formalize.py`, hub task 133);
* **non-triviality**: the goal of the **planar** variant is **not** met by every run
  -- two tiles that never move do not form a target shape of a single node
  (`goalPlanar_not_trivial`) -- and neither is the goal of the three-dimensional
  variant (`goalSpace_not_trivial`).

The survey's results themselves -- the `O(n²)` line, the `O(nD)` block, the `O(n²)`
tree and the `O(nD)` triangle of [Gmyr2020Tile], the impossibility of finding a
safely removable tile without a pebble (their Theorem 1), the `Ω(n²)` lower bound,
and the `O(n³)` icicle of [Hinnenthal2024Shape3D] -- are **not** proved here: they
are statements about *algorithms*, and the models of the variants are built in the
layer above this one.

[Gmyr2020Tile]: https://doi.org/10.1007/s11047-019-09774-2
[Hinnenthal2024Shape3D]: https://doi.org/10.4230/LIPIcs.SAND.2024.15
-/

namespace MobilityMatters.Survey.HybridShapeFormation

open MobilityMatters.Goals
open MobilityMatters.Formalization (Assumptions)

/-! ## The spaces of the family -/

/-- A node of the **face-centred cubic lattice**: the space of the tiles of the
three-dimensional variant `space` of the family.  The tiles are rhombic
dodecahedra, one per node, and every node has twelve neighbours
([Hinnenthal2024Shape3D], §1.3). -/
abbrev FCC := ℤ × ℤ × ℤ

/-- The **nodes of the face-centred cubic lattice**: the points of even coordinate
sum.  This is the predicate `Problems.FCCNode` of `Problems/Other.lean`, the
component of the value `3d` of the `space` axis. -/
def FCCNodes : Set FCC := {x | Problems.FCCNode x}

/-- A node of the face-centred cubic lattice is a **lattice node** exactly when it
is one of the `FCCNodes`. -/
theorem mem_FCCNodes {x : FCC} : x ∈ FCCNodes ↔ Problems.FCCNode x := Iff.rfl

/-! ## The goal of the family -/

/-- **Shape formation**: the tiles of the structure `S` form the **target shape** `F`
-- up to a translation of the lattice -- from some round on, and they keep it.

This is the shape of the specification of the family,
`MobilityMatters.Specs.FormsShape` (`MobilityMatters/Specs/Matter.lean`, tagged
`-- problem: hybrid-shape-formation`), which the survey states as "the particles
(or tiles) form the target shape `F`, up to translation, and stay".  The
specification is written on the triangular lattice, the space of the **planar**
variant; `GoalPlanar` below *is* that predicate, and `goalPlanar_iff_goal` records
the identification. -/
def Goal {V : Type*} [Add V] (S : ℕ → Set V) (F : Set V) : Prop :=
  ∃ T, (∃ v : V, S T = (· + v) '' F) ∧ ∀ t ≥ T, S t = S T

/-- The goal of the **planar** variant `planar` -- the **standard** variant of the
family: the tiles form the target shape and keep it, on the triangular lattice.

This is the **specification of the family**, `MobilityMatters.Specs.FormsShape`,
*reused* and not restated. -/
def GoalPlanar (S : ℕ → Set Matter.Node) (F : Set Matter.Node) : Prop :=
  Specs.FormsShape S F

/-- The goal of the **three-dimensional** variant `space`: the tiles form the target
shape and keep it, on the face-centred cubic lattice.  It is the goal of the family,
read in the three-dimensional space. -/
def GoalSpace (S : ℕ → Set FCC) (F : Set FCC) : Prop :=
  Goal S F

/-- The goal of the **planar** variant is the goal of the family, read in the
triangular lattice. -/
theorem goalPlanar_iff_goal {S : ℕ → Set Matter.Node} {F : Set Matter.Node} :
    GoalPlanar S F ↔ Goal S F := Iff.rfl

/-- The goal of the family, read in the temporal vocabulary of `Common/Goals.lean`:
from some round on the **configuration of the tiles is frozen** -- they do not move
any more -- and it is a translate of the target shape. -/
theorem goal_iff_eventuallyForever {V : Type*} [Add V] {S : ℕ → Set V} {F : Set V} :
    Goal S F ↔
      ∃ T, (∃ v : V, S T = (· + v) '' F) ∧ EventuallyForever S (fun cfg => cfg = S T) := by
  constructor
  · rintro ⟨T, ⟨v, htrans⟩, hstab⟩
    exact ⟨T, ⟨v, htrans⟩, ⟨T, hstab⟩⟩
  · rintro ⟨T, ⟨v, htrans⟩, ⟨t₀, hconst⟩⟩
    have hstab : ∀ t ≥ max T t₀, S t = S (max T t₀) := by
      intro t ht
      by_cases h : T ≤ t₀
      · rw [max_eq_right h]
        exact (hconst t (by omega)).trans (hconst t₀ le_rfl).symm
      · have h' : t₀ ≤ T := by omega
        rw [max_eq_left h']
        exact hconst t (by omega)
    refine ⟨max T t₀, ⟨v, ?_⟩, ?_⟩
    · by_cases h : T ≤ t₀
      · rw [max_eq_right h, hconst t₀ le_rfl]
        exact htrans
      · have h' : t₀ ≤ T := by omega
        rw [max_eq_left h']
        exact htrans
    · exact hstab

/-! ## The two spaces are the same goal -/

/-- The embedding of the triangular lattice into the face-centred cubic lattice is
injective. -/
theorem triToFCC_injective : Function.Injective Problems.triToFCC := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
  have h : (a1, a2, -a1 - a2) = (b1, b2, -b1 - b2) := hab
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  obtain ⟨h2', -⟩ := Prod.ext_iff.mp h2
  exact Prod.ext h1 h2'

/-- The embedding of the triangular lattice into the face-centred cubic lattice
preserves the addition: it is a map of the additive groups. -/
theorem triToFCC_add (a b : Matter.Node) :
    Problems.triToFCC (a + b) = Problems.triToFCC a + Problems.triToFCC b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  show (a1 + b1, a2 + b2, -(a1 + b1) - (a2 + b2))
      = ((a1, a2, -a1 - a2) + (b1, b2, -b1 - b2))
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  · show -(a1 + b1) - (a2 + b2) = (-a1 - a2) + (-b1 - b2)
    ring

/-- Two structures of the triangular lattice that are equal after the embedding into
the face-centred cubic lattice are equal. -/
theorem eq_of_triToFCC_image_eq {A B : Set Matter.Node}
    (h : Problems.triToFCC '' A = Problems.triToFCC '' B) : A = B :=
  Set.image_injective.mpr triToFCC_injective h

/-- Translating the embedded shape by the embedded vector is the embedding of the
translated shape. -/
theorem triToFCC_image_add {F : Set Matter.Node} {v : Matter.Node} :
    (· + Problems.triToFCC v) '' (Problems.triToFCC '' F)
      = Problems.triToFCC '' ((· + v) '' F) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (Set.mem_image Problems.triToFCC F x).mp hx with ⟨f, hf, rfl⟩
    show Problems.triToFCC f + Problems.triToFCC v
        ∈ Problems.triToFCC '' ((· + v) '' F)
    rw [← triToFCC_add]
    exact Set.mem_image_of_mem Problems.triToFCC
      (Set.mem_image_of_mem (· + v) hf)
  · rintro ⟨x, hx, rfl⟩
    rcases (Set.mem_image (· + v) F x).mp hx with ⟨f, hf, hfv⟩
    show Problems.triToFCC x ∈ (· + Problems.triToFCC v) '' (Problems.triToFCC '' F)
    have hkey : Problems.triToFCC x = Problems.triToFCC f + Problems.triToFCC v := by
      rw [← hfv, triToFCC_add]
    rw [hkey]
    exact Set.mem_image_of_mem (· + Problems.triToFCC v)
      (Set.mem_image_of_mem Problems.triToFCC hf)

/-- If the embedding of a node `a` is the embedding of `f` translated by the vector
`v`, then `v` is a vector of the plane, and `a` is `f` translated by the embedded
vector. -/
theorem triToFCC_add_eq {a f : Matter.Node} {v : FCC}
    (h : Problems.triToFCC a = Problems.triToFCC f + v) :
    ∃ w : Matter.Node, v = Problems.triToFCC w ∧ a = f + w := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨f1, f2⟩ := f
  obtain ⟨v1, v2, v3⟩ := v
  have h1 : a1 = f1 + v1 := congrArg Prod.fst h
  have h2 : a2 = f2 + v2 := congrArg (fun p : FCC => p.2.1) h
  have h3 : (-a1 - a2) = (-f1 - f2) + v3 := congrArg (fun p : FCC => p.2.2) h
  have h5 : v3 = -v1 - v2 := by omega
  refine ⟨(v1, v2), ?_, ?_⟩
  · apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    · exact h5
  · apply Prod.ext
    · exact h1
    · exact h2

/-- **Planar structures are a special case of the three-dimensional ones**: a
structure of the triangular lattice, embedded in the face-centred cubic lattice,
forms the embedded target shape exactly when it forms the target shape in the plane.

This is the sense in which the survey's `space` axis records the three-dimensional
lattice as an **extension** of the planar one ("planar structures are a special
case", `data/problems/hybrid-shape-formation.json`, the `space` axis). -/
theorem goalSpace_triToFCC {S : ℕ → Set Matter.Node} {F : Set Matter.Node} :
    GoalSpace (fun t => Problems.triToFCC '' (S t)) (Problems.triToFCC '' F)
      ↔ GoalPlanar S F := by
  constructor
  · -- the three-dimensional goal gives the planar one
    rintro ⟨T, ⟨v, htrans⟩, hstab⟩
    have htrans' : Problems.triToFCC '' (S T) = (· + v) '' (Problems.triToFCC '' F) := htrans
    have hstab' : ∀ t ≥ T, S t = S T := by
      intro t ht
      exact eq_of_triToFCC_image_eq (hstab t ht)
    rcases Set.eq_empty_or_nonempty F with hempty | hne
    · refine ⟨T, ⟨(0, 0), ?_⟩, hstab'⟩
      · have h1 : Problems.triToFCC '' (S T) = ∅ := by
          simp only [hempty, Set.image_empty] at htrans'
          exact htrans'
        have h2 : S T = ∅ := Set.eq_empty_of_forall_notMem (fun x hx => by
          have h3 : Problems.triToFCC x ∈ Problems.triToFCC '' (S T) :=
            Set.mem_image_of_mem _ hx
          rw [h1] at h3
          exact h3)
        rw [h2, hempty, Set.image_empty]
    · obtain ⟨f, hf⟩ := hne
      have hmem : Problems.triToFCC f + v ∈ Problems.triToFCC '' (S T) := by
        rw [htrans']
        exact Set.mem_image_of_mem (· + v) (Set.mem_image_of_mem Problems.triToFCC hf)
      rcases (Set.mem_image Problems.triToFCC (S T) (Problems.triToFCC f + v)).mp hmem with
        ⟨a, ha, hfa⟩
      obtain ⟨w, hvw, haw⟩ := triToFCC_add_eq hfa
      refine ⟨T, ⟨w, ?_⟩, hstab'⟩
      rw [hvw] at htrans'
      have h1 : Problems.triToFCC '' (S T)
          = Problems.triToFCC '' ((· + w) '' F) := by
        rw [htrans']
        exact triToFCC_image_add (F := F) (v := w)
      exact eq_of_triToFCC_image_eq h1
  · -- the planar goal gives the three-dimensional one
    rintro ⟨T, ⟨w, htrans⟩, hstab⟩
    refine ⟨T, ⟨Problems.triToFCC w, ?_⟩, ?_⟩
    · show Problems.triToFCC '' (S T) = (· + Problems.triToFCC w) '' (Problems.triToFCC '' F)
      rw [htrans]
      exact (triToFCC_image_add (F := F) (v := w)).symm
    · intro t ht
      have h1 : S t = S T := hstab t ht
      have h2 : Problems.triToFCC '' (S t) = Problems.triToFCC '' (S T) := by rw [h1]
      exact h2

/-- The **sum of the coordinates** of a node of the face-centred cubic lattice.  A node
is a **lattice node** exactly when this sum is even: this is the predicate
`Problems.FCCNode` of `Problems/Other.lean`. -/
def coordSum (x : FCC) : ℤ := x.1 + x.2.1 + x.2.2

/-- The coordinate sum of the sum of two nodes is the sum of their coordinate sums. -/
theorem coordSum_add (x y : FCC) : coordSum (x + y) = coordSum x + coordSum y := by
  have h : x + y = (x.1 + y.1, (x.2.1 + y.2.1, x.2.2 + y.2.2)) := rfl
  rw [h]
  show (x.1 + y.1) + (x.2.1 + y.2.1) + (x.2.2 + y.2.2)
      = (x.1 + x.2.1 + x.2.2) + (y.1 + y.2.1 + y.2.2)
  omega

/-- A translate of a shape of the face-centred cubic lattice is translated by a
**vector of the lattice**: if the shape and its translate are made of lattice nodes,
then the vector has an even coordinate sum.  This is what makes the goal of the
three-dimensional variant -- which allows any vector -- faithful. -/
theorem translate_vector_on_lattice {F : Set FCC} {v : FCC} {S : Set FCC}
    (hne : F ≠ ∅) (hF : ∀ x ∈ F, Problems.FCCNode x)
    (hS : ∀ x ∈ S, Problems.FCCNode x) (htrans : S = (· + v) '' F) :
    Problems.FCCNode v := by
  obtain ⟨f, hf⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hf' : Problems.FCCNode f := hF f hf
  have hmem : f + v ∈ S := by
    rw [htrans]
    exact Set.mem_image_of_mem _ hf
  have hfv : Problems.FCCNode (f + v) := hS (f + v) hmem
  have hs : Even (coordSum f) := by
    show Even (f.1 + f.2.1 + f.2.2)
    exact hf'
  have hs' : Even (coordSum (f + v)) := by
    show Even ((f + v).1 + (f + v).2.1 + (f + v).2.2)
    exact hfv
  have hsum : coordSum (f + v) = coordSum f + coordSum v := coordSum_add f v
  rcases hs with ⟨k, hk⟩
  rcases hs' with ⟨l, hl⟩
  rw [hsum] at hl
  refine ⟨l - k, ?_⟩
  show coordSum v = (l - k) + (l - k)
  omega

/-! ## The measures -/

/-- The **shape formation time**: the first round in which the tiles form the target
shape `F` -- up to a translation of the lattice.  This is the survey's measure
`time` for the family ("rounds; in each round the agent performs one
Look-Compute-Move step"). -/
noncomputable abbrev ShapeFormationTime {V : Type*} [Add V] (S : ℕ → Set V) (F : Set V)
    (h : ∃ t, ∃ v : V, S t = (· + v) '' F) : ℕ :=
  Measures.firstTime (P := fun cfg => ∃ v : V, cfg = (· + v) '' F) (c := S) h

/-- In the round of the **shape formation time** the tiles form the target shape. -/
theorem shapeFormationTime_spec {V : Type*} [Add V] {S : ℕ → Set V} {F : Set V}
    {h : ∃ t, ∃ v : V, S t = (· + v) '' F} :
    ∃ v : V, S (ShapeFormationTime S F h) = (· + v) '' F :=
  Measures.firstTime_spec (P := fun cfg => ∃ v : V, cfg = (· + v) '' F) (c := S) (h := h)

/-- The **shape formation time** is the least round in which the tiles form the
target shape. -/
theorem shapeFormationTime_le {V : Type*} [Add V] {S : ℕ → Set V} {F : Set V}
    {h : ∃ t, ∃ v : V, S t = (· + v) '' F} {t : ℕ}
    (ht : ∃ v : V, S t = (· + v) '' F) : ShapeFormationTime S F h ≤ t :=
  Measures.firstTime_le (P := fun cfg => ∃ v : V, cfg = (· + v) '' F) (c := S) (h := h) ht

/-- The **diameter** `D` of a finite set of tiles: the largest lattice distance
between two of them.  This is the `D` of [Gmyr2020Tile] (§3: "the initial diameter
of the tile set"), the parameter in which the `O(nD)` bounds of that paper are
written. -/
noncomputable def diameter (tiles : Finset Matter.Node) : ℕ :=
  tiles.sup fun x => tiles.sup fun y => Matter.lattice.dist x y

/-- Every distance between two tiles is at most the **diameter**. -/
theorem le_diameter {tiles : Finset Matter.Node} {x y : Matter.Node}
    (hx : x ∈ tiles) (hy : y ∈ tiles) : Matter.lattice.dist x y ≤ diameter tiles := by
  have h1 : Matter.lattice.dist x y ≤ tiles.sup (fun y => Matter.lattice.dist x y) :=
    Finset.le_sup (s := tiles) (f := fun y => Matter.lattice.dist x y) hy
  exact le_trans h1
    (Finset.le_sup (s := tiles)
      (f := fun x => tiles.sup fun y => Matter.lattice.dist x y) hx)

/-! ## The instances of the family -/

/-- An **instance** of shape formation: `n` tiles occupy the nodes of a **connected**
structure `start` of the triangular lattice, and the **target shape** `target` is a
set of `n` nodes.

The connectedness of the start is the condition the survey's statement puts on the
instances ("`n` passive hexagonal tiles ... form a connected structure"), and the
one the results of [Gmyr2020Tile] assume.  The three-dimensional variant has the
analogous instance on the face-centred cubic lattice: the same three conditions,
with the connectivity of the fcc lattice in place of the connectivity of the
triangular one. -/
structure Instance (n : ℕ) where
  /-- the initial structure: the nodes the `n` tiles occupy -/
  start : Set Matter.Node
  /-- the target shape: the nodes the tiles must end up on -/
  target : Set Matter.Node
  /-- the initial structure has `n` nodes -/
  start_card : start.ncard = n
  /-- the target shape has `n` nodes -/
  target_card : target.ncard = n
  /-- the initial structure is connected -/
  connected : Matter.ConnectedShape start

/-- The goal of an **instance**: the run starts at the structure of the instance, and
the tiles form the target shape. -/
def Instance.goal (inst : Instance n) (S : ℕ → Set Matter.Node) : Prop :=
  S 0 = inst.start ∧ Goal S inst.target

/-- A single node of the lattice is a **connected** structure. -/
theorem connected_single (x : Matter.Node) : Matter.ConnectedShape {x} := by
  have hne : Nonempty ({x} : Set Matter.Node) := ⟨⟨x, Set.mem_singleton_iff.mpr rfl⟩⟩
  refine SimpleGraph.Connected.mk (preconnected := ?_) (nonempty := hne)
  intro u v
  have huv : u = v := by
    have hu : u.1 = x := Set.mem_singleton_iff.mp u.2
    have hv : v.1 = x := Set.mem_singleton_iff.mp v.2
    exact Subtype.ext (hu.trans hv.symm)
  subst huv
  exact SimpleGraph.Reachable.refl u

/-- The **trivial instance** of the family: a single tile at the origin of the
lattice, and the target shape of that one node. -/
def trivialInstance : Instance 1 where
  start := {(0, 0)}
  target := {(0, 0)}
  start_card := by simp
  target_card := by simp
  connected := connected_single (0, 0)

/-! ## The variants of the family, their assumptions and their goals -/

/-- The **variants** of the survey's family `hybrid-shape-formation`: the two spaces
the tiles live in. -/
inductive Variant where
  /-- "Planar": the tiles are hexagonal and live on the **triangular lattice**.  This
  is the **standard** variant of the family. -/
  | planar : Variant
  /-- "Three-dimensional": the tiles are rhombic dodecahedra and live on the
  **face-centred cubic lattice**. -/
  | space : Variant
  deriving DecidableEq, Repr

/-- The assumptions the survey records for a variant of the family: the value of the
`space` axis, read off the generated `Claims`. -/
def Variant.assumptions : Variant → Assumptions
  | .planar => Claims.hybrid_shape_formation.assumptions_planar
  | .space => Claims.hybrid_shape_formation.assumptions_space

/-- The **goal of a variant**: the goal of the family, read in the space of the
variant.  The two variants live on different lattices -- the triangular lattice and
the face-centred cubic lattice -- so the two readings of the goal are `GoalPlanar`
and `GoalSpace`; this function says which of them a variant asks for. -/
def Variant.goal (v : Variant) : Prop :=
  match v with
  | .planar => ∀ (S : ℕ → Set Matter.Node) (F : Set Matter.Node), GoalPlanar S F
  | .space => ∀ (S : ℕ → Set FCC) (F : Set FCC), GoalSpace S F

/-- The standard variant of the family is the **planar** one. -/
def standardVariant : Variant := .planar

/-- The assumptions the survey records for the standard variant `planar` are the ones
of the `space` axis with the value `2d`. -/
theorem standardVariant_assumptions :
    standardVariant.assumptions = [("space", "2d")] := rfl

/-- The assumptions the survey records for the three-dimensional variant `space` are
the ones of the `space` axis with the value `3d`. -/
theorem spaceVariant_assumptions :
    (Variant.space : Variant).assumptions = [("space", "3d")] := rfl

/-! ## The defaults of the family -/

/-- The **axes the family ignores**: the survey's `ignore_axes` for
`hybrid-shape-formation` -- the six axes of the model *programmable matter*
(`data/models/programmable-matter.json`) that the family does not read. -/
def ignoredAxes : List String :=
  ["orientation", "scheduler", "memory", "algorithm", "shape", "connectivity"]

/-- The **defaults** of the family: the value of each of the six ignored axes, at the
level-0 value of the axis.

* `orientation = none`: the agent has no common orientation; [Gmyr2020Tile] needs
  none, because the agent keeps its orientation with respect to its initial one;
* `scheduler = weak`: the activations of the agent need not be atomic;
* `memory = oblivious`: the agent's action is a function of its view; the papers'
  agent is a deterministic finite automaton, which is the `constant` value of the
  axis, and that is a **precondition** of their results (see the module docstring);
* `algorithm = deterministic`: no random choices;
* `shape = holes`: the initial structure is connected, and it may have holes;
* `connectivity = connected`: the structure must stay connected. -/
def defaults : Assumptions :=
  [("orientation", "none"), ("scheduler", "weak"), ("memory", "oblivious"),
    ("algorithm", "deterministic"), ("shape", "holes"), ("connectivity", "connected")]

/-- The **standard values** of the family: the assumptions the survey records for the
standard variant `planar` -- the `space` axis is `2d` -- together with the defaults
of the six axes the family ignores. -/
def standardAssumptions : Assumptions :=
  Claims.hybrid_shape_formation.assumptions_planar ++ defaults

/-- The standard values of the family are the ones the survey records for the
standard variant, together with the defaults of the ignored axes. -/
theorem standardAssumptions_eq :
    standardAssumptions
      = [("space", "2d"), ("orientation", "none"), ("scheduler", "weak"),
        ("memory", "oblivious"), ("algorithm", "deterministic"), ("shape", "holes"),
        ("connectivity", "connected")] := rfl

/-- The defaults of the family mention **only** ignored axes. -/
theorem defaults_are_ignored : ∀ p ∈ defaults, p.1 ∈ ignoredAxes := by
  simp [defaults, ignoredAxes]

/-- The family reads the axis `space`, which it does **not** ignore. -/
theorem space_not_ignored : "space" ∉ ignoredAxes := by
  simp [ignoredAxes]

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The **structure** of an execution of a Look–Compute–Move system whose entities
are the **tiles**: the set of the nodes the tiles occupy, round by round. -/
def executionStructure {ι : Type*} {sys : Common.System ι} {S : Type*}
    {alg : Common.Algorithm sys S} (e : Common.Execution sys alg) : ℕ → Set sys.Pos :=
  fun t => {x | ∃ i, (e.conf t i).1.1 = x}

/-- The goal of the family, read on an **execution** of the Look–Compute–Move engine:
the tiles form the target shape, up to a translation of the lattice, and keep it.
The hypothesis `hpos` says that the positions of the system are nodes of the
triangular lattice.

The Look–Compute–Move system of the *hybrid* model -- the agent that lifts, carries
and places the tiles -- is **PENDING** (`MobilityMatters/Matter/LCM.lean`), and the
model layer reads the structure of the execution off its own system. -/
def ExecGoal {ι : Type*} {sys : Common.System ι} {S : Type*}
    {alg : Common.Algorithm sys S} (e : Common.Execution sys alg) (F : Set Matter.Node)
    (hpos : sys.Pos = Matter.Node) : Prop :=
  Goal (fun t => (executionStructure e t).image (fun x => hpos ▸ x)) F

/-! ## Sanity: the goals can be met, and they are not met by every run -/

/-- **The goal of the planar variant is satisfiable**: the single tile of the trivial
instance is already the target shape, and it stays there. -/
theorem goalPlanar_satisfiable : GoalPlanar (constRun {(0, 0)}) {(0, 0)} := by
  refine ⟨0, ⟨(0, 0), ?_⟩, fun t _ => rfl⟩
  simp [constRun]

/-- **The goal of the planar variant, on the trivial instance, is satisfiable**: the
run that starts at the structure of the trivial instance forms the target shape. -/
theorem instanceGoalPlanar_satisfiable :
    Instance.goal trivialInstance (constRun {(0, 0)}) := by
  refine ⟨rfl, ?_⟩
  exact goalPlanar_satisfiable

/-- **The goal of the planar variant is not trivial**: two tiles that never move do
not form a target shape of a single node, because a translate of a single node is a
single node. -/
theorem goalPlanar_not_trivial :
    ¬ GoalPlanar (constRun {(0, 0), (1, 0)}) {(0, 0)} := by
  rintro ⟨T, ⟨v, htrans⟩, hstab⟩
  have hmem : (0, 0) ∈ (· + v) '' {(0, 0)} := by
    rw [← htrans]
    simp [constRun]
  have hmem2 : (1, 0) ∈ (· + v) '' {(0, 0)} := by
    rw [← htrans]
    simp [constRun]
  have hset : (· + v) '' {(0, 0)} = {v} := by simp
  rw [hset] at hmem hmem2
  exact absurd (hmem.trans hmem2.symm) (by simp)

/-- **The goal of the three-dimensional variant is satisfiable**: the single tile of
the trivial instance, on the face-centred cubic lattice, is already the target
shape. -/
theorem goalSpace_satisfiable :
    GoalSpace (constRun {Problems.triToFCC (0, 0)}) {Problems.triToFCC (0, 0)} := by
  refine ⟨0, ⟨Problems.triToFCC (0, 0), ?_⟩, fun t _ => rfl⟩
  simp [constRun, Problems.triToFCC]

/-- **The goal of the three-dimensional variant is not trivial**: two tiles that never
move do not form a target shape of a single node. -/
theorem goalSpace_not_trivial :
    ¬ GoalSpace (constRun {Problems.triToFCC (0, 0), Problems.triToFCC (1, 0)})
      {Problems.triToFCC (0, 0)} := by
  rintro ⟨T, ⟨v, htrans⟩, hstab⟩
  have hmem : Problems.triToFCC (0, 0) ∈ (· + v) '' {Problems.triToFCC (0, 0)} := by
    rw [← htrans]
    simp [constRun]
  have hmem2 : Problems.triToFCC (1, 0) ∈ (· + v) '' {Problems.triToFCC (0, 0)} := by
    rw [← htrans]
    simp [constRun]
  have hset : (· + v) '' {Problems.triToFCC (0, 0)} = {v} := by simp [Problems.triToFCC]
  rw [hset] at hmem hmem2
  have hne : Problems.triToFCC (0, 0) ≠ Problems.triToFCC (1, 0) := by
    intro h
    have h1 := congrArg (fun p : FCC => p.1) h
    simp [Problems.triToFCC] at h1
  exact absurd (hmem.trans hmem2.symm) hne

/-! ## Goals and instances of the source papers (hub task 133, APPROVAL #133, P2)

The goals the sources state that do not need the agent: forming *some* shape of a class
([Gmyr2020Tile] Theorem 3, the north–south line), forming the target *exactly*
([Friemel2026Tile] §2.1), and the instances of the Shape Reconfiguration Problem with their
number of supply nodes `m`.  They are pure additions: the goals above are unchanged.  No
row is stated over them yet; the rows need the hybrid engine (follow-up of task 133). -/

/-- **Forming some shape of a class `P` and keeping it**: from some round `T` on the
structure is frozen, and at round `T` it belongs to the class `P`.  The algorithm, not the
instance, chooses the shape: [Gmyr2020Tile] Theorem 3 (p. 379) forms *a* line of the
tiles, Theorems 4–6 a block, a tree, a triangle. -/
def FormsShapeIn {V : Type*} (S : ℕ → Set V) (P : Set V → Prop) : Prop :=
  ∃ T, P (S T) ∧ ∀ t ≥ T, S t = S T

/-- The line of `n` nodes from the origin along the lattice direction `Matter.dirVec 0`. -/
def nsLine (n : ℕ) : Set Matter.Node :=
  (fun k : ℕ => ((k : ℤ), (0 : ℤ))) '' Set.Iio n

/-- **A north–south line of `n` tiles**: a translate of `nsLine n`.  [Gmyr2020Tile]
Theorem 3 (p. 379): "a line (i.e., a sequence of connected tiles from north to south)";
the paper's hexagons have the neighbours N, NE, SE, S, SW, NW, and `Matter.dirVec`
counts its six directions from East, so the paper's north–south axis is read as the axis
of `dirVec 0` (the lattice turned by 90°, an isomorphism of the lattice graph). -/
def IsNSLine (n : ℕ) (F : Set Matter.Node) : Prop :=
  ∃ a : Matter.Node, F = (· + a) '' nsLine n

/-- **Forming the target shape exactly**: from some round on the structure is frozen and
equal to `F`, with no translation.  [Friemel2026Tile] §2.1 (p. 4): "a shape is defined by
its exact coordinates on the lattice, i.e., two shapes that are translationally or
rotationally symmetrical are generally not identical". -/
def FormsExact {V : Type*} (S : ℕ → Set V) (F : Set V) : Prop :=
  ∃ T, S T = F ∧ ∀ t ≥ T, S t = S T

/-- An **instance of the Shape Reconfiguration Problem** of [Friemel2026Tile] §2.1
(p. 4): "two connected sets of nodes `I, T ⊆ V` with `|I| = |T| = n` and an initial
position `p0 ∈ I` for the agent", with the assumptions of its `O(mn)` result: the target
is simply connected (Theorem 5; the paper calls `S` simply connected when `V \ S` is
connected, p. 3, which for a finite `S` is `Matter.SimplyConnectedShape`, connected with
no hole node; simple connectivity includes the connectivity of `T`), and "the initial set
of tiled target nodes `I ∩ T` is non-empty and connected" (p. 5). -/
structure ReconfInstance (n : ℕ) where
  initial : Set Matter.Node
  target : Set Matter.Node
  p0 : Matter.Node
  p0_mem : p0 ∈ initial
  initial_card : initial.ncard = n
  target_card : target.ncard = n
  initial_connected : Matter.ConnectedShape initial
  target_simply : Matter.SimplyConnectedShape target
  overlap_nonempty : (initial ∩ target).Nonempty
  overlap_connected : Matter.ConnectedShape (initial ∩ target)

/-- The number of **supply nodes** `m := |I \ T|` ([Friemel2026Tile] §2.1, p. 4), the
parameter of the `O(mn)` bound. -/
noncomputable def ReconfInstance.supply (inst : ReconfInstance n) : ℕ :=
  (inst.initial \ inst.target).ncard

/-- The goal of a **reconfiguration instance**: the run starts at the initial shape and
forms the target shape exactly. -/
def ReconfInstance.goal (inst : ReconfInstance n) (S : ℕ → Set Matter.Node) : Prop :=
  S 0 = inst.initial ∧ FormsExact S inst.target

/-- `nsLine n` is a north–south line of `n` tiles. -/
theorem isNSLine_nsLine (n : ℕ) : IsNSLine n (nsLine n) :=
  ⟨0, by simp⟩

/-- The line of one tile is the origin. -/
theorem nsLine_one : nsLine 1 = {(0, 0)} := by
  ext x
  simp [nsLine]

/-- **`IsNSLine` is satisfiable**: one tile is a line of one tile. -/
theorem isNSLine_single : IsNSLine 1 {(0, 0)} := nsLine_one ▸ isNSLine_nsLine 1

/-- **`FormsShapeIn` is satisfiable**: one tile that never moves forms a line. -/
theorem formsShapeIn_satisfiable : FormsShapeIn (constRun {(0, 0)}) (IsNSLine 1) :=
  ⟨0, isNSLine_single, fun _ _ => rfl⟩

/-- **`FormsShapeIn` is not trivial**: two tiles that never move are not a line of one tile. -/
theorem formsShapeIn_not_trivial :
    ¬ FormsShapeIn (constRun ({(0, 0), (0, 1)} : Set Matter.Node)) (IsNSLine 1) := by
  rintro ⟨T, ⟨a, ha⟩, -⟩
  rw [nsLine_one] at ha
  simp only [constRun, Set.image_singleton] at ha
  have h1 : ((0 : ℤ), (0 : ℤ)) ∈ ({(0, 0) + a} : Set Matter.Node) := by rw [← ha]; simp
  have h2 : ((0 : ℤ), (1 : ℤ)) ∈ ({(0, 0) + a} : Set Matter.Node) := by rw [← ha]; simp
  rw [Set.mem_singleton_iff] at h1 h2
  have := h1.trans h2.symm
  simp [Prod.ext_iff] at this

/-- **`FormsExact` is satisfiable**: one tile that stays on the target. -/
theorem formsExact_satisfiable : FormsExact (constRun ({(0, 0)} : Set Matter.Node)) {(0, 0)} :=
  ⟨0, rfl, fun _ _ => rfl⟩

/-- Forming the target exactly is forming it up to translation (the translation `0`). -/
theorem formsExact_goal {S : ℕ → Set Matter.Node} {F : Set Matter.Node}
    (h : FormsExact S F) : Goal S F := by
  obtain ⟨T, hT, hstab⟩ := h
  exact ⟨T, ⟨0, by simp [hT]⟩, hstab⟩

/-- **`FormsExact` is not trivial**: a translate of the target is not the target. -/
theorem formsExact_not_trivial :
    ¬ FormsExact (constRun ({(1, 0)} : Set Matter.Node)) {(0, 0)} := by
  rintro ⟨T, hT, -⟩
  have : ((1 : ℤ), (0 : ℤ)) ∈ ({(0, 0)} : Set Matter.Node) := hT ▸ by simp [constRun]
  simp [Prod.ext_iff] at this

/-- Off row `0`, a node reaches every node east of it through nodes other than the
origin. -/
theorem reach_east {a b : ℤ} (hb : b ≠ 0) (k : ℕ) (h₁ : (a, b) ∉ ({(0, 0)} : Set Matter.Node))
    (h₂ : (a + k, b) ∉ ({(0, 0)} : Set Matter.Node)) :
    (Matter.lattice.induce ({(0, 0)} : Set Matter.Node)ᶜ).Reachable ⟨(a, b), h₁⟩
      ⟨(a + k, b), h₂⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (a + k, b) ∉ ({(0, 0)} : Set Matter.Node) := by simp [hb]
    refine (ih hk).trans (SimpleGraph.Adj.reachable ?_)
    show Matter.lattice.Adj (a + k, b) (a + ((k + 1 : ℕ) : ℤ), b)
    exact ⟨0, by simp [Matter.dirVec]; ring⟩

/-- A single node encloses no hole. -/
theorem not_isHoleNode_single (x : Matter.Node) : ¬ Matter.IsHoleNode {(0, 0)} x := by
  rintro ⟨hx, hfin⟩
  obtain ⟨a, b⟩ := x
  -- a node off row 0 from which `x` is reachable
  obtain ⟨b', hb', h', hreach⟩ : ∃ b' : ℤ, ∃ hb' : b' ≠ 0, ∃ h' : (a, b') ∉ ({(0, 0)} : Set Matter.Node),
      (Matter.lattice.induce ({(0, 0)} : Set Matter.Node)ᶜ).Reachable ⟨(a, b), hx⟩ ⟨(a, b'), h'⟩ := by
    by_cases hb : b = 0
    · subst hb
      refine ⟨1, one_ne_zero, by simp, SimpleGraph.Adj.reachable ?_⟩
      show Matter.lattice.Adj (a, 0) (a, 1)
      exact ⟨1, by simp [Matter.dirVec]⟩
    · exact ⟨b, hb, hx, SimpleGraph.Reachable.refl _⟩
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((a + k, b') : Matter.Node)) _ _ hfin
  · intro i j hij
    simpa using hij
  · intro k
    have hk : (a + k, b') ∉ ({(0, 0)} : Set Matter.Node) := by simp [hb']
    exact ⟨hx, hk, hreach.trans (reach_east hb' k _ hk)⟩

/-- A single node is **simply connected**. -/
theorem simplyConnected_single : Matter.SimplyConnectedShape {(0, 0)} :=
  ⟨connected_single (0, 0), not_isHoleNode_single⟩

/-- The **trivial reconfiguration instance**: one tile at the origin, which is already the
target (satisfiability of `ReconfInstance`). -/
def trivialReconf : ReconfInstance 1 where
  initial := {(0, 0)}
  target := {(0, 0)}
  p0 := (0, 0)
  p0_mem := rfl
  initial_card := by simp
  target_card := by simp
  initial_connected := connected_single (0, 0)
  target_simply := simplyConnected_single
  overlap_nonempty := ⟨(0, 0), by simp⟩
  overlap_connected := by simpa using connected_single (0, 0)

/-- The trivial instance has no supply node. -/
theorem trivialReconf_supply : trivialReconf.supply = 0 := by
  simp [ReconfInstance.supply, trivialReconf]

/-- **The goal of a reconfiguration instance is satisfiable**, on the trivial instance. -/
theorem reconfGoal_satisfiable : trivialReconf.goal (constRun {(0, 0)}) :=
  ⟨rfl, formsExact_satisfiable⟩

end MobilityMatters.Survey.HybridShapeFormation
