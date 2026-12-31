module

public import MobilityMatters.Survey.ShapeFormationAmoebots.Goal
public import MobilityMatters.Assemble.Matter.Amoebot.Base

@[expose] public section

/-!
# Shape formation by amoebots: the goal of the variant `universal`

Hub task 1406 (Step-1 contract of 11 Dec 2026, items D3, approved by the coordinator the same
day; audit #317, contract-317.md finding 5).  Source: [Derakhshandeh2016Universal] (SPAA 2016,
pp. 289-298).  The particles start contracted in a triangle (the last row possibly incomplete,
p. 291, l. 322-326) and must form a **representation** of a given shape `S`, "a connected set of
faces" (l. 348-356), up to translation, rotation by a multiple of 60 degrees (no reflection,
p. 290, l. 247-252) and isotropic scaling; expanded particles are allowed at the end
(l. 328-329).  The goal reuses the scaling machinery of task 316 (`scaledComplex`, `latLinear`,
`MinimalTarget` in `Goal.lean`) and does not edit it.

| source | Lean | status |
|---|---|---|
| equivalence up to translation and rotation, no reflection (p. 290, l. 247-252) | `LatticeRotCongruent` (`latLinear r false`) | DEFINED |
| a representation of a scale of S, kept (l. 327-329) | `UniversalGoalAt`, `UniversalGoal`, `ExecUniversalGoal(At)` (no `ncard = n`) | DEFINED |
| S is a connected set of faces, connected through the dual graph (l. 348-356) | `lattFace`, `FaceOf`, `ShareEdge`, `FaceStep`, `FaceShape` | DEFINED |
| S is the minimal representative (downward scaling, indep-316 finding 9) | `UniversalTarget` = `FaceShape ∧ MinimalTarget` | DEFINED |
| contracted triangle start, last row possibly incomplete (p. 291, l. 322-326) | `triRows`, `TriangleStart` | DEFINED |
| the rotation goal implies the deterministic variant's goal | `universalGoalAt_goalEquivAt` | PROVED |
| sanity: a face and a rhombus are face shapes | `faceShape_lattFace`, `faceShape_rhombus` | PROVED |
| sanity: two faces sharing only a node are not a face shape | `not_faceShape_bowtie` | PROVED |
| sanity: the side-2 triangle start is simply connected | `face00_simplyConnected`, `triRows_two_zero` | PROVED |

CAVEATS (as in `Goal.lean`): a `Set Node` target reads every lattice triangle of `F` as a face
(`scaledComplex` takes the induced closed complex); termination is read on the occupied set
("stays equal from `T` on"), not as "no particle moves afterwards" (#316 D9).
NOT FORMALISED here: the leader (every particle starts in the program's one initial state,
declared STRENGTHENING, task 1406 D2), communication (engine finding E1), persistent ports
(E2), Lemma 4's "sufficiently large s and L" beyond the threshold `n₀` of the restated rows.
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Assemble.Matter

/-! ## Rotation-only congruence and the goal -/

/-- **Lattice congruence by a rotation**: `A` is the image of `B` under a rotation by a multiple
of 60° followed by a translation (no reflection, [Derakhshandeh2016Universal] p. 290). -/
def LatticeRotCongruent (A B : Set Node) : Prop :=
  ∃ (r : Fin 6) (v : Node), A = (fun p => latLinear r false p + v) '' B

/-- **A rotation-only congruence is a lattice congruence.**  The hypothesis `h` is a witness
`∃ r v, A = (fun p => latLinear r false p + v) '' B`: `A` is the image of `B` under `r`
rotations by 60° followed by the translation by `v`, with no reflection (`LatticeRotCongruent`,
the equivalence of the variant `universal`).  The conclusion is the weaker `LatticeCongruent` of
`Goal.lean`, whose witness may also reflect (`b = true`); the same `r` and `v` are passed with
`b = false`.  Role: wherever `LatticeCongruent` is a conclusion to be reached (the goal
`GoalEquivAt` of the variant `deterministic`), a rotation-only witness suffices; this is how
`universalGoalAt_goalEquivAt` turns the rotation goal into the deterministic goal.  (In a
minimality condition such as `MinimalTarget`, where `LatticeCongruent` is negated, the use goes
the other way: excluding every congruence excludes in particular the rotation-only ones.) -/
theorem LatticeRotCongruent.latticeCongruent {A B : Set Node} (h : LatticeRotCongruent A B) :
    LatticeCongruent A B := by
  obtain ⟨r, v, h⟩ := h
  exact ⟨r, false, v, h⟩

/-- The identity congruence. -/
theorem image_latLinear_zero (A : Set Node) :
    (fun p => latLinear 0 false p + (0 : Node)) '' A = A := by
  ext p
  simp [latLinear]

/-- **`LatticeRotCongruent` is reflexive**: `A` is its own image under the rotation by zero
(`image_latLinear_zero`) and the translation `0`.  So a shape is a representation of itself at
scale one, which is the witness the goals need when nothing has to move. -/
theorem latticeRotCongruent_refl (A : Set Node) : LatticeRotCongruent A A :=
  ⟨0, 0, (image_latLinear_zero A).symm⟩

/-- **The goal of the variant `universal` on a run, met at round `T`**: at `T` the occupied nodes
are a rotated translate of `scaledComplex s F` for some scale `s ≥ 1`, and they stay the same
from `T` on. -/
def UniversalGoalAt (c : ℕ → Set Node) (F : Set Node) (T : ℕ) : Prop :=
  (∃ s : ℕ, 1 ≤ s ∧ LatticeRotCongruent (c T) (scaledComplex s F)) ∧ ∀ t ≥ T, c t = c T

/-- **The goal of the variant `universal` on a run.** -/
-- problem: shape-formation-amoebots
def UniversalGoal (c : ℕ → Set Node) (F : Set Node) : Prop := ∃ T, UniversalGoalAt c F T

/-- `UniversalGoalAt` on an execution of the amoeba system. -/
def ExecUniversalGoalAt {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) (F : Set Node) (T : ℕ) : Prop :=
  UniversalGoalAt (fun t => occupiedSet e t) F T

/-- **The goal of the variant `universal` on an execution.** -/
def ExecUniversalGoal {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) (F : Set Node) : Prop :=
  ∃ T, ExecUniversalGoalAt e F T

/-- The rotation-only goal implies the goal of the variant `deterministic` (which also allows a
reflection). -/
theorem universalGoalAt_goalEquivAt {c : ℕ → Set Node} {F : Set Node} {T : ℕ}
    (h : UniversalGoalAt c F T) : GoalEquivAt c F T := by
  obtain ⟨⟨s, hs, hc⟩, hst⟩ := h
  exact ⟨⟨s, hs, hc.latticeCongruent⟩, hst⟩

/-- The closed complex of any `F` at scale one is `F`. -/
theorem scaledComplex_one (F : Set Node) : scaledComplex 1 F = F := by
  ext p
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, d, hd, j, hj, rfl⟩ | ⟨u, hu, d, hd, hd', i, j, hij, rfl⟩)
    · rwa [one_nsmul]
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · simpa using hu
      · simpa using hd
    · have : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using hu
      · simpa using hd
      · simpa using hd'
  · intro hp
    exact Or.inl ⟨p, hp, (one_nsmul p).symm⟩

/-! ## Faces and face shapes -/

/-- The **face** (lattice triangle) with corner `u` spanned by the directions `d` and `d + 1`. -/
def lattFace (u : Node) (d : ZMod 6) : Set Node := {u, u + dirVec d, u + dirVec (d + 1)}

/-- The nodes of the face `lattFace u d` are exactly its three corners: the corner `u` and the
two lattice neighbours `u + dirVec d` and `u + dirVec (d + 1)`. -/
theorem mem_lattFace {x u : Node} {d : ZMod 6} :
    x ∈ lattFace u d ↔ x = u ∨ x = u + dirVec d ∨ x = u + dirVec (d + 1) := by
  simp only [lattFace, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- A face is finite (three nodes), so a single face meets the finiteness field of `FaceShape`. -/
theorem lattFace_finite (u : Node) (d : ZMod 6) : (lattFace u d).Finite :=
  ((Set.finite_singleton _).insert _).insert _

/-- No direction vector is zero.  Together with cancellation of the node addition this gives
`ne_add_dirVec`, `u ≠ u + dirVec d`: the corner `u` of a face differs from each of the two
other corners.  (That the two other corners differ from each other, `hbc` in
`faceShape_rhombus`, is a separate `decide` fact.) -/
theorem dirVec_ne_zero : ∀ d : ZMod 6, dirVec d ≠ 0 := by decide

/-- Direction arithmetic: a step along `d + 1` is a step along `d` followed by one along
`d + 2`.  Used in `lattFace_adj` for the case `x = u + dirVec d`, `y = u + dirVec (d + 1)`,
with the witness direction `d + 2`. -/
theorem dirVec_succ_eq : ∀ d : ZMod 6, dirVec (d + 1) = dirVec d + dirVec (d + 2) := by decide

/-- Direction arithmetic: a step along `d` is a step along `d + 1` followed by one along
`d + 5`.  Used in `lattFace_adj` for the case `x = u + dirVec (d + 1)`, `y = u + dirVec d`,
with the witness direction `d + 5`. -/
theorem dirVec_pred_eq : ∀ d : ZMod 6, dirVec d = dirVec (d + 1) + dirVec (d + 5) := by decide

/-- Opposite directions cancel: `dirVec d + dirVec (d + 3) = 0`.  Used in `lattFace_adj` for
the two cases that go back to the corner `u`: from `x = u + dirVec d` (witness `d + 3`) and from
`x = u + dirVec (d + 1)` (witness `d + 1 + 3`), each one step in the opposite direction. -/
theorem dirVec_add_opp : ∀ d : ZMod 6, dirVec d + dirVec (d + 3) = 0 := by decide

/-- A node is not its own neighbour in any direction, `u ≠ u + dirVec d`; used to exhibit two
distinct shared nodes of the faces in `faceShape_lattFace` and `faceShape_rhombus`. -/
theorem ne_add_dirVec (u : Node) (d : ZMod 6) : u ≠ u + dirVec d := by
  intro h
  apply dirVec_ne_zero d
  have := congrArg (fun x => x - u) h
  simpa using this.symm

/-- Two distinct nodes of a face are neighbours. -/
theorem lattFace_adj {u x y : Node} {d : ZMod 6} (hx : x ∈ lattFace u d)
    (hy : y ∈ lattFace u d) (hxy : x ≠ y) : ∃ e : ZMod 6, y = x + dirVec e := by
  rw [mem_lattFace] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨d, rfl⟩
  · exact ⟨d + 1, rfl⟩
  · exact ⟨d + 3, by rw [add_assoc, dirVec_add_opp, add_zero]⟩
  · exact absurd rfl hxy
  · exact ⟨d + 2, by rw [add_assoc, ← dirVec_succ_eq]⟩
  · exact ⟨d + 1 + 3, by rw [add_assoc, dirVec_add_opp, add_zero]⟩
  · exact ⟨d + 5, by rw [add_assoc, ← dirVec_pred_eq]⟩
  · exact absurd rfl hxy

/-- `A` is a **face of** `F`: a lattice triangle contained in `F`. -/
def FaceOf (F A : Set Node) : Prop := ∃ (u : Node) (d : ZMod 6), A = lattFace u d ∧ A ⊆ F

/-- Two faces **share an edge**: they have two distinct nodes in common (adjacent in the dual
graph). -/
def ShareEdge (A B : Set Node) : Prop :=
  ∃ x y : Node, x ≠ y ∧ x ∈ A ∧ y ∈ A ∧ x ∈ B ∧ y ∈ B

/-- One step of the **dual graph** of `F`: two faces of `F` that share an edge. -/
def FaceStep (F A B : Set Node) : Prop := FaceOf F A ∧ FaceOf F B ∧ ShareEdge A B

/-- **`F` is a face shape** ([Derakhshandeh2016Universal] l. 348-356, "a connected set of
faces"): finite, with a face, every node on a face of `F`, and the faces of `F` connected through
shared edges.  Two triangles sharing only a node (`not_faceShape_bowtie`) and a single edge are
not face shapes. -/
def FaceShape (F : Set Node) : Prop :=
  F.Finite ∧ (∃ (u : Node) (d : ZMod 6), lattFace u d ⊆ F) ∧
    (∀ x ∈ F, ∃ (u : Node) (d : ZMod 6), x ∈ lattFace u d ∧ lattFace u d ⊆ F) ∧
    ∀ A B, FaceOf F A → FaceOf F B → Relation.ReflTransGen (FaceStep F) A B

/-- **The target of the variant `universal`**: a face shape that is its own minimal
representative (`MinimalTarget`, l. 521 of `Goal.lean`; minimality under every lattice
congruence implies it under rotations). -/
def UniversalTarget (F : Set Node) : Prop := FaceShape F ∧ MinimalTarget F

/-- A face shape whose faces all share an edge with one face `A` is face connected. -/
theorem faceConnected_of_hub {F A : Set Node} (hA : FaceOf F A)
    (h : ∀ X, FaceOf F X → ShareEdge A X) :
    ∀ X Y, FaceOf F X → FaceOf F Y → Relation.ReflTransGen (FaceStep F) X Y := by
  intro X Y hX hY
  have hXA : FaceStep F X A := by
    obtain ⟨x, y, hxy, h1, h2, h3, h4⟩ := h X hX
    exact ⟨hX, hA, x, y, hxy, h3, h4, h1, h2⟩
  exact (Relation.ReflTransGen.single hXA).tail ⟨hA, hY, h Y hY⟩

/-- **Sanity: one face is a face shape.** -/
theorem faceShape_lattFace (u : Node) (d : ZMod 6) : FaceShape (lattFace u d) := by
  refine ⟨lattFace_finite u d, ⟨u, d, subset_rfl⟩, fun x hx => ⟨u, d, hx, subset_rfl⟩,
    faceConnected_of_hub ⟨u, d, rfl, subset_rfl⟩ ?_⟩
  rintro X ⟨u', d', rfl, hX⟩
  have h1 : u' ∈ lattFace u' d' := mem_lattFace.mpr (Or.inl rfl)
  have h2 : u' + dirVec d' ∈ lattFace u' d' := mem_lattFace.mpr (Or.inr (Or.inl rfl))
  exact ⟨u', u' + dirVec d', ne_add_dirVec u' d', hX h1, hX h2, h1, h2⟩

/-- The face `lattFace 0 0` has the corners `(0, 0)`, `(1, 0)` and `(0, 1)`. -/
theorem mem_face00 {x : Node} : x ∈ lattFace 0 0 ↔ x = (0, 0) ∨ x = (1, 0) ∨ x = (0, 1) := by
  rw [mem_lattFace, show (0 : Node) + dirVec 0 = (1, 0) by decide,
    show (0 : Node) + dirVec (0 + 1) = (0, 1) by decide]
  rfl

/-- The face `lattFace 0 1` has the corners `(0, 0)`, `(0, 1)` and `(-1, 1)`; it shares the
edge `{(0, 0), (0, 1)}` with `lattFace 0 0`, which makes `rhombus` a face shape. -/
theorem mem_face01 {x : Node} : x ∈ lattFace 0 1 ↔ x = (0, 0) ∨ x = (0, 1) ∨ x = (-1, 1) := by
  rw [mem_lattFace, show (0 : Node) + dirVec 1 = (0, 1) by decide,
    show (0 : Node) + dirVec (1 + 1) = (-1, 1) by decide]
  rfl

/-- The face `lattFace 0 3` (the face opposite `lattFace 0 0` at the corner `(0, 0)`) has the
corners `(0, 0)`, `(-1, 0)` and `(0, -1)`; it meets `lattFace 0 0` only in `(0, 0)`, which makes
`bowtie` a counterexample to edge connectivity. -/
theorem mem_face03 {x : Node} : x ∈ lattFace 0 3 ↔ x = (0, 0) ∨ x = (-1, 0) ∨ x = (0, -1) := by
  rw [mem_lattFace, show (0 : Node) + dirVec 3 = (-1, 0) by decide,
    show (0 : Node) + dirVec (3 + 1) = (0, -1) by decide]
  rfl

/-- The **rhombus**: two faces sharing the edge `{(0,0), (0,1)}`. -/
def rhombus : Set Node := lattFace 0 0 ∪ lattFace 0 1

/-- The rhombus (`lattFace 0 0 ∪ lattFace 0 1`) has the four nodes `(0, 0)`, `(1, 0)`,
`(0, 1)`, `(-1, 1)`. -/
theorem mem_rhombus_iff {x : Node} :
    x ∈ rhombus ↔ x = (0, 0) ∨ x = (1, 0) ∨ x = (0, 1) ∨ x = (-1, 1) := by
  simp only [rhombus, Set.mem_union, mem_face00, mem_face01]
  tauto

/-- Every node of the rhombus lies on the face `lattFace 0 0` or is its fourth corner `(-1, 1)`.
This splits the case analysis of shared edges in `faceShape_rhombus`. -/
theorem mem_rhombus {x : Node} (hx : x ∈ rhombus) : x ∈ lattFace 0 0 ∨ x = (-1, 1) := by
  rw [mem_rhombus_iff] at hx
  rw [mem_face00]
  tauto

/-- **Sanity: the rhombus is a face shape.** -/
theorem faceShape_rhombus : FaceShape rhombus := by
  refine ⟨(lattFace_finite 0 0).union (lattFace_finite 0 1), ⟨0, 0, Set.subset_union_left⟩,
    ?_, faceConnected_of_hub ⟨0, 0, rfl, Set.subset_union_left⟩ ?_⟩
  · rintro x (hx | hx)
    · exact ⟨0, 0, hx, Set.subset_union_left⟩
    · exact ⟨0, 1, hx, Set.subset_union_right⟩
  · rintro X ⟨u, d, rfl, hX⟩
    have ha : u ∈ lattFace u d := mem_lattFace.mpr (Or.inl rfl)
    have hb : u + dirVec d ∈ lattFace u d := mem_lattFace.mpr (Or.inr (Or.inl rfl))
    have hc : u + dirVec (d + 1) ∈ lattFace u d := mem_lattFace.mpr (Or.inr (Or.inr rfl))
    have hab : u ≠ u + dirVec d := ne_add_dirVec u d
    have hac : u ≠ u + dirVec (d + 1) := ne_add_dirVec u (d + 1)
    have hbc : u + dirVec d ≠ u + dirVec (d + 1) := fun h =>
      (show ∀ d : ZMod 6, dirVec d ≠ dirVec (d + 1) by decide) d (add_left_cancel h)
    rcases mem_rhombus (hX ha) with hA | hA <;> rcases mem_rhombus (hX hb) with hB | hB <;>
      rcases mem_rhombus (hX hc) with hC | hC
    · exact ⟨_, _, hab, hA, hB, ha, hb⟩
    · exact ⟨_, _, hab, hA, hB, ha, hb⟩
    · exact ⟨_, _, hac, hA, hC, ha, hc⟩
    · exact absurd (hB.trans hC.symm) hbc
    · exact ⟨_, _, hbc, hB, hC, hb, hc⟩
    · exact absurd (hA.trans hC.symm) hac
    · exact absurd (hA.trans hB.symm) hab
    · exact absurd (hA.trans hB.symm) hab

/-- The **bowtie**: two faces sharing only the node `(0,0)`. -/
def bowtie : Set Node := lattFace 0 0 ∪ lattFace 0 3

/-- **A dual-graph step out of the face `lattFace 0 0` stays inside it**: if a face `X` of the
bowtie lies in `lattFace 0 0` and a face `Y` of the bowtie shares an edge with `X`, then `Y`
lies in `lattFace 0 0` too.  The two faces of the bowtie meet only in the node `(0, 0)`, so the
two distinct shared nodes of a shared edge cannot be the ones that cross over.  This is the
induction step of `not_faceShape_bowtie`. -/
theorem bowtie_step {X Y : Set Node} (hX : X ⊆ lattFace 0 0) (h : FaceStep bowtie X Y) :
    Y ⊆ lattFace 0 0 := by
  obtain ⟨-, ⟨u, d, rfl, hY⟩, x, y, hxy, hxX, hyX, hxY, hyY⟩ := h
  intro z hz
  by_contra hzA
  have hzB : z = (-1, 0) ∨ z = (0, -1) := by
    rcases hY hz with h | h
    · exact absurd h hzA
    · rcases mem_face03.mp h with h | h | h
      · exact absurd (h ▸ mem_face00.mpr (Or.inl rfl)) hzA
      · exact Or.inl h
      · exact Or.inr h
  obtain ⟨w, hwY, hw⟩ : ∃ w ∈ lattFace u d, w = (1, 0) ∨ w = (0, 1) := by
    rcases mem_face00.mp (hX hxX) with hx | hx
    · rcases mem_face00.mp (hX hyX) with hy | hy
      · exact absurd (hx.trans hy.symm) hxy
      · exact ⟨y, hyY, hy⟩
    · exact ⟨x, hxY, hx⟩
  have hwz : w ≠ z := by
    rintro rfl
    exact hzA (hw.elim (fun h => h ▸ mem_face00.mpr (Or.inr (Or.inl rfl)))
      (fun h => h ▸ mem_face00.mpr (Or.inr (Or.inr rfl))))
  obtain ⟨e, he⟩ := lattFace_adj hwY hz hwz
  rcases hw with rfl | rfl <;> rcases hzB with rfl | rfl <;> revert he <;> revert e <;> decide

/-- **Sanity: two faces sharing only a node are not a face shape** (they are node connected, so
`BaseShape`'s `ConnectedShape` would accept them). -/
theorem not_faceShape_bowtie : ¬ FaceShape bowtie := by
  rintro ⟨-, -, -, hconn⟩
  have hA : FaceOf bowtie (lattFace 0 0) := ⟨0, 0, rfl, Set.subset_union_left⟩
  have hB : FaceOf bowtie (lattFace 0 3) := ⟨0, 3, rfl, Set.subset_union_right⟩
  have key : ∀ Y, Relation.ReflTransGen (FaceStep bowtie) (lattFace 0 0) Y →
      Y ⊆ lattFace 0 0 := by
    intro Y h
    induction h with
    | refl => exact subset_rfl
    | tail _ hst ih => exact bowtie_step ih hst
  have h := key _ (hconn _ _ hA hB) (mem_face03.mpr (Or.inr (Or.inl rfl)))
  rcases mem_face00.mp h with h | h | h <;> exact absurd h (by decide)

/-! ## Parity of the face and the rhombus (used for their minimality) -/

/-- **Parity of the face**: two nodes of `lattFace 0 0` that differ by an even vector `2 • w`
are equal.  Not used in this file; it is the hypothesis `hpar` of `minimalTarget_of_parity`
(`Assemble/Matter/Assumptions/Goal/ShapeFormationAmoebots/Universal.lean`), which gives
`minimalTarget_face : MinimalTarget (lattFace 0 0)`: a scale `s ≥ 2` of a shape with an edge
holds two nodes `2 • dirVec d` apart, and a lattice congruence keeps that. -/
theorem parity_face00 :
    ∀ x ∈ lattFace 0 0, ∀ y ∈ lattFace 0 0, ∀ w : Node, x = y + 2 • w → x = y := by
  intro x hx y hy w h
  rw [mem_face00] at hx hy
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at h1 h2 <;>
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at h1 h2 <;> first | rfl | (exfalso; omega)

/-- **Parity of the rhombus**: two nodes of the rhombus that differ by an even vector `2 • w`
are equal.  Not used in this file; as for `parity_face00`, it is the hypothesis of
`minimalTarget_of_parity` that gives `minimalTarget_rhombus : MinimalTarget rhombus`
(`Assemble/Matter/Assumptions/Goal/ShapeFormationAmoebots/Universal.lean`). -/
theorem parity_rhombus :
    ∀ x ∈ rhombus, ∀ y ∈ rhombus, ∀ w : Node, x = y + 2 • w → x = y := by
  intro x hx y hy w h
  rw [mem_rhombus_iff] at hx hy
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at h1 h2 <;>
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at h1 h2 <;> first | rfl | (exfalso; omega)

/-! ## The triangle start -/

/-- The nodes of a **triangle start**: the side-`m` triangle `{x, y ≥ 0, x + y < m}` and the
first `j` nodes of its next row `x + y = m` (the last row possibly incomplete, l. 322-326). -/
def triRows (m j : ℕ) : Set Node :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 < m} ∪
    {p | 0 ≤ p.1 ∧ p.1 < j ∧ 0 ≤ p.2 ∧ p.1 + p.2 = m}

/-- **The start of the variant `universal`**: every particle contracted (engine finding E3), and
the occupied nodes a rotated translate of a triangle with its last row possibly incomplete
([Derakhshandeh2016Universal] p. 291, l. 322-326). -/
def TriangleStart (w : MatterInstance) : Prop :=
  (∀ i, (w.init i).tail = none) ∧
    ∃ (r : Fin 6) (v : Node) (m j : ℕ), j ≤ m + 1 ∧
      w.occupied = (fun p => latLinear r false p + v) '' triRows m j

/-- The side-2 triangle with an empty last row (`m = 2`, `j = 0`) is the single face
`lattFace 0 0`: the three nodes `(0, 0)`, `(1, 0)`, `(0, 1)`.  So this triangle start occupies
exactly one face (smaller starts such as `triRows 1 0`, one node, fill no face). -/
theorem triRows_two_zero : triRows 2 0 = lattFace 0 0 := by
  ext ⟨x, y⟩
  simp only [triRows, Set.mem_union, Set.mem_ofPred_eq, mem_face00, Prod.mk.injEq,
    Nat.cast_ofNat, Nat.cast_zero]
  constructor <;> intro h <;> omega

/-! ## The side-2 triangle is simply connected -/

/-- A face is connected: in the induced lattice graph the two other corners `(1, 0)` and
`(0, 1)` of `lattFace 0 0` are adjacent to the corner `(0, 0)`. -/
theorem face00_connected : ConnectedShape (lattFace 0 0) := by
  have hc : ((0, 0) : Node) ∈ lattFace 0 0 := mem_face00.mpr (Or.inl rfl)
  have hreach : ∀ v : lattFace 0 0, (induced (lattFace 0 0)).Reachable ⟨(0, 0), hc⟩ v := by
    rintro ⟨v, hv⟩
    rcases mem_face00.mp hv with rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      show lattice.Adj (0, 0) (1, 0)
      exact ⟨0, by decide⟩
    · refine SimpleGraph.Adj.reachable ?_
      show lattice.Adj (0, 0) (0, 1)
      exact ⟨1, by decide⟩
  exact SimpleGraph.Connected.mk (preconnected := fun u v => (hreach u).symm.trans (hreach v))
    (nonempty := ⟨⟨(0, 0), hc⟩⟩)

/-- Off a row of `S`, a node reaches every node east of it outside `S`. -/
theorem reach_east_off {S : Set Node} {b : ℤ} (hS : ∀ p ∈ S, p.2 ≠ b) {a : ℤ} (k : ℕ)
    (h₁ : (a, b) ∉ S) (h₂ : (a + k, b) ∉ S) :
    (lattice.induce Sᶜ).Reachable ⟨(a, b), h₁⟩ ⟨(a + k, b), h₂⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (a + k, b) ∉ S := fun h => hS _ h rfl
    refine (ih hk).trans (SimpleGraph.Adj.reachable ?_)
    show lattice.Adj (a + k, b) (a + ((k + 1 : ℕ) : ℤ), b)
    exact ⟨0, by simp [dirVec]; ring⟩

/-- A shape on the rows `0` and `1` encloses no hole. -/
theorem not_isHoleNode_rows01 {S : Set Node} (hS : ∀ p ∈ S, p.2 = 0 ∨ p.2 = 1) (x : Node) :
    ¬ IsHoleNode S x := by
  rintro ⟨hx, hfin⟩
  obtain ⟨a, b⟩ := x
  obtain ⟨b', hb', h', hreach⟩ : ∃ b' : ℤ, ∃ _ : (∀ p ∈ S, p.2 ≠ b'), ∃ h' : (a, b') ∉ S,
      (lattice.induce Sᶜ).Reachable ⟨(a, b), hx⟩ ⟨(a, b'), h'⟩ := by
    by_cases hb0 : b = 0
    · subst hb0
      have hoff : ∀ p ∈ S, p.2 ≠ -1 := fun p hp => by rcases hS p hp with h | h <;> omega
      refine ⟨-1, hoff, fun h => hoff _ h rfl, SimpleGraph.Adj.reachable ?_⟩
      show lattice.Adj (a, 0) (a, -1)
      exact ⟨4, by simp [dirVec]⟩
    · by_cases hb1 : b = 1
      · subst hb1
        have hoff : ∀ p ∈ S, p.2 ≠ 2 := fun p hp => by rcases hS p hp with h | h <;> omega
        refine ⟨2, hoff, fun h => hoff _ h rfl, SimpleGraph.Adj.reachable ?_⟩
        show lattice.Adj (a, 1) (a, 2)
        exact ⟨1, by simp [dirVec]⟩
      · exact ⟨b, fun p hp => by rcases hS p hp with h | h <;> omega, hx,
          SimpleGraph.Reachable.refl _⟩
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((a + k, b') : Node)) _ _ hfin
  · intro i j hij
    simpa using hij
  · intro k
    have hk : (a + k, b') ∉ S := fun h => hb' _ h rfl
    exact ⟨hx, hk, hreach.trans (reach_east_off hb' k h' hk)⟩

/-- **Sanity: the one-face shape is simply connected** — it is connected (`face00_connected`)
and encloses no empty node, because `not_isHoleNode_rows01` shows that a shape on the two rows
`0` and `1` leaves a path to infinity from every empty node.  With `triRows_two_zero` this is
the shape of the triangle start `triRows 2 0` (side 2, empty last row). -/
theorem face00_simplyConnected : SimplyConnectedShape (lattFace 0 0) := by
  refine ⟨face00_connected, not_isHoleNode_rows01 ?_⟩
  intro p hp
  rcases mem_face00.mp hp with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end MobilityMatters.Survey.ShapeFormationAmoebots
