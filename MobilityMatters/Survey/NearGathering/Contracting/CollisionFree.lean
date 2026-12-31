module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# The collision-free protocol `P^cl` of [Castenow2022Unifying]

Hub task 6833, step S3 of the plan in `Survey/NearGathering/SsyncDisorientedModel.lean` (hub task
6827, contract approved by the coordinator on 23 Dec 2026).  Algorithms 1 and 2 (p. 23:14) turn a
protocol `P_τ`, in which no robot goes farther than `τ/2`, into a protocol `P^cl` in which distinct
robots get distinct end points.  This is a part of the proof of Theorem 18 (pp. 23:13, 23:42).  **No
survey row is proved here.**

| source | Lean name | status |
|---|---|---|
| the collision vector `collvec_i`, p. 23:13 | `collvec` | DEFINED |
| Algorithm 1, line 1: `R_i` | `nearby` | DEFINED |
| Algorithm 2: the collision points `C_i` | `collisionPoints` | DEFINED |
| Algorithm 1, line 3: `d_i` | `collDist` | DEFINED |
| the minimum of line 3 is attained and positive | `exists_collDist_eq`, `collDist_pos` | PROVED |
| Algorithm 1: the end point | `dest` | DEFINED |
| line 4: it is the point of `collvec_i` at the stated distance from the target | `dest_mem_collvec`, `dist_dest`, `eq_dest_of_dist` | PROVED |
| Lemma 36, p. 23:38 | `dest_ne_of_not_collinear` | PROVED |
| Lemma 36 as its proof words it, p. 23:40 | `dest_ne_of_inter_eq_singleton` | PROVED for a robot that moves (remark 3) |
| Lemma 37, p. 23:38 (proof p. 23:41) | `dest_ne_of_target_ne` | PROVED |
| Lemma 38, p. 23:38 (proof p. 23:41) | `dest_ne_of_target_eq` | PROVED |
| Lemma 39, p. 23:38 (proof p. 23:42) | `dest_ne_position` | PROVED |
| Lemma 40, p. 23:38, one round, any set of active robots | `round_injective`, `dest_injOn` | PROVED |
| the robot goes at least `1 - ε` of its way (used in Lemma 42, p. 23:42) | `le_dist_dest` | PROVED |
| the end point depends only on the robots within `τ` | `dest_congr` | PROVED |
| the end point commutes with isometries | `dest_map` | PROVED |
| Algorithm 3 and Lemma 35 (the view `V + τ` suffices for the targets) | none | NOT STATED (S2) |
| Lemma 42 and Lemma 43 | none | NOT STATED |

## Setting

* `S` is the finite set of the positions of the robots.  Robots have distinct positions before the
  round, so a robot is named by its position `p ∈ S`, and `T p` is its target under `P_τ`.
* `T` is an arbitrary function.  The lemmas use one property of `P_τ` only: `dist p (T p) ≤ τ/2` for
  every robot (Algorithm 3, second conditional).
* `0 < τ` and `0 < ε < 1/2`, as in Theorem 18.
* The paper works in `ℝ^d`; the lemmas hold in every real normed space, so in the plane
  `Plane.P` in particular.
* Lemma 40 is stated for one round; the induction over the rounds belongs to the assembly (S5).
  In `round_injective` all robots use the same `S` and `T`; `dest_congr` replaces them by what the
  single robot sees.
* "Not collinear" says that the four end points of the two vectors do not lie on one line.

## Remarks on the source text (no counterexample is claimed)

1. Line 4 of Algorithm 2 tests `p_k ∈ collvec_k`, which always holds.  Read as `collvec_i`, as the
   text on p. 23:14 and Lemma 39 need (remark 3 of the model file).
2. If the target of a robot under `P_τ` is its own position, line 3 of Algorithm 1 takes the minimum
   of an empty set.  Here the robot stays (`dest_of_static`; remark 5 of the model file).
3. The proof of Lemma 36 states `target^cl_i ≠ I` for every single common point `I` of two collision
   vectors.  A robot that stays by remark 2 may stand on the vector of another robot; then `I` is
   its own position.  So `dest_ne_of_inter_eq_singleton` has the hypothesis `p ≠ T p`.  Lemma 36
   itself needs no such hypothesis: the vector of a robot that stays is collinear with every vector
   it meets.  Lemmas 37 to 40 hold for robots that stay too: the other robot avoids their
   position by Lemma 39.
4. The proof of Lemma 38 shows `c_i = c_k` for the nearest collision points.  One half is enough and
   is what is proved here: the nearest collision point of the farther robot is also a collision
   point of the nearer one, so `d_i ≤ d_k` while `|collvec_i| < |collvec_k|`.
-/

namespace MobilityMatters.Survey.NearGathering.Contracting.CollisionFree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## The protocol -/

/-- The **collision vector** `collvec_p`: the segment from the position `p` of a robot to its
potential target point `T p`. -/
def collvec (T : E → E) (p : E) : Set E := segment ℝ p (T p)

/-- Line 1 of Algorithm 1: the robots within distance `τ` of `p` (with `p` itself). -/
def nearby (τ : ℝ) (S : Set E) (p : E) : Set E := {q | q ∈ S ∧ dist q p ≤ τ}

/-- **Algorithm 2**, the collision points on `collvec_p`.  For every robot `q` within `τ`: its
position, if it lies on `collvec_p` (line 4, read with `collvec_i`); its potential target, if it
lies on `collvec_p`; and an intersection of `collvec_q` with `collvec_p`, if the two vectors are
not collinear. -/
def collisionPoints (τ : ℝ) (S : Set E) (T : E → E) (p : E) : Set E :=
  {c | ∃ q ∈ nearby τ S p, (c = q ∧ q ∈ collvec T p) ∨ (c = T q ∧ T q ∈ collvec T p) ∨
    (¬ Collinear ℝ ({p, T p, q, T q} : Set E) ∧ c ∈ collvec T q ∧ c ∈ collvec T p)}

/-- Line 3 of Algorithm 1: the least distance `d_p` between the potential target `T p` and a
collision point other than `T p`. -/
noncomputable def collDist (τ : ℝ) (S : Set E) (T : E → E) (p : E) : ℝ :=
  sInf ((fun c => dist c (T p)) '' (collisionPoints τ S T p \ {T p}))

/-- **Algorithm 1**, the end point of the robot at `p` in `P^cl`: the point of `collvec_p` at
distance `d_p · ε · (2/τ) · |collvec_p|` from `T p` (`dist_dest`, `dest_mem_collvec`,
`eq_dest_of_dist`).  A robot with `T p = p` stays (`dest_of_static`). -/
noncomputable def dest (τ ε : ℝ) (S : Set E) (T : E → E) (p : E) : E :=
  AffineMap.lineMap (T p) p (collDist τ S T p * ε * (2 / τ))

/-! ## Collision vectors -/

section Vectors

variable {T : E → E} {p q x : E}

theorem mem_collvec_iff : x ∈ collvec T p ↔
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ AffineMap.lineMap (T p) p u = x := by
  unfold collvec
  rw [segment_symm, segment_eq_image_lineMap]
  simp only [Set.mem_image, Set.mem_Icc, and_assoc]

theorem left_mem_collvec (T : E → E) (p : E) : p ∈ collvec T p := left_mem_segment ℝ _ _

theorem target_mem_collvec (T : E → E) (p : E) : T p ∈ collvec T p := right_mem_segment ℝ _ _

theorem dist_add_of_mem_collvec (h : x ∈ collvec T p) :
    dist p x + dist x (T p) = dist p (T p) := dist_add_dist_of_mem_segment h

/-- Two robots whose collision vectors meet are within `τ` of each other. -/
theorem dist_le_of_meet {τ : ℝ} (hp : dist p (T p) ≤ τ / 2) (hq : dist q (T q) ≤ τ / 2)
    (hxp : x ∈ collvec T p) (hxq : x ∈ collvec T q) : dist q p ≤ τ := by
  have h1 := dist_add_of_mem_collvec hxp
  have h2 := dist_add_of_mem_collvec hxq
  have h3 := dist_triangle_right q p x
  have h4 : 0 ≤ dist x (T p) := dist_nonneg
  have h5 : 0 ≤ dist x (T q) := dist_nonneg
  linarith

/-- The points of the line through `a` and `b`. -/
theorem mem_line_iff {a b y : E} :
    y ∈ line[ℝ, a, b] ↔ ∃ r : ℝ, AffineMap.lineMap a b r = y := by
  constructor
  · intro h
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair ℝ a b),
      direction_affineSpan, mem_vectorSpan_pair_rev] at h
    obtain ⟨r, hr⟩ := h
    exact ⟨r, by rw [AffineMap.lineMap_apply, hr, vsub_vadd]⟩
  · rintro ⟨r, rfl⟩
    exact AffineMap.lineMap_mem_affineSpan_pair r a b

/-- Points of one line are collinear. -/
theorem collinear_of_subset_line {s : Set E} {a b : E}
    (h : ∀ y ∈ s, y ∈ line[ℝ, a, b]) : Collinear ℝ s := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, fun y hy => ?_⟩
  obtain ⟨r, rfl⟩ := mem_line_iff.1 (h y hy)
  exact ⟨r, AffineMap.lineMap_apply _ _ _⟩

theorem mem_line_of_mem_collvec (h : x ∈ collvec T p) : x ∈ line[ℝ, p, T p] :=
  (mem_segment_iff_wbtw.1 h).mem_affineSpan

/-- If the vectors of `p` and `q` are not collinear and meet, then the target of `p` is not its
position. -/
theorem ne_target_of_not_collinear (h : ¬ Collinear ℝ ({p, T p, q, T q} : Set E))
    (hxp : x ∈ collvec T p) (hxq : x ∈ collvec T q) : p ≠ T p := by
  intro hs
  apply h
  have hx : x = p := by
    unfold collvec at hxp
    rw [← hs, segment_same] at hxp
    exact hxp
  subst hx
  apply collinear_of_subset_line (a := q) (b := T q)
  have hm := mem_line_of_mem_collvec hxq
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact hm
  · rw [← hs]; exact hm
  · exact left_mem_affineSpan_pair ℝ _ _
  · exact right_mem_affineSpan_pair ℝ _ _

/-- Two collision vectors that are not collinear meet in at most one point. -/
theorem meet_unique (h : ¬ Collinear ℝ ({p, T p, q, T q} : Set E)) {c c' : E}
    (hp : c ∈ collvec T p) (hq : c ∈ collvec T q) (hp' : c' ∈ collvec T p)
    (hq' : c' ∈ collvec T q) : c = c' := by
  by_contra hne
  apply h
  have key : ∀ r : E, c ∈ collvec T r → c' ∈ collvec T r →
      r ∈ line[ℝ, c, c'] ∧ T r ∈ line[ℝ, c, c'] := by
    intro r h1 h2
    have hc : Collinear ℝ ({c, c', r, T r} : Set E) := by
      apply collinear_of_subset_line (a := r) (b := T r)
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact mem_line_of_mem_collvec h1
      · exact mem_line_of_mem_collvec h2
      · exact left_mem_affineSpan_pair ℝ _ _
      · exact right_mem_affineSpan_pair ℝ _ _
    exact ⟨hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne,
      hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne⟩
  apply collinear_of_subset_line (a := c) (b := c')
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact (key _ hp hp').1
  · exact (key _ hp hp').2
  · exact (key _ hq hq').1
  · exact (key _ hq hq').2

end Vectors

/-! ## Collision points and the distance `d_p` -/

section Points

variable {τ ε : ℝ} {S : Set E} {T : E → E} {p q x c : E}

theorem collisionPoints_subset : collisionPoints τ S T p ⊆ collvec T p := by
  rintro c ⟨q, -, ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨-, -, h⟩⟩ <;> exact h

/-- Finitely many robots give finitely many collision points. -/
theorem collisionPoints_finite (hS : S.Finite) : (collisionPoints τ S T p).Finite := by
  have hsub : collisionPoints τ S T p ⊆ ⋃ q ∈ S, ({q} ∪ {T q} ∪
      {c | ¬ Collinear ℝ ({p, T p, q, T q} : Set E) ∧ c ∈ collvec T q ∧ c ∈ collvec T p}) := by
    rintro c ⟨q, hq, h⟩
    refine Set.mem_biUnion hq.1 ?_
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | h
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr h
  refine (hS.biUnion fun q _ => ?_).subset hsub
  refine ((Set.finite_singleton _).union (Set.finite_singleton _)).union ?_
  apply Set.Subsingleton.finite
  rintro a ⟨hn, ha, ha'⟩ b ⟨-, hb, hb'⟩
  exact meet_unique hn ha' ha hb' hb

theorem collDist_nonneg : 0 ≤ collDist τ S T p := by
  apply Real.sInf_nonneg
  rintro _ ⟨c, -, rfl⟩
  exact dist_nonneg

theorem collDist_le (hc : c ∈ collisionPoints τ S T p) (hne : c ≠ T p) :
    collDist τ S T p ≤ dist c (T p) := by
  refine csInf_le ⟨0, ?_⟩ ⟨c, ⟨hc, hne⟩, rfl⟩
  rintro _ ⟨c, -, rfl⟩
  exact dist_nonneg

/-- The robot's own position is a collision point. -/
theorem self_mem_collisionPoints (hτ : 0 < τ) (hp : p ∈ S) : p ∈ collisionPoints τ S T p :=
  ⟨p, ⟨hp, by rw [dist_self]; exact hτ.le⟩, Or.inl ⟨rfl, left_mem_collvec T p⟩⟩

/-- `d_p ≤ |collvec_p|`. -/
theorem collDist_le_length (hτ : 0 < τ) (hp : p ∈ S) (hm : p ≠ T p) :
    collDist τ S T p ≤ dist p (T p) := collDist_le (self_mem_collisionPoints hτ hp) hm

/-- The minimum in line 3 of Algorithm 1 is attained. -/
theorem exists_collDist_eq (hτ : 0 < τ) (hS : S.Finite) (hp : p ∈ S) (hm : p ≠ T p) :
    ∃ c ∈ collisionPoints τ S T p, c ≠ T p ∧ dist c (T p) = collDist τ S T p := by
  have hne : ((fun c => dist c (T p)) '' (collisionPoints τ S T p \ {T p})).Nonempty :=
    ⟨_, p, ⟨self_mem_collisionPoints hτ hp, hm⟩, rfl⟩
  obtain ⟨c, ⟨h1, h2⟩, h3⟩ :=
    hne.csInf_mem (((collisionPoints_finite hS).subset Set.sdiff_subset).image _)
  exact ⟨c, h1, h2, h3⟩

/-- `d_p > 0`. -/
theorem collDist_pos (hτ : 0 < τ) (hS : S.Finite) (hp : p ∈ S) (hm : p ≠ T p) :
    0 < collDist τ S T p := by
  obtain ⟨c, -, h2, h3⟩ := exists_collDist_eq hτ hS hp hm
  rw [← h3]
  exact dist_pos.2 h2

/-! ## The end point -/

/-- A robot whose potential target is its own position stays. -/
theorem dest_of_static (h : T p = p) : dest τ ε S T p = p := by
  unfold dest
  rw [h, AffineMap.lineMap_same_apply]

/-- Line 4 of Algorithm 1: the distance of the end point to the potential target. -/
theorem dist_dest (hτ : 0 < τ) (hε : 0 < ε) :
    dist (dest τ ε S T p) (T p) = collDist τ S T p * ε * (2 / τ) * dist p (T p) := by
  unfold dest
  rw [dist_lineMap_left, Real.norm_of_nonneg, dist_comm (T p) p]
  have := collDist_nonneg (τ := τ) (S := S) (T := T) (p := p)
  positivity

/-- The fraction of `collvec_p` that the robot leaves out is at most `ε`. -/
theorem factor_le (hτ : 0 < τ) (hε : 0 < ε) (hp : p ∈ S) (hT : dist p (T p) ≤ τ / 2)
    (hm : p ≠ T p) : collDist τ S T p * ε * (2 / τ) ≤ ε := by
  have h1 := (collDist_le_length (T := T) hτ hp hm).trans hT
  have h2 : collDist τ S T p * (2 / τ) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hτ]; linarith
  nlinarith

/-- The end point lies on the collision vector. -/
theorem dest_mem_collvec (hτ : 0 < τ) (hε : 0 < ε) (hε' : ε < 1 / 2) (hp : p ∈ S)
    (hT : dist p (T p) ≤ τ / 2) : dest τ ε S T p ∈ collvec T p := by
  by_cases hm : p = T p
  · rw [dest_of_static hm.symm]; exact left_mem_collvec T p
  · have h0 := collDist_nonneg (τ := τ) (S := S) (T := T) (p := p)
    exact mem_collvec_iff.2 ⟨_, by positivity,
      (factor_le hτ hε hp hT hm).trans (by linarith), rfl⟩

/-- The end point is the only point of `collvec_p` at the distance of line 4. -/
theorem eq_dest_of_dist (hx : x ∈ collvec T p)
    (hd : dist x (T p) = collDist τ S T p * ε * (2 / τ) * dist p (T p)) :
    x = dest τ ε S T p := by
  obtain ⟨u, h0, -, rfl⟩ := mem_collvec_iff.1 hx
  by_cases hm : p = T p
  · rw [dest_of_static hm.symm, ← hm, AffineMap.lineMap_same_apply]
  · rw [dist_lineMap_left, Real.norm_of_nonneg h0, dist_comm (T p) p] at hd
    rw [mul_right_cancel₀ (dist_pos.2 hm).ne' hd, dest]

/-- The end point is at distance at most `ε · d_p` from the potential target. -/
theorem dist_dest_le (hτ : 0 < τ) (hε : 0 < ε) (hT : dist p (T p) ≤ τ / 2) :
    dist (dest τ ε S T p) (T p) ≤ ε * collDist τ S T p := by
  rw [dist_dest hτ hε]
  have h0 := collDist_nonneg (τ := τ) (S := S) (T := T) (p := p)
  have h2 : 2 / τ * dist p (T p) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hτ]; linarith
  have h3 : 0 ≤ collDist τ S T p * ε := by positivity
  nlinarith

/-- A robot that moves does not reach its potential target. -/
theorem dest_ne_target (hτ : 0 < τ) (hε : 0 < ε) (hS : S.Finite) (hp : p ∈ S)
    (hm : p ≠ T p) : dest τ ε S T p ≠ T p := by
  have h1 := collDist_pos hτ hS hp hm
  have h2 := dist_pos.2 hm
  apply dist_pos.1
  rw [dist_dest hτ hε]
  positivity

/-- The robot goes at least the fraction `1 - ε` of its way under `P_τ`. -/
theorem le_dist_dest (hτ : 0 < τ) (hε : 0 < ε) (hε' : ε < 1 / 2) (hp : p ∈ S)
    (hT : dist p (T p) ≤ τ / 2) :
    (1 - ε) * dist p (T p) ≤ dist p (dest τ ε S T p) := by
  by_cases hm : p = T p
  · rw [← hm, dist_self, mul_zero]; exact dist_nonneg
  · have h1 := dist_add_of_mem_collvec (dest_mem_collvec hτ hε hε' hp hT)
    have h2 := dist_dest_le (S := S) hτ hε hT
    have h3 := collDist_le_length (T := T) hτ hp hm
    nlinarith

/-- A robot that moves does not stop at a collision point. -/
theorem dest_notMem_collisionPoints (hτ : 0 < τ) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hS : S.Finite) (hp : p ∈ S) (hT : dist p (T p) ≤ τ / 2) (hm : p ≠ T p) :
    dest τ ε S T p ∉ collisionPoints τ S T p := by
  intro h
  have h1 := collDist_le h (dest_ne_target hτ hε hS hp hm)
  have h2 := dist_dest_le (S := S) hτ hε hT
  have h3 := collDist_pos hτ hS hp hm
  nlinarith

end Points

/-! ## Lemmas 36 to 40 -/

section Lemmas

variable {τ ε : ℝ} {S : Set E} {T : E → E} {p q x : E}

/-- **Lemma 36**, p. 23:38.  No robot moves to an intersection point of its collision vector with
a collision vector that is not collinear to it. -/
theorem dest_ne_of_not_collinear (hτ : 0 < τ) (hε : 0 < ε) (hε' : ε < 1 / 2) (hS : S.Finite)
    (hT : ∀ r ∈ S, dist r (T r) ≤ τ / 2) (hp : p ∈ S) (hq : q ∈ S)
    (hn : ¬ Collinear ℝ ({p, T p, q, T q} : Set E))
    (hxp : x ∈ collvec T p) (hxq : x ∈ collvec T q) : dest τ ε S T p ≠ x := by
  rintro rfl
  exact dest_notMem_collisionPoints hτ hε hε' hS hp (hT p hp)
    (ne_target_of_not_collinear hn hxp hxq)
    ⟨q, ⟨hq, dist_le_of_meet (hT p hp) (hT q hq) hxp hxq⟩, Or.inr (Or.inr ⟨hn, hxq, hxp⟩)⟩

/-- **Lemma 36** as its proof words it: if two collision vectors meet in a single point, collinear
or not, a robot that moves does not stop there. -/
theorem dest_ne_of_inter_eq_singleton (hτ : 0 < τ) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hS : S.Finite) (hT : ∀ r ∈ S, dist r (T r) ≤ τ / 2) (hp : p ∈ S) (hq : q ∈ S)
    (hm : p ≠ T p) (hx : collvec T p ∩ collvec T q = {x}) : dest τ ε S T p ≠ x := by
  have hxx : x ∈ collvec T p ∩ collvec T q := by rw [hx]; exact rfl
  obtain ⟨hxp, hxq⟩ := hxx
  by_cases hn : Collinear ℝ ({p, T p, q, T q} : Set E)
  swap
  · exact dest_ne_of_not_collinear hτ hε hε' hS hT hp hq hn hxp hxq
  intro hd
  have hnear : q ∈ nearby τ S p := ⟨hq, dist_le_of_meet (hT p hp) (hT q hq) hxp hxq⟩
  have hnot := dest_notMem_collisionPoints hτ hε hε' hS hp (hT p hp) hm
  rw [hd] at hnot
  have hxT : x ≠ T p := hd ▸ dest_ne_target hτ hε hS hp hm
  have hxP : x ≠ p := fun h => hnot (by rw [h]; exact self_mem_collisionPoints hτ hp)
  have hxQ : x ≠ q := fun h => hnot ⟨q, hnear, Or.inl ⟨h, h ▸ hxp⟩⟩
  have hxTQ : x ≠ T q := fun h => hnot ⟨q, hnear, Or.inr (Or.inl ⟨h, h ▸ hxp⟩)⟩
  obtain ⟨a, ha⟩ := mem_line_iff.1
    (hn.mem_affineSpan_of_mem_of_ne (p₁ := T p) (p₂ := p) (p₃ := q)
      (by simp) (by simp) (by simp) hm.symm)
  obtain ⟨b, hb⟩ := mem_line_iff.1
    (hn.mem_affineSpan_of_mem_of_ne (p₁ := T p) (p₂ := p) (p₃ := T q)
      (by simp) (by simp) (by simp) hm.symm)
  obtain ⟨s, hs0, hs1, hs⟩ := mem_collvec_iff.1 hxp
  obtain ⟨r, hr0, hr1, hr⟩ := mem_collvec_iff.1 hxq
  have comp : ∀ u : ℝ, AffineMap.lineMap (T q) q u =
      AffineMap.lineMap (T p) p (b + u * (a - b)) := by
    intro u
    rw [← hb, ← ha]
    simp only [AffineMap.lineMap_apply_module]
    module
  have inj := AffineMap.lineMap_injective ℝ hm.symm
  have hsr : s = b + r * (a - b) := inj (by rw [hs, ← comp, hr])
  have s0 : 0 < s := lt_of_le_of_ne hs0 fun h => hxT (by rw [← hs, ← h]; simp)
  have s1 : s < 1 := lt_of_le_of_ne hs1 fun h => hxP (by rw [← hs, h]; simp)
  have r1 : r < 1 := lt_of_le_of_ne hr1 fun h => hxQ (by rw [← hr, h]; simp)
  have hab : a - b ≠ 0 := by
    intro h
    apply hxTQ
    rw [← hs, ← hb, hsr, h, mul_zero, add_zero]
  have habs : 0 < |a - b| := abs_pos.2 hab
  set m := min s (1 - s) with hmdef
  have m0 : 0 < m := lt_min s0 (by linarith)
  set η := min (1 - r) (m / |a - b|) with hη
  have η0 : 0 < η := lt_min (by linarith) (by positivity)
  have η1 : η ≤ 1 - r := min_le_left _ _
  have η2 : |η * (a - b)| ≤ m := by
    rw [abs_mul, abs_of_pos η0, ← le_div_iff₀ habs]
    exact min_le_right _ _
  have m1 : m ≤ s := min_le_left _ _
  have m2 : m ≤ 1 - s := min_le_right _ _
  obtain ⟨h3, h4⟩ := abs_le.1 η2
  have hy : AffineMap.lineMap (T q) q (r + η) ∈ collvec T p ∩ collvec T q := by
    refine ⟨mem_collvec_iff.2 ⟨s + η * (a - b), by linarith, by linarith, ?_⟩,
      mem_collvec_iff.2 ⟨r + η, by linarith, by linarith, rfl⟩⟩
    rw [comp, hsr]
    congr 1
    ring
  rw [hx, Set.mem_singleton_iff, comp, ← hs] at hy
  have h5 := inj hy
  have h6 : η * (a - b) = 0 := by linarith
  exact (mul_ne_zero η0.ne' hab) h6

/-- **Lemma 39**, p. 23:38.  No robot moves to the current position of another robot; so it does
not move to the position of an inactive robot. -/
theorem dest_ne_position (hτ : 0 < τ) (hε : 0 < ε) (hε' : ε < 1 / 2) (hS : S.Finite)
    (hT : ∀ r ∈ S, dist r (T r) ≤ τ / 2) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    dest τ ε S T p ≠ q := by
  intro h
  by_cases hm : p = T p
  · exact hpq (by rw [← h, dest_of_static hm.symm])
  · have h1 : q ∈ collvec T p := h ▸ dest_mem_collvec hτ hε hε' hp (hT p hp)
    refine dest_notMem_collisionPoints hτ hε hε' hS hp (hT p hp) hm ?_
    rw [h]
    exact ⟨q, ⟨hq, dist_le_of_meet (hT p hp) (hT q hq) h1 (left_mem_collvec T q)⟩,
      Or.inl ⟨rfl, h1⟩⟩

/-- The three cases in the proof of Lemma 37: if `p`, `T p` and `T q` are collinear, the robot at
`p` ends closer to its own potential target than to that of `q`. -/
theorem dist_dest_lt (hτ : 0 < τ) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hT : dist p (T p) ≤ τ / 2) (hp : p ∈ S) (hq : q ∈ nearby τ S p) (hm : p ≠ T p)
    (hne : T p ≠ T q) (hc : Collinear ℝ ({p, T p, T q} : Set E)) :
    dist (dest τ ε S T p) (T p) < dist (dest τ ε S T p) (T q) := by
  have hpos := dist_pos.2 hne
  have h1 := dist_dest_le (S := S) hτ hε hT
  have h0 := collDist_nonneg (τ := τ) (S := S) (T := T) (p := p)
  have h2 := dist_triangle_left (T p) (T q) (dest τ ε S T p)
  rcases hc.wbtw_or_wbtw_or_wbtw with h | h | h
  · -- `T p` is between `p` and `T q`
    have h3 := h.dist_add_dist
    have h4 := dist_add_of_mem_collvec (dest_mem_collvec hτ hε hε' hp hT)
    have h5 := dist_triangle p (dest τ ε S T p) (T q)
    linarith
  · -- `T q` is between `p` and `T p`
    have h3 : T q ∈ collvec T p := by
      unfold collvec
      rw [segment_symm]
      exact mem_segment_iff_wbtw.2 h
    have h4 := collDist_le (c := T q) ⟨q, hq, Or.inr (Or.inl ⟨rfl, h3⟩)⟩ hne.symm
    rw [dist_comm] at h4
    nlinarith
  · -- `p` is between `T p` and `T q`
    have h3 := h.dist_add_dist
    have h4 := collDist_le_length (T := T) hτ hp hm
    have h5 : 0 ≤ dist (T q) p := dist_nonneg
    rw [dist_comm (T q) (T p)] at h3
    nlinarith

/-- **Lemma 37**, p. 23:38.  Different targets under `P_τ` give different end points under
`P^cl`. -/
theorem dest_ne_of_target_ne (hτ : 0 < τ) (hε : 0 < ε) (hε' : ε < 1 / 2) (hS : S.Finite)
    (hT : ∀ r ∈ S, dist r (T r) ≤ τ / 2) (hp : p ∈ S) (hq : q ∈ S) (hne : T p ≠ T q) :
    dest τ ε S T p ≠ dest τ ε S T q := by
  have hpq : p ≠ q := fun h => hne (by rw [h])
  by_cases hmp : p = T p
  · rw [dest_of_static hmp.symm]
    exact (dest_ne_position hτ hε hε' hS hT hq hp hpq.symm).symm
  by_cases hmq : q = T q
  · rw [dest_of_static hmq.symm]
    exact dest_ne_position hτ hε hε' hS hT hp hq hpq
  intro h
  have h1 := dest_mem_collvec hτ hε hε' hp (hT p hp)
  have h2 := dest_mem_collvec hτ hε hε' hq (hT q hq)
  rw [← h] at h2
  by_cases hn : Collinear ℝ ({p, T p, q, T q} : Set E)
  · have h3 := dist_le_of_meet (hT p hp) (hT q hq) h1 h2
    have a1 := dist_dest_lt hτ hε hε' (hT p hp) hp ⟨hq, h3⟩ hmp hne
      (hn.subset (by intro y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))
    have a2 := dist_dest_lt hτ hε hε' (hT q hq) hq ⟨hp, by rwa [dist_comm]⟩ hmq hne.symm
      (hn.subset (by intro y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))
    rw [← h] at a2
    exact lt_asymm a1 a2
  · exact dest_ne_of_not_collinear hτ hε hε' hS hT hp hq hn h1 h2 rfl

/-- Lemma 38 for two robots that move, `p` not farther from the common target than `q`. -/
theorem dest_ne_of_target_eq_aux (hτ : 0 < τ) (hε : 0 < ε) (hε' : ε < 1 / 2) (hS : S.Finite)
    (hT : ∀ r ∈ S, dist r (T r) ≤ τ / 2) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (heq : T p = T q) (hmp : p ≠ T p) (hmq : q ≠ T q)
    (hle : dist p (T p) ≤ dist q (T q)) : dest τ ε S T p ≠ dest τ ε S T q := by
  intro h
  have hdp := collDist_pos hτ hS hp hmp
  have hdq := collDist_pos hτ hS hq hmq
  have hP := dist_pos.2 hmp
  have hQ := dist_pos.2 hmq
  have h1 := dest_mem_collvec hτ hε hε' hp (hT p hp)
  have h2 := dest_mem_collvec hτ hε hε' hq (hT q hq)
  rw [← h] at h2
  -- `p = T q + k (q - T q)` with `0 < k`
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℝ, 0 < k ∧ AffineMap.lineMap (T q) q k = p := by
    set t := collDist τ S T p * ε * (2 / τ) with ht
    set s := collDist τ S T q * ε * (2 / τ) with hs
    have t0 : 0 < t := by positivity
    have s0 : 0 < s := by positivity
    refine ⟨s / t, by positivity, ?_⟩
    have h3 : t • (p - T q) = s • (q - T q) := by
      have h4 : AffineMap.lineMap (T p) p t = AffineMap.lineMap (T q) q s := h
      rw [heq, AffineMap.lineMap_apply, AffineMap.lineMap_apply] at h4
      simpa using h4
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, div_eq_inv_mul, mul_smul, ← h3,
      smul_smul, inv_mul_cancel₀ t0.ne', one_smul, sub_add_cancel]
  have hdist : dist p (T p) = k * dist q (T q) := by
    rw [heq, ← hk, dist_lineMap_left, Real.norm_of_nonneg hk0.le, dist_comm (T q) q]
  have hk1 : k ≤ 1 := by
    by_contra hcon
    nlinarith
  have hpq' : p ∈ collvec T q := mem_collvec_iff.2 ⟨k, hk0.le, hk1, hk⟩
  have hlt : dist p (T p) < dist q (T q) := by
    have h3 := dist_add_of_mem_collvec hpq'
    have h4 := dist_pos.2 hpq.symm
    rw [heq]
    linarith
  -- the nearest collision point of `q` is a collision point of `p`
  obtain ⟨c, hc, hcne, hcd⟩ := exists_collDist_eq hτ hS hq hmq
  have hcp : dist c (T q) ≤ dist p (T p) := by
    rw [hcd, heq]
    exact collDist_le ⟨p, ⟨hp, dist_le_of_meet (hT q hq) (hT p hp) h2 h1⟩,
      Or.inl ⟨rfl, hpq'⟩⟩ (heq ▸ hmp)
  have comp : ∀ u : ℝ, AffineMap.lineMap (T p) p u = AffineMap.lineMap (T q) q (u * k) := by
    intro u
    rw [heq, ← hk]
    simp only [AffineMap.lineMap_apply_module]
    module
  have hcv : c ∈ collvec T p := by
    obtain ⟨u, hu0, -, hu⟩ := mem_collvec_iff.1 (collisionPoints_subset hc)
    refine mem_collvec_iff.2 ⟨u / k, by positivity, ?_, ?_⟩
    · rw [← hu, dist_lineMap_left, Real.norm_of_nonneg hu0, dist_comm (T q) q, hdist] at hcp
      rw [div_le_one hk0]
      exact le_of_mul_le_mul_right hcp hQ
    · rw [comp, div_mul_cancel₀ _ hk0.ne', hu]
  have hcC : c ∈ collisionPoints τ S T p := by
    obtain ⟨j, ⟨hj, -⟩, hcase⟩ := hc
    have hcj : c ∈ collvec T j := by
      rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h3, -⟩
      · exact left_mem_collvec T _
      · exact target_mem_collvec T _
      · exact h3
    refine ⟨j, ⟨hj, dist_le_of_meet (hT p hp) (hT j hj) hcv hcj⟩, ?_⟩
    rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨hn, -, -⟩
    · exact Or.inl ⟨rfl, hcv⟩
    · exact Or.inr (Or.inl ⟨rfl, hcv⟩)
    · refine Or.inr (Or.inr ⟨fun hcol => hn ?_, hcj, hcv⟩)
      have hql : q ∈ affineSpan ℝ ({p, T p, j, T j} : Set E) := by
        have h3 : q ∈ line[ℝ, T p, p] :=
          mem_line_iff.2 ⟨k⁻¹, by
            rw [comp, inv_mul_cancel₀ hk0.ne', AffineMap.lineMap_apply_one]⟩
        refine affineSpan_mono ℝ ?_ h3
        intro y
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      refine ((collinear_insert_iff_of_mem_affineSpan hql).2 hcol).subset ?_
      intro y
      rw [← heq]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  have hdd : collDist τ S T p ≤ collDist τ S T q := by
    rw [← hcd, ← heq]
    exact collDist_le hcC (heq ▸ hcne)
  -- the two scaled distances differ
  have e1 := dist_dest (S := S) (T := T) (p := p) hτ hε
  have e2 := dist_dest (S := S) (T := T) (p := q) hτ hε
  rw [← h, ← heq, e1, heq] at e2
  rw [heq] at hlt
  have hw : 0 < ε * (2 / τ) := by positivity
  have e3 : collDist τ S T p * dist p (T q) = collDist τ S T q * dist q (T q) := by
    apply mul_left_cancel₀ hw.ne'
    linarith
  have e4 : collDist τ S T p * dist p (T q) ≤ collDist τ S T q * dist p (T q) :=
    mul_le_mul_of_nonneg_right hdd dist_nonneg
  have e5 : collDist τ S T q * dist p (T q) < collDist τ S T q * dist q (T q) :=
    mul_lt_mul_of_pos_left hlt hdq
  linarith

/-- **Lemma 38**, p. 23:38.  Two robots with the same target under `P_τ` get different end points
under `P^cl`. -/
theorem dest_ne_of_target_eq (hτ : 0 < τ) (hε : 0 < ε) (hε' : ε < 1 / 2) (hS : S.Finite)
    (hT : ∀ r ∈ S, dist r (T r) ≤ τ / 2) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (heq : T p = T q) : dest τ ε S T p ≠ dest τ ε S T q := by
  by_cases hmp : p = T p
  · rw [dest_of_static hmp.symm]
    exact (dest_ne_position hτ hε hε' hS hT hq hp hpq.symm).symm
  by_cases hmq : q = T q
  · rw [dest_of_static hmq.symm]
    exact dest_ne_position hτ hε hε' hS hT hp hq hpq
  rcases le_total (dist p (T p)) (dist q (T q)) with h | h
  · exact dest_ne_of_target_eq_aux hτ hε hε' hS hT hp hq hpq heq hmp hmq h
  · exact (dest_ne_of_target_eq_aux hτ hε hε' hS hT hq hp hpq.symm heq.symm hmq hmp h).symm

/-- Distinct robots get distinct end points. -/
theorem dest_injOn (hτ : 0 < τ) (hε : 0 < ε) (hε' : ε < 1 / 2) (hS : S.Finite)
    (hT : ∀ r ∈ S, dist r (T r) ≤ τ / 2) : Set.InjOn (dest τ ε S T) S := by
  intro p hp q hq h
  by_contra hpq
  by_cases heq : T p = T q
  · exact dest_ne_of_target_eq hτ hε hε' hS hT hp hq hpq heq h
  · exact dest_ne_of_target_ne hτ hε hε' hS hT hp hq heq h

open Classical in
/-- **Lemma 40**, p. 23:38, one SSYNC round.  The robots `i` with distinct positions `pos i` have
targets at distance at most `τ/2`; the robots of `A` are active and move by `P^cl`, the others
stay.  Then the positions after the round are distinct again. -/
theorem round_injective {ι : Type*} [Finite ι] (hτ : 0 < τ) (hε : 0 < ε) (hε' : ε < 1 / 2)
    {pos : ι → E} (hpos : Function.Injective pos)
    (hT : ∀ i, dist (pos i) (T (pos i)) ≤ τ / 2) (A : Set ι) :
    Function.Injective fun i =>
      if i ∈ A then dest τ ε (Set.range pos) T (pos i) else pos i := by
  have hS : (Set.range pos).Finite := Set.finite_range pos
  have hT' : ∀ r ∈ Set.range pos, dist r (T r) ≤ τ / 2 := by
    rintro _ ⟨i, rfl⟩
    exact hT i
  intro i j h
  by_contra hij
  have hne : pos i ≠ pos j := fun h' => hij (hpos h')
  have hi : pos i ∈ Set.range pos := ⟨i, rfl⟩
  have hj : pos j ∈ Set.range pos := ⟨j, rfl⟩
  by_cases h1 : i ∈ A <;> by_cases h2 : j ∈ A <;> simp only [h1, h2, ite_true, ite_false] at h
  · exact hne (dest_injOn hτ hε hε' hS hT' hi hj h)
  · exact dest_ne_position hτ hε hε' hS hT' hi hj hne h
  · exact dest_ne_position hτ hε hε' hS hT' hj hi hne.symm h.symm
  · exact hne h

end Lemmas

/-! ## Locality and change of frame (for the assembly) -/

section Transfer

variable {τ ε : ℝ} {S S' : Set E} {T T' : E → E} {p : E}

/-- The end point of `p` depends only on the robots within `τ` of `p` and on their targets. -/
theorem dest_congr (hτ : 0 < τ) (hp : p ∈ S) (hS : ∀ q, dist q p ≤ τ → (q ∈ S ↔ q ∈ S'))
    (hT : ∀ q ∈ S, dist q p ≤ τ → T q = T' q) : dest τ ε S T p = dest τ ε S' T' p := by
  have hTp : T p = T' p := hT p hp (by rw [dist_self]; exact hτ.le)
  have hC : collisionPoints τ S T p = collisionPoints τ S' T' p := by
    ext c
    constructor
    · rintro ⟨q, ⟨hq, hd⟩, h⟩
      refine ⟨q, ⟨(hS q hd).1 hq, hd⟩, ?_⟩
      unfold collvec at h ⊢
      rwa [← hTp, ← hT q hq hd]
    · rintro ⟨q, ⟨hq, hd⟩, h⟩
      have hq' := (hS q hd).2 hq
      refine ⟨q, ⟨hq', hd⟩, ?_⟩
      unfold collvec at h ⊢
      rwa [hTp, hT q hq' hd]
  unfold dest collDist
  rw [hC, hTp]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- `P^cl` commutes with every isometry `F` (rotation, reflection, translation), if the targets
of the robots within `τ` do. -/
theorem dest_map (F : E →ᵃⁱ[ℝ] E') {U : E' → E'} (hτ : 0 < τ) (hp : p ∈ S)
    (hU : ∀ q ∈ S, dist q p ≤ τ → U (F q) = F (T q)) :
    dest τ ε (F '' S) U (F p) = F (dest τ ε S T p) := by
  have hUp : U (F p) = F (T p) := hU p hp (by rw [dist_self]; exact hτ.le)
  by_cases hm : p = T p
  · rw [dest_of_static hm.symm, dest_of_static (by rw [hUp, ← hm])]
  have hseg : ∀ a b c : E, F c ∈ segment ℝ (F a) (F b) ↔ c ∈ segment ℝ a b := by
    intro a b c
    have h := image_segment ℝ F.toAffineMap a b
    simp only [AffineIsometry.coe_toAffineMap] at h
    rw [← h]
    exact F.injective.mem_set_image
  have hline : ∀ y : E, F y ∈ line[ℝ, F p, F (T p)] → y ∈ line[ℝ, p, T p] := by
    intro y hy
    obtain ⟨r, hr⟩ := mem_line_iff.1 hy
    refine mem_line_iff.2 ⟨r, F.injective ?_⟩
    rw [← hr]
    exact F.toAffineMap.apply_lineMap p (T p) r
  have hcol : ∀ a b : E, Collinear ℝ ({F p, F (T p), F a, F b} : Set E') ↔
      Collinear ℝ ({p, T p, a, b} : Set E) := by
    intro a b
    constructor
    · intro h
      have hne : F p ≠ F (T p) := fun h' => hm (F.injective h')
      apply collinear_of_subset_line (a := p) (b := T p)
      intro y hy
      apply hline
      refine h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) ?_ hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      rcases hy with rfl | rfl | rfl | rfl <;> simp
    · intro h
      have key : ∀ y ∈ ({p, T p, a, b} : Set E), F y ∈ line[ℝ, F p, F (T p)] := by
        intro y hy
        obtain ⟨r, hr⟩ := mem_line_iff.1
          (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) hy hm)
        refine mem_line_iff.2 ⟨r, ?_⟩
        rw [← hr]
        exact (F.toAffineMap.apply_lineMap p (T p) r).symm
      apply collinear_of_subset_line (a := F p) (b := F (T p))
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> exact key _ (by simp)
  have hC : collisionPoints τ (F '' S) U (F p) = F '' collisionPoints τ S T p := by
    ext y
    constructor
    · rintro ⟨_, ⟨⟨q, hq, rfl⟩, hd⟩, h⟩
      rw [F.dist_map] at hd
      unfold collvec at h
      rw [hUp, hU q hq hd, hcol, hseg, hseg] at h
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h1, h2, h3⟩
      · exact ⟨q, ⟨q, ⟨hq, hd⟩, Or.inl ⟨rfl, h⟩⟩, rfl⟩
      · exact ⟨T q, ⟨q, ⟨hq, hd⟩, Or.inr (Or.inl ⟨rfl, h⟩)⟩, rfl⟩
      · have h4 := image_segment ℝ F.toAffineMap p (T p)
        simp only [AffineIsometry.coe_toAffineMap] at h4
        rw [← h4] at h3
        obtain ⟨c, hc, rfl⟩ := h3
        rw [hseg] at h2
        exact ⟨c, ⟨q, ⟨hq, hd⟩, Or.inr (Or.inr ⟨h1, h2, hc⟩)⟩, rfl⟩
    · rintro ⟨c, ⟨q, ⟨hq, hd⟩, h⟩, rfl⟩
      refine ⟨F q, ⟨⟨q, hq, rfl⟩, by rwa [F.dist_map]⟩, ?_⟩
      unfold collvec at h ⊢
      rw [hUp, hU q hq hd, hcol, hseg, hseg, hseg, hseg, F.injective.eq_iff, F.injective.eq_iff]
      exact h
  have hD : collDist τ (F '' S) U (F p) = collDist τ S T p := by
    unfold collDist
    rw [hC, hUp, ← Set.image_singleton, ← Set.image_sdiff F.injective, Set.image_image]
    simp only [F.dist_map]
  unfold dest
  rw [hD, hUp]
  exact (F.toAffineMap.apply_lineMap (T p) p _).symm

end Transfer

end MobilityMatters.Survey.NearGathering.Contracting.CollisionFree
