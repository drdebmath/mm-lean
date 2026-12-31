module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm

@[expose] public section

/-!
# Shared helper lemmas of the ASYNC uniform circle formation proofs (batch 02)

One kept copy of helper statements that were proved several times under different names in
`Survey/UniformCircleFormation/`. Source: [Flocchini2017Uniform] (arXiv version), §4.1; the
statements are bookkeeping facts about Valid sets, the clockwise angle and `pickClass`. The
involution of a line reflection is `ucf_reflect_reflect` in `Shared/Helpers05`; the two finish-set
lemmas that need the principal relocation (`tentativeFinish_isRelocation`, `finishSet_onSEC`) are in
`Shared/Helpers02Finish`, so that this file imports definitions only. No survey row is stated here.

| Source | Lean name | Status |
| --- | --- | --- |
| Valid sets are nonempty | `isValid_nonempty` | PROVED |
| a Valid set has a point other than a given one | `isValid_exists_ne` | PROVED |
| `pickClass` is empty or an analogy class | `pickClass_eq_empty_or_analogyClass` | PROVED |
| a set on `SEC` is not Ready | `not_isReady_of_onSEC` | PROVED |
| a Valid set on `SEC` is its own prime set | `primeSet_eq_of_onSEC` | PROVED |
| a relocation lies on `SEC` | `isRelocation_onSEC` | PROVED |
| the antipode of a point of `SEC` is on `SEC` | `antipode_onSEC` | PROVED |
| polygon vertices are at distance `ρ` | `dist_polyVertex_center` | PROVED |
| `cross`/`dot` in terms of the clockwise angle | `cw_cross_dot_trig` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- A Valid set is nonempty. -/
theorem isValid_nonempty {S : Finset P} (h : IsValid S) : S.Nonempty :=
  Finset.card_pos.1 (by have := h.1; omega)

/-- A Valid set has a point different from any given point `x`. -/
theorem isValid_exists_ne {S : Finset P} (h : IsValid S) (x : P) : ∃ y ∈ S, y ≠ x := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < S.card from by
    have := h.1
    omega)
  by_cases e : a = x
  · exact ⟨b, hb, fun e' => hab (e.trans e'.symm)⟩
  · exact ⟨a, ha, e⟩

/-- `pickClass S Q` is empty, or it is the analogy class of some point `z` of `S` whose class
satisfies `Q`. -/
theorem pickClass_eq_empty_or_analogyClass (S : Finset P) (Q : Finset P → Prop) :
    pickClass S Q = ∅ ∨ ∃ z ∈ S, Q (analogyClass S z) ∧ pickClass S Q = analogyClass S z := by
  unfold pickClass
  split_ifs with h
  · right
    obtain ⟨z, hz, hzm⟩ := Finset.mem_image.1 (Finset.min'_mem _ (h.image (mu S)))
    refine ⟨z, (Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2, ?_⟩
    ext y
    rw [← hzm]
    simp only [analogyClass, Finset.mem_filter]
  · left; rfl

/-- A set all of whose points lie on its `SEC` is not Ready: it has no internal points. -/
theorem not_isReady_of_onSEC {S : Finset P} (hsec : ∀ x ∈ S, OnSEC S x) : ¬ IsReady S := by
  intro hR
  obtain ⟨-, R, ⟨f, -, rfl⟩, x, hx, hC⟩ := hR
  have hI : intPts S = ∅ :=
    Finset.filter_false_of_mem (fun y hy => not_not.mpr (hsec y hy))
  rw [hI, Finset.image_empty] at hC hx
  have hmem : x ∈ analogyClass (extPts S ∪ ∅) x := Finset.mem_filter.mpr ⟨hx, rfl⟩
  rw [← hC] at hmem
  simp at hmem

/-- A Valid set all of whose points lie on its `SEC` is its own prime set: it is not Ready, and
each point is its own footprint. -/
theorem primeSet_eq_of_onSEC {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x) :
    primeSet S = S := by
  have _u := hS
  have hfoot : ∀ x ∈ S, foot S x = x := by
    intro x hx
    have h' : dist x (center S) = radius S := hsec x hx
    unfold foot
    rw [h']
    by_cases hr : radius S = 0
    · rw [hr] at h'
      rw [dist_eq_zero.1 h', sub_self, smul_zero, add_zero]
    · rw [div_self hr, one_smul, add_sub_cancel]
  unfold primeSet footSet
  simp only [not_isReady_of_onSEC hsec, ↓reduceIte]
  conv_rhs => rw [← Finset.image_id (s := S)]
  exact Finset.image_congr (fun x hx => hfoot x hx)

/-- The external points of `S` and the points of a relocation `R` of `S` lie on `SEC`. -/
theorem isRelocation_onSEC {S R : Finset P} (h : IsRelocation S R) :
    ∀ x ∈ extPts S ∪ R, OnSEC S x := by
  obtain ⟨g, hg, rfl⟩ := h
  intro t ht
  rcases Finset.mem_union.1 ht with he | hi
  · exact (Finset.mem_filter.1 he).2
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hi
    exact (hg.2 z hz).1

/-- The antipode of a point of `SEC` lies on `SEC`. -/
theorem antipode_onSEC {S : Finset P} {x : P} (hx : OnSEC S x) :
    OnSEC S (antipode S x) := by
  have h : antipode S x - center S = -(x - center S) := by unfold antipode; abel
  simpa only [OnSEC, dist_eq_norm, h, norm_neg] using hx

/-- Every vertex of the polygon `(o, ρ, φ, n)` with `ρ > 0` is at distance `ρ` from `o`. -/
theorem dist_polyVertex_center (o : P) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) (n i : ℕ) :
    dist (polyVertex o ρ φ n i) o = ρ := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  simp only [polyVertex, WithLp.ofLp_add, Pi.add_apply, add_sub_cancel_left]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Real.sin_sq_add_cos_sq (φ + 2 * Real.pi * i / n)
  conv_rhs => rw [← Real.sqrt_sq hρ.le]
  congr 1
  linear_combination ρ ^ 2 * h

/-- The cross and dot products of `x - c` and `y - c` in terms of the clockwise angle `cw c x y`. -/
theorem cw_cross_dot_trig (c x y : P) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      cross (x - c) (y - c) = -(A * B) * Real.sin (cw c x y) ∧
      dot (x - c) (y - c) = A * B * Real.cos (cw c x y) := by
  obtain ⟨A, hA, hu0, hu1⟩ : ∃ A : ℝ, 0 ≤ A ∧
      (x - c).ofLp 0 = A * Real.cos (argAt c x) ∧ (x - c).ofLp 1 = A * Real.sin (argAt c x) :=
    ⟨‖(⟨(x - c).ofLp 0, (x - c).ofLp 1⟩ : ℂ)‖, norm_nonneg _,
      (Complex.norm_mul_cos_arg (⟨(x - c).ofLp 0, (x - c).ofLp 1⟩ : ℂ)).symm,
      (Complex.norm_mul_sin_arg (⟨(x - c).ofLp 0, (x - c).ofLp 1⟩ : ℂ)).symm⟩
  obtain ⟨B, hB, hw0, hw1⟩ : ∃ B : ℝ, 0 ≤ B ∧
      (y - c).ofLp 0 = B * Real.cos (argAt c y) ∧ (y - c).ofLp 1 = B * Real.sin (argAt c y) :=
    ⟨‖(⟨(y - c).ofLp 0, (y - c).ofLp 1⟩ : ℂ)‖, norm_nonneg _,
      (Complex.norm_mul_cos_arg (⟨(y - c).ofLp 0, (y - c).ofLp 1⟩ : ℂ)).symm,
      (Complex.norm_mul_sin_arg (⟨(y - c).ofLp 0, (y - c).ofLp 1⟩ : ℂ)).symm⟩
  have hθ : cw c x y = (argAt c x - argAt c y) +
      ((-toIcoDiv Real.two_pi_pos 0 (argAt c x - argAt c y) : ℤ) : ℝ) * (2 * Real.pi) := by
    have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (0 : ℝ) (argAt c x - argAt c y)
    rw [zsmul_eq_mul] at h
    unfold cw
    push_cast
    linear_combination h
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · rw [hθ, Real.sin_add_int_mul_two_pi, Real.sin_sub]
    unfold cross
    rw [hu0, hu1, hw0, hw1]
    ring
  · rw [hθ, Real.cos_add_int_mul_two_pi, Real.cos_sub]
    unfold dot
    rw [hu0, hu1, hw0, hw1]
    ring

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
