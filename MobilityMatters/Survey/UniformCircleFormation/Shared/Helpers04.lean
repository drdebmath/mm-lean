module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# ASYNC uniform circle formation: shared plane-vector helpers of the Half-disk files (batch 04)

Cleanup of task #4624: one copy of helper statements that the Half-disk ray and safe-Look files
each proved privately. No survey row is touched. The file imports only the definition file
`AsyncCircleClasses` (`cross`, `dot`); it imports no proof file.

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) `cross (t • v) u = t * cross v u` | `ch4_cross_smul_left` | PROVED |
| (helper) `cross v (t • u) = t * cross v u` | `ch4_cross_smul_right` | PROVED |
| (helper) `cross v (-u) = -cross v u` | `ch4_cross_neg_right` | PROVED |
| (helper) `dot v (t • u) = t * dot v u` | `ch4_dot_smul_right` | PROVED |
| (helper) a vector with zero cross product is a multiple | `ch4_parallel` | PROVED |
| (helper) positive multiples share a ray | `ch4_sameRay_smul` | PROVED |
| (helper) a point of a segment as a convex combination about `o` | `ch4_seg_combo` | PROVED |
| (helper) a sixty-degree angle has positive inner product | `ch4_turn_inner` | PROVED |
| (helper) the same along a sixty-degree chord | `ch4_turn_seg_inner` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

noncomputable section

/-- Scalar multiples pull out of the left argument of `cross`. -/
theorem ch4_cross_smul_left (v u : P) (t : ℝ) :
    cross (t • v) u = t * cross v u := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Scalar multiples pull out of the right argument of `cross`. -/
theorem ch4_cross_smul_right (v u : P) (t : ℝ) :
    cross v (t • u) = t * cross v u := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Negating the right argument of `cross` negates it. -/
theorem ch4_cross_neg_right (v u : P) : cross v (-u) = -cross v u := by
  simp only [cross, PiLp.neg_apply]
  ring

/-- Scalar multiples pull out of the right argument of `dot`. -/
theorem ch4_dot_smul_right (v u : P) (t : ℝ) :
    dot v (t • u) = t * dot v u := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]
  ring

/-- If `u ≠ 0` and `cross u z = 0`, then `z` is a real multiple of `u`. -/
theorem ch4_parallel {u z : P} (hu : u ≠ 0) (hz : cross u z = 0) :
    ∃ t : ℝ, z = t • u := by
  have huu : dot u u ≠ 0 := by
    intro h0
    apply hu
    unfold dot at h0
    have a0 : u.ofLp 0 = 0 := by nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]
    have a1 : u.ofLp 1 = 0 := by nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]
    ext i; fin_cases i
    · simpa using a0
    · simpa using a1
  refine ⟨dot u z / dot u u, ?_⟩
  unfold cross at hz
  have e0 : z.ofLp 0 = dot u z / dot u u * u.ofLp 0 := by
    rw [div_mul_eq_mul_div, eq_div_iff huu]
    unfold dot
    linear_combination (-(u.ofLp 1)) * hz
  have e1 : z.ofLp 1 = dot u z / dot u u * u.ofLp 1 := by
    rw [div_mul_eq_mul_div, eq_div_iff huu]
    unfold dot
    linear_combination (u.ofLp 0) * hz
  ext i; fin_cases i
  · simpa using e0
  · simpa using e1

/-- For `0 < t`, the vector `t • u` lies on the same ray as `u`. -/
theorem ch4_sameRay_smul (u : P) {t : ℝ} (ht : 0 < t) :
    SameRay ℝ (t • u) u := by
  exact Or.inr (Or.inr ⟨1, t, zero_lt_one, ht, one_smul ℝ _⟩)

/-- A point `q` of `segment ℝ p y` satisfies `q - o = (1 - t) • (p - o) + t • (y - o)`. -/
theorem ch4_seg_combo {o p y q : P} (hq : q ∈ segment ℝ p y) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ q - o = (1 - t) • (p - o) + t • (y - o) := by
  rw [segment_eq_image'] at hq
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hq
  refine ⟨t, ht0, ht1, ?_⟩
  simp only [smul_sub, sub_smul, one_smul]
  abel

/-- If the angle between `u` and `w` is `π / 3`, their inner product is positive. -/
theorem ch4_turn_inner {u w : P}
    (hθ : InnerProductGeometry.angle u w = Real.pi / 3) :
    0 < @inner ℝ P _ u w := by
  have hcos := InnerProductGeometry.cos_angle u w
  rw [hθ, Real.cos_pi_div_three] at hcos
  have hden : ‖u‖ * ‖w‖ ≠ 0 := by
    intro hz
    norm_num [hz] at hcos
  have hpos : 0 < ‖u‖ * ‖w‖ :=
    lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hden.symm
  rw [← (eq_div_iff hden).mp hcos]
  positivity

/-- If `p ≠ o` and the angle at `o` between `p` and `y` is `π / 3`, every point `q` of
`segment ℝ p y` has `0 < inner (p - o) (q - o)`. -/
theorem ch4_turn_seg_inner {o p y q : P} (hp : p - o ≠ 0)
    (hθ : InnerProductGeometry.angle (p - o) (y - o) = Real.pi / 3)
    (hq : q ∈ segment ℝ p y) :
    0 < @inner ℝ P _ (p - o) (q - o) := by
  obtain ⟨t, ht0, ht1, ht⟩ := ch4_seg_combo (o := o) hq
  have hpp : 0 < @inner ℝ P _ (p - o) (p - o) := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hp) 2
  have hpy := ch4_turn_inner hθ
  rw [ht, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases eq_or_lt_of_le ht0 with hzero | hpos
  · simpa only [← hzero, sub_zero, one_mul, zero_mul, add_zero] using hpp
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht1) hpp.le) (mul_pos hpos hpy)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
