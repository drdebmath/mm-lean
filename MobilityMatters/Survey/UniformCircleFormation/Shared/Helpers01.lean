module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses

@[expose] public section

/-!
# Shared helpers 01 for uniform circle formation in ASYNC

Small facts used by many files of `Survey/UniformCircleFormation`: the norm and inner product of a
plane point in coordinates, the clockwise sequence `cwSeq` of a set that is not Co-radial (shift,
period, surjectivity, rotation of the angle sequence) and points of a circle in polar form.
Each statement was previously proved in several files under different names
(cleanup task #4621).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (coordinates) | `ucf_cplx_norm`, `ucf_norm_sq`, `ucf_inner_coords` | PROVED |
| helper (`cwSeq`) | `ucf_seq_add`, `ucf_seq_surj`, `ucf_seq_mul`, `ucf_seq_mod`, `ucf_alpha_rot` | PROVED |
| helper (polar points) | `lacPolar`, `lac_polar_norm`, `lac_polar_cw` | DEFINED / PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- The squared norm of a plane point is the dot product with itself. -/
theorem ucf_norm_sq (v : P) : ‖v‖ ^ 2 = dot v v := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot]

/-- The norm of the complex number with the coordinates of `v` is the norm of `v`. -/
theorem ucf_cplx_norm (v : P) : ‖(⟨v.ofLp 0, v.ofLp 1⟩ : ℂ)‖ = ‖v‖ := by
  have h1 : ‖(⟨v.ofLp 0, v.ofLp 1⟩ : ℂ)‖ ^ 2 = dot v v := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [dot]
  have h2 := ucf_norm_sq v
  have h3 := norm_nonneg (⟨v.ofLp 0, v.ofLp 1⟩ : ℂ)
  have h4 := norm_nonneg v
  nlinarith [sq_nonneg (‖(⟨v.ofLp 0, v.ofLp 1⟩ : ℂ)‖ - ‖v‖),
    sq_nonneg (‖(⟨v.ofLp 0, v.ofLp 1⟩ : ℂ)‖ + ‖v‖)]

/-- The inner product of two plane points in coordinates. -/
theorem ucf_inner_coords (u v : P) :
    inner ℝ u v = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [inner_eq_dot]; rfl

/-- `i` steps clockwise from the `k`-th clockwise point are `i + k` steps. -/
theorem ucf_seq_add (S : Finset P) (x : P) (i k : ℕ) :
    cwSeq S (cwSeq S x k) i = cwSeq S x (i + k) :=
  (Function.iterate_add_apply _ _ _ _).symm

/-- Every point of a set that is not Co-radial is reached within `|S|` clockwise steps. -/
theorem ucf_seq_surj {S : Finset P} (hC : ¬ IsCoRadial S) {x z : P} (hx : x ∈ S) (hz : z ∈ S) :
    ∃ i < S.card, cwSeq S x i = z := by
  have hsub : (Finset.range S.card).image (cwSeq S x) ⊆ S := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    exact fc_seq_mem hx i
  have hinj : Set.InjOn (cwSeq S x) (Finset.range S.card : Set ℕ) := by
    intro i hi j hj hij
    have hi' := fc_seq_rank hC hx i (Finset.mem_range.1 hi)
    have hj' := fc_seq_rank hC hx j (Finset.mem_range.1 hj)
    rw [hij] at hi'
    exact hi'.symm.trans hj'
  have hcard : ((Finset.range S.card).image (cwSeq S x)).card = S.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
  rw [← heq] at hz
  obtain ⟨i, hi, he⟩ := Finset.mem_image.1 hz
  exact ⟨i, Finset.mem_range.1 hi, he⟩

/-- `|S| * k` clockwise steps return to the start. -/
theorem ucf_seq_mul {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) (k : ℕ) :
    cwSeq S x (S.card * k) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (cwNext S)^[S.card * k + S.card] x = x
    rw [Function.iterate_add_apply]
    show (cwNext S)^[S.card * k] (cwSeq S x S.card) = x
    rw [fc_seq_card hC hx]
    exact ih

/-- The clockwise sequence is periodic with period `|S|`. -/
theorem ucf_seq_mod {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) (m : ℕ) :
    cwSeq S x (m % S.card) = cwSeq S x m := by
  conv_rhs => rw [← Nat.mod_add_div m S.card]
  show _ = (cwNext S)^[m % S.card + S.card * (m / S.card)] x
  rw [Function.iterate_add_apply]
  show _ = (cwNext S)^[m % S.card] (cwSeq S x (S.card * (m / S.card)))
  rw [ucf_seq_mul hC hx]
  rfl

/-- The clockwise angle sequence of the `k`-th successor is the `k`-th cyclic shift. -/
theorem ucf_alpha_rot {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) (k : ℕ) :
    alphaSeq S (cwSeq S x k) = (alphaSeq S x).rotate k := by
  apply List.ext_getElem
  · simp [alphaSeq]
  · intro i h1 h2
    rw [List.getElem_rotate]
    simp only [alphaSeq, List.getElem_ofFn, List.length_ofFn]
    rw [ucf_seq_add, ucf_seq_add, fc_seq_succ S x ((i + k) % S.card), ucf_seq_mod hC hx,
      ← fc_seq_succ, show i + 1 + k = i + k + 1 by omega]

/-- The point of the circle of centre `c` and radius `r` at angle `a`. -/
noncomputable def lacPolar (c : P) (r a : ℝ) : P :=
  c + !₂[r * Real.cos a, r * Real.sin a]

/-- A polar point is at distance `r` from the centre. -/
theorem lac_polar_norm (c : P) {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    ‖lacPolar c r a - c‖ = r := by
  have h : ‖lacPolar c r a - c‖ ^ 2 = dot (lacPolar c r a - c) (lacPolar c r a - c) := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
  have h2 : dot (lacPolar c r a - c) (lacPolar c r a - c) = r ^ 2 := by
    simp only [lacPolar, dot, add_sub_cancel_left]
    simp
    nlinarith [Real.sin_sq_add_cos_sq a]
  exact (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).1 (h.trans h2)

private theorem ucf_arg_polar (c : P) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    argAt c (c + !₂[r * Real.cos s, r * Real.sin s]) =
      toIocMod Real.two_pi_pos (-Real.pi) s := by
  unfold argAt
  have : (⟨(c + !₂[r * Real.cos s, r * Real.sin s] - c).ofLp 0,
      (c + !₂[r * Real.cos s, r * Real.sin s] - c).ofLp 1⟩ : ℂ) =
      (r : ℂ) * Complex.exp (s * Complex.I) := by
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re]
    · simp [Complex.exp_ofReal_mul_I_im]
  rw [this, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]

/-- The clockwise angle between two polar points is the reduction of the difference of angles. -/
theorem lac_polar_cw (c : P) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    cw c (lacPolar c r a) (lacPolar c r b) = toIcoMod Real.two_pi_pos 0 (a - b) := by
  unfold cw lacPolar
  rw [ucf_arg_polar c hr, ucf_arg_polar c hr,
    ← self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) a,
    ← self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) b]
  rw [show a - toIocDiv Real.two_pi_pos (-Real.pi) a • (2 * Real.pi) -
      (b - toIocDiv Real.two_pi_pos (-Real.pi) b • (2 * Real.pi)) =
      (a - b) + (toIocDiv Real.two_pi_pos (-Real.pi) b -
        toIocDiv Real.two_pi_pos (-Real.pi) a) • (2 * Real.pi) by rw [sub_zsmul]; abel]
  exact toIcoMod_add_zsmul _ _ _ _

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
