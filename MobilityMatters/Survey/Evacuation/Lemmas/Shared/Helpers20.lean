module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Shared helpers (batch 20): Taylor bounds for `sin` and `cos` on `[0, ∞)`

One copy of the low-order Taylor enclosures of `Real.sin` and `Real.cos` that the evacuation
cost files (`Lemmas/DiskPriorityTwoSearch2Cost`, `Lemmas/DiskTwoF2fCzyzowicz2020Plan`,
`Rows/DiskPriorityOneCost`, `Rows/DiskPriorityPotentialLeftBoundTools`) each proved separately.
Each bound comes from the previous one by `apply_zero_le_of_deriv_nonneg` (integrating a
non-negative derivative from `0`). Higher-order bounds stay in the files that need them.
-/

namespace MobilityMatters.Survey.Evacuation.TaylorTrig

/-- A function whose derivative is non-negative on `[0, ∞)` does not decrease from `0`:
`f 0 ≤ f x` for every `x ≥ 0`. -/
theorem apply_zero_le_of_deriv_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hd : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hf y).continuousAt.continuousWithinAt
    · exact fun y _ => (hf y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hf y).deriv]
      exact hd y (le_of_lt hy)
  exact hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx

/-- `cos x ≤ 1 - x²/2 + x⁴/24` for `x ≥ 0`. -/
theorem cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := apply_zero_le_of_deriv_nonneg (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
    (f' := fun x => -x + x ^ 3 / 6 + Real.sin x) (fun x => by
      have := (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)
      convert this using 1; push_cast; ring)
    (fun x hx => by have := Real.sin_ge_sub_cube hx; linarith) hx
  simp at h; linarith

/-- `sin x ≤ x - x³/6 + x⁵/120` for `x ≥ 0`. -/
theorem sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := apply_zero_le_of_deriv_nonneg (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
    (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x) (fun x => by
      have :=
          (((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5
          x).div_const 120)).sub (Real.hasDerivAt_sin x)
      convert this using 1; push_cast; ring)
    (fun x hx => by have := cos_le_taylor4 hx; linarith) hx
  simp at h; linarith

/-- `1 - x²/2 + x⁴/24 - x⁶/720 ≤ cos x` for `x ≥ 0`. -/
theorem cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := apply_zero_le_of_deriv_nonneg
    (f := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (f' := fun x => -Real.sin x + (x - x ^ 3 / 6 + x ^ 5 / 120)) (fun x => by
      have :=
          (Real.hasDerivAt_cos x).sub ((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2
          x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6
          x).div_const 720))
      convert this using 1; push_cast; ring)
    (fun x hx => by have := sin_le_taylor5 hx; linarith) hx
  simp at h; linarith

/-- `x - x³/6 + x⁵/120 - x⁷/5040 ≤ sin x` for `x ≥ 0`. -/
theorem sin_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := apply_zero_le_of_deriv_nonneg
    (f := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
    (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) (fun x => by
      have :=
          (Real.hasDerivAt_sin x).sub ((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const
          6)).add ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040))
      convert this using 1; push_cast; ring)
    (fun x hx => by have := cos_ge_taylor6 hx; linarith) hx
  simp at h; linarith

/-- `cos x ≤ 1 - x²/2 + x⁴/24 - x⁶/720 + x⁸/40320` for `x ≥ 0`. -/
theorem cos_le_taylor8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := apply_zero_le_of_deriv_nonneg (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 +
      x ^ 8 / 40320 - Real.cos x)
    (f' := fun x => -(x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) + Real.sin x) (fun x => by
      have :=
          (((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
          ((hasDerivAt_pow 8 x).div_const 40320)).sub (Real.hasDerivAt_cos x)
      convert this using 1; push_cast; ring)
    (fun x hx => by have := sin_ge_taylor7 hx; linarith) hx
  simp at h; linarith

/-- `sin x ≤ x - x³/6 + x⁵/120 - x⁷/5040 + x⁹/362880` for `x ≥ 0`. -/
theorem sin_le_taylor9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := apply_zero_le_of_deriv_nonneg (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 -
      x ^ 7 / 5040 + x ^ 9 / 362880 - Real.sin x)
    (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
        Real.cos x) (fun x => by
      have :=
          (((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5
          x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add ((hasDerivAt_pow 9
          x).div_const 362880)).sub (Real.hasDerivAt_sin x)
      convert this using 1; push_cast; ring)
    (fun x hx => by have := cos_le_taylor8 hx; linarith) hx
  simp at h; linarith

end MobilityMatters.Survey.Evacuation.TaylorTrig
