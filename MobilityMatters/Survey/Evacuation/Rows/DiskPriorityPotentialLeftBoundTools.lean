module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import MobilityMatters.Survey.Evacuation.Lemmas.Shared.Helpers20

@[expose] public section

/-!
# Elementary bounds for the potential step before the threshold

Subtask of hub task 555 (`DiskPriorityPotentialLeftBound.lean`). Polynomial bounds for
`arctan`, `cos` and `log`, the `arctan` subtraction formula on `[0, ∞)` and the bound on
`1 - cos y` that the hypothesis `q(cos y) ≤ 0` gives. They serve the range lemmas
`pot_step_before_elementary_small/mid/large` and the large-`n` case proved in the parent.

Source context: [Czyzowicz2018Priority] Thm 1 (p.4), analysis pp.5-13; the potential is the
formalisation's device (hub tasks 532/545/551/555), not a numbered formula of the paper. All the
statements below are elementary real analysis (Mathlib only).

| statement | Lean name | status |
|---|---|---|
| `arctan x ≤ x - x³/3 + x⁵/5 - x⁷/7 + x⁹/9`, `x ≥ 0` | `arctan_le_taylor9` | PROVED |
| `arctan v - arctan u = arctan ((v-u)/(1+uv))`, `u, v ≥ 0` | `arctan_sub_eq_of_nonneg` | PROVED |
| `cos x ≤ 1 - x²/2 + x⁴/24` | `cos_le_taylor4` | PROVED |
| `1 - x²/2 + x⁴/24 - x⁶/720 ≤ cos x` | `cos_ge_taylor6` | PROVED |
| `cos x ≤ 1 - x²/2 + x⁴/24 - x⁶/720 + x⁸/40320` | `cos_le_taylor8` | PROVED |
| `log x ≥ -2(v + v³/3 + v⁵/(5(1-v²)))`, `v = (1-x)/(1+x)`, `0 < x ≤ 1` | `log_ge_artanh` | PROVED |
| `q(cos y) ≤ 0 ⇒ 1 - cos y ≤ r(2h+r+2)/(2hr+4h+r²+3r+2)` | `one_sub_cos_le_of_q` | PROVED |

Method: monotonicity from a nonnegative derivative on `[0, x]` (`potTools_le_of_deriv_nonneg`),
the shared alternating sine/cosine chain on `[0, ∞)` (`TaylorTrig`, `Lemmas/Shared/Helpers20`),
evenness of `cos`, and
for the logarithm the derivative `4v⁶/(5(1-v²)²) ≥ 0` in `v`.
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

/-- Monotonicity on `[a, b]` from a nonnegative derivative. -/
lemma potTools_le_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hd : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) :
    f a ≤ f b := by
  have hmono : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => (hf x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf x (interior_subset hx)).deriv]
      exact hd x (interior_subset hx)
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- `arctan x ≤ x - x³/3 + x⁵/5 - x⁷/7 + x⁹/9` for `x ≥ 0`. -/
lemma arctan_le_taylor9 {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 := by
  have := potTools_le_of_deriv_nonneg
    (f := fun t => t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - Real.arctan t)
    (f' := fun t => 1 - t ^ 2 + t ^ 4 - t ^ 6 + t ^ 8 - 1 / (1 + t ^ 2)) hx
    (fun t _ => by
      have := (((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 5)).sub ((hasDerivAt_pow 7 t).div_const 7)).add
        ((hasDerivAt_pow 9 t).div_const 9)).sub (Real.hasDerivAt_arctan t)
      convert this using 1
      · funext s; simp
      · simp)
    (fun t _ => by
      have hp : 0 < 1 + t ^ 2 := by positivity
      rw [sub_nonneg, div_le_iff₀ hp]
      nlinarith [pow_nonneg (sq_nonneg t) 5])
  simp at this; linarith

/-- The `arctan` subtraction formula on `[0, ∞)`. -/
lemma arctan_sub_eq_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.arctan v - Real.arctan u = Real.arctan ((v - u) / (1 + u * v)) := by
  have h : v * (-u) < 1 := by nlinarith [mul_nonneg hu hv]
  rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add h]
  congr 2; ring

lemma potTools_cos_abs (x : ℝ) : Real.cos x = Real.cos |x| := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; rw [Real.cos_neg]

/-- `cos x ≤ 1 - x²/2 + x⁴/24`. -/
lemma cos_le_taylor4 (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := TaylorTrig.cos_le_taylor4 (abs_nonneg x)
  rw [← potTools_cos_abs] at this
  have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h4 : |x| ^ 4 = x ^ 4 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, h2, ← pow_mul]
  rw [h2, h4] at this; exact this

/-- `1 - x²/2 + x⁴/24 - x⁶/720 ≤ cos x`. -/
lemma cos_ge_taylor6 (x : ℝ) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have := TaylorTrig.cos_ge_taylor6 (abs_nonneg x)
  rw [← potTools_cos_abs] at this
  have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have hk : ∀ k : ℕ, |x| ^ (2 * k) = x ^ (2 * k) := fun k => by rw [pow_mul, h2, ← pow_mul]
  rw [h2, hk 2, hk 3] at this; exact this

/-- `cos x ≤ 1 - x²/2 + x⁴/24 - x⁶/720 + x⁸/40320`. -/
lemma cos_le_taylor8 (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have := TaylorTrig.cos_le_taylor8 (abs_nonneg x)
  rw [← potTools_cos_abs] at this
  have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have hk : ∀ k : ℕ, |x| ^ (2 * k) = x ^ (2 * k) := fun k => by rw [pow_mul, h2, ← pow_mul]
  rw [h2, hk 2, hk 3, hk 4] at this; exact this

lemma potTools_artanh {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    0 ≤ Real.log (1 - v) - Real.log (1 + v) + 2 * (v + v ^ 3 / 3 + v ^ 5 / (5 * (1 - v ^ 2))) := by
  have := potTools_le_of_deriv_nonneg
    (f := fun t => Real.log (1 - t) - Real.log (1 + t) +
      2 * (t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - t ^ 2))))
    (f' := fun t => 4 * t ^ 6 / (5 * (1 - t ^ 2) ^ 2)) hv0
    (fun t ht => by
      have h1 : 1 - t ≠ 0 := by linarith [ht.2]
      have h2 : 1 + t ≠ 0 := by linarith [ht.1]
      have h3 : 5 * (1 - t ^ 2) ≠ 0 := by nlinarith [ht.1, ht.2]
      have h3' : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      have := ((((hasDerivAt_id t).const_sub 1).log h1).sub
        (((hasDerivAt_id t).const_add 1).log h2)).add
        ((((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 3)).add
          ((hasDerivAt_pow 5 t).div ((((hasDerivAt_pow 2 t).const_sub 1)).const_mul 5) h3)).const_mul 2)
      convert this using 1
      · funext s; simp
      · simp
        field_simp
        ring)
    (fun t _ => by positivity)
  simp at this; linarith

/-- `log x = -2 artanh v` with `v = (1-x)/(1+x)`, and `artanh v ≤ v + v³/3 + v⁵/(5(1-v²))`. -/
lemma log_ge_artanh {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    -2 * ((1 - x) / (1 + x) + ((1 - x) / (1 + x)) ^ 3 / 3 +
      ((1 - x) / (1 + x)) ^ 5 / (5 * (1 - ((1 - x) / (1 + x)) ^ 2))) ≤ Real.log x := by
  set v := (1 - x) / (1 + x) with hvdef
  have hp : 0 < 1 + x := by linarith
  have hv0 : 0 ≤ v := div_nonneg (by linarith) hp.le
  have hv1 : v < 1 := by rw [hvdef, div_lt_one hp]; linarith
  have h := potTools_artanh hv0 hv1
  have hlog : Real.log (1 - v) - Real.log (1 + v) = Real.log x := by
    have e1 : 1 - v = 2 * x / (1 + x) := by rw [hvdef]; field_simp; ring
    have e2 : 1 + v = 2 / (1 + x) := by rw [hvdef]; field_simp; ring
    rw [← Real.log_div (by rw [e1]; positivity) (by rw [e2]; positivity), e1, e2]
    congr 1; field_simp
  linarith

/-- On the arc `q(cos y) ≤ 0`, with `r = R - 1`:
`1 - cos y ≤ r (2h + r + 2) / (2hr + 4h + r² + 3r + 2)` (drop `2h s² (3 - s) ≥ 0` from `2q`). -/
lemma one_sub_cos_le_of_q (h R K y : ℝ) (hh : 0 < h) (hR : 1 < R) (hK : K = (R ^ 2 - 1) / 2)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 - Real.cos y ≤ (R - 1) * (2 * h + (R - 1) + 2) /
      (2 * h * (R - 1) + 4 * h + (R - 1) ^ 2 + 3 * (R - 1) + 2) := by
  set r := R - 1 with hr
  set s := 1 - Real.cos y with hs
  have hr0 : 0 < r := by rw [hr]; linarith
  have hs2 : s ≤ 2 := by rw [hs]; linarith [Real.neg_one_le_cos y]
  have hR' : R = 1 + r := by rw [hr]; ring
  have hc' : Real.cos y = 1 - s := by rw [hs]; ring
  rw [hc', hK, hR'] at hq
  have key : 2 * (h * (1 - s) ^ 3 - ((1 + r) * (h * (1 + r) + ((1 + r) ^ 2 - 1) / 2) + 2 * h) *
      (1 - s) + (2 * (h * (1 + r) + ((1 + r) ^ 2 - 1) / 2) - ((1 + r) ^ 2 - 1) / 2)) =
      -(r ^ 2 * (2 * h + r + 2)) +
        r * s * (2 * h * r + 4 * h + r ^ 2 + 3 * r + 2) + 2 * h * s ^ 2 * (3 - s) := by
    ring
  have h1 : 0 ≤ 2 * h * s ^ 2 * (3 - s) := by
    have : 0 ≤ 3 - s := by linarith
    positivity
  have hD : 0 < 2 * h * r + 4 * h + r ^ 2 + 3 * r + 2 := by positivity
  rw [le_div_iff₀ hD]
  have h4 : r * (s * (2 * h * r + 4 * h + r ^ 2 + 3 * r + 2)) ≤ r * (r * (2 * h + r + 2)) := by
    nlinarith
  exact le_of_mul_le_mul_left h4 hr0

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

