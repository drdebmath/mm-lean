module

public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneAwayDistance

@[expose] public section

/-!
Source: Coleman2024Linear, Theorem 2 proof, pp.14–16, equation (2.17)
and the signed square-root estimate.
| Source (Coleman2024Linear) | Lean name | Status |
| --- | --- | --- |
| Theorem 2 proof, pp.14–16: square-root estimate | sqrt_second_lower, sharp_base, weighted_sqrt_sharp | PROVED by algebra and induction |
The estimate is proved by induction, rather than the paper's three summations
by parts and nine-term expansion. The constant 321/500 is the paper's 0.642
bound on minus Phi (p.15). General Lemmas 9–10 are not formalised here.
-/
namespace MobilityMatters.Survey.MovingTargetSearch.ColemanAway

open scoped BigOperators

/-- **Second difference of the square root** (Coleman2024Linear, Theorem 2 proof, pp.14–16):
for `t ≥ 1`, `1 / (4 t √t) ≤ 2√t - √(t-1) - √(t+1)`. Proved from the identity
`(2√t - √(t-1) - √(t+1)) (2√t + √(t-1) + √(t+1)) (t + √(t-1)√(t+1)) = 2` and the bound
`(2√t + √(t-1) + √(t+1)) (t + √(t-1)√(t+1)) ≤ 8 t √t`. It is the step inequality of
the induction in `weighted_sqrt_sharp`, used at `t = i + 2`. -/
lemma sqrt_second_lower (t : ℝ) (ht : 1 ≤ t) :
    1 / (4 * t * Real.sqrt t) ≤
      2 * Real.sqrt t - Real.sqrt (t - 1) - Real.sqrt (t + 1) := by
  let a := Real.sqrt (t - 1)
  let b := Real.sqrt t
  let c := Real.sqrt (t + 1)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 < b := Real.sqrt_pos.2 (by linarith)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = t - 1 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = t := Real.sq_sqrt (by linarith)
  have hc2 : c ^ 2 = t + 1 := Real.sq_sqrt (by linarith)
  have hac : a * c ≤ t := by nlinarith [sq_nonneg (a - c)]
  have hs : a + c ≤ 2 * b := by
    nlinarith [sq_nonneg (a + c - 2 * b)]
  have hd : 0 ≤ 2 * b - a - c := by linarith
  have hid : (2 * b - a - c) * (2 * b + a + c) * (t + a * c) = 2 := by
    have hprod : (a * c) ^ 2 = t ^ 2 - 1 := by
      calc
        (a * c) ^ 2 = a ^ 2 * c ^ 2 := by ring
        _ = (t - 1) * (t + 1) := by rw [ha2, hc2]
        _ = t ^ 2 - 1 := by ring
    nlinarith [hprod]
  have hden : (2 * b + a + c) * (t + a * c) ≤ 8 * t * b := by
    calc
      _ ≤ (4 * b) * (2 * t) := mul_le_mul (by linarith) (by linarith)
        (by positivity) (by positivity)
      _ = _ := by ring
  have hmul := mul_le_mul_of_nonneg_left hden hd
  have hfinal : 1 ≤ (4 * t * b) * (2 * b - a - c) := by nlinarith [hid]
  change 1 / (4 * t * b) ≤ 2 * b - a - c
  exact (div_le_iff₀ (by positivity)).2 (by nlinarith [hfinal])

/-- **Base case `i = 1` of `weighted_sqrt_sharp`**: the weighted square-root estimate
`3·2³·√2 - 3·∑_{j<3} 2^j √(j+1) ≥ 3·2 / (2√2) - 321/500`, checked numerically from
`1.414 ≤ √2` and `√3 ≤ 1.733`. It also shows the estimate is not vacuous at `i = 1`. -/
lemma sharp_base :
    3 * (2 : ℝ) ^ (1 + 2) * Real.sqrt (1 + 1) -
      3 * (∑ j ∈ Finset.range (1 + 2), (2 : ℝ) ^ j * Real.sqrt (j + 1)) ≥
      3 * (2 : ℝ) ^ 1 / ((1 + 1) * Real.sqrt (1 + 1)) - 321 / 500 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hn2 := Real.sqrt_nonneg (2 : ℝ)
  have hn3 := Real.sqrt_nonneg (3 : ℝ)
  have hl2 : (1414 : ℝ) / 1000 ≤ Real.sqrt 2 := by nlinarith
  have hu3 : Real.sqrt 3 ≤ (1733 : ℝ) / 1000 := by nlinarith
  have hdiv : (3 : ℝ) / Real.sqrt 2 ≤ 15 / 7 :=
    (div_le_iff₀ (by positivity)).2 (by nlinarith)
  norm_num [Finset.sum_range_succ]
  have heq : (6 : ℝ) / (2 * Real.sqrt 2) = 3 / Real.sqrt 2 := by ring
  rw [heq]
  linarith

/-- **The signed square-root estimate** (Coleman2024Linear, Theorem 2 proof, pp.14–16,
the bound on minus Phi): for every natural `i ≥ 1`,
`3·2^(i+2)·√(i+1) - 3·∑_{j<i+2} 2^j √(j+1) ≥ 3·2^i / ((i+1)√(i+1)) - 321/500`,
where `321/500` is the paper's constant `0.642`. Proved by induction on `i` from
`sharp_base` and `sqrt_second_lower` at `t = i + 2`, instead of the paper's summations
by parts. It feeds the sharp round bounds of `ColemanAwayBounds`. -/
theorem weighted_sqrt_sharp (i : ℕ) (hi : 1 ≤ i) :
    3 * (2 : ℝ) ^ (i + 2) * Real.sqrt (i + 1) -
      3 * (∑ j ∈ Finset.range (i + 2), (2 : ℝ) ^ j * Real.sqrt (j + 1)) ≥
      3 * (2 : ℝ) ^ i / ((i + 1) * Real.sqrt (i + 1)) - 321 / 500 := by
  induction i, hi using Nat.le_induction with
  | base => simpa only [Nat.cast_one] using sharp_base
  | succ i hi ih =>
    have ht : (1 : ℝ) ≤ (i : ℝ) + 2 := by
      have := Nat.cast_nonneg (α := ℝ) i
      linarith
    have hd := sqrt_second_lower ((i : ℝ) + 2) ht
    have hp : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hq : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hden : ((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1) ≤
        ((i : ℝ) + 2) * Real.sqrt ((i : ℝ) + 2) :=
      mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith))
        (Real.sqrt_nonneg _) (by positivity)
    have hm : 3 * (2 : ℝ) ^ i / (((i : ℝ) + 2) * Real.sqrt ((i : ℝ) + 2)) ≤
        3 * (2 : ℝ) ^ i / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hstep := mul_le_mul_of_nonneg_left hd
      (show 0 ≤ 3 * (2 : ℝ) ^ (i + 2) by positivity)
    have heq : 3 * (2 : ℝ) ^ (i + 2) *
        (1 / (4 * ((i : ℝ) + 2) * Real.sqrt ((i : ℝ) + 2))) =
        3 * (2 : ℝ) ^ i / (((i : ℝ) + 2) * Real.sqrt ((i : ℝ) + 2)) := by
      simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
      norm_num
      ring
    rw [heq] at hstep
    simp only [Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [show i + 1 + 2 = (i + 2) + 1 by omega, Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_ofNat] at *
    rw [pow_succ]
    have hpow : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by rw [pow_succ]; ring
    rw [hpow]
    simp only [show (i : ℝ) + 2 - 1 = (i : ℝ) + 1 by ring,
      show (i : ℝ) + 2 + 1 = (i : ℝ) + 1 + 2 by ring] at hstep
    simp only [show (i : ℝ) + 1 + 1 = (i : ℝ) + 2 by ring,
      show (i : ℝ) + 2 + 1 = (i : ℝ) + 1 + 2 by ring] at *
    have hsum := add_le_add ih hstep
    have hbound :
        3 * (2 : ℝ) ^ i / (((i : ℝ) + 2) * Real.sqrt ((i : ℝ) + 2)) - 321 / 500 +
          3 * (2 : ℝ) ^ i / (((i : ℝ) + 2) * Real.sqrt ((i : ℝ) + 2)) ≤
        3 * (2 : ℝ) ^ (i + 2) * Real.sqrt ((i : ℝ) + 1) -
          3 * (∑ j ∈ Finset.range (i + 2), (2 : ℝ) ^ j * Real.sqrt (j + 1)) +
          3 * (2 : ℝ) ^ (i + 2) *
            (2 * Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1) -
              Real.sqrt ((i : ℝ) + 1 + 2)) := by
      linarith only [hsum, hm]
    calc
      _ = 3 * (2 : ℝ) ^ (i + 2) * Real.sqrt ((i : ℝ) + 1) -
          3 * (∑ j ∈ Finset.range (i + 2), (2 : ℝ) ^ j * Real.sqrt (j + 1)) +
          3 * (2 : ℝ) ^ (i + 2) *
            (2 * Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1) -
              Real.sqrt ((i : ℝ) + 1 + 2)) := by ring
      _ ≥ _ := hbound
      _ = _ := by ring

end MobilityMatters.Survey.MovingTargetSearch.ColemanAway
