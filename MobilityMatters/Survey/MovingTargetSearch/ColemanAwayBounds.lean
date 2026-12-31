module

public import MobilityMatters.Survey.MovingTargetSearch.ColemanAwaySharp
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
Source: Coleman2024Linear, Lemma 2, p.6; Lemmas 5–8, pp.9–11;
Theorem 2, p.9, with its proof on pp.13–17.
| Source (Coleman2024Linear) | Lean name | Status |
| --- | --- | --- |
| Algorithm 1, p.9; Lemma 2, p.6: guesses and normalised recurrence | guessExponent, guess, returnTime | DEFINED |
| Theorem 2, p.9: ratio envelopes in evasiveness and speed | evasivenessBound, speedBound | DEFINED |
| Lemma 2, p.6: recurrence algebra | returnTime_increment, returnTime_mono, returnTime_one | PROVED |
| Lemma 7, p.10: product bound, variant for the normalised recurrence `returnTime` (including the empty product) | returnTime_product_bound | PROVED |
| Lemma 8, p.11: summation by parts | summation_by_parts | PROVED |
| Lemma 5, p.9: capture-ratio algebra | capture_ratio_identity | PROVED |
| Theorem 2 proof, pp.13–17: envelope (2.14) on pp.13–16; constants, monotonic envelope and initial rounds on pp.15–17 | envelope_mono, constant_bound, guess_one_le, returnTime_sharp_bound, round_bound | PROVED |
| Theorem 2, p.9, (2.9)–(2.10): change from evasiveness to speed | speedBound_eq | PROVED |
These are upper-bound ingredients; the equality 9 in (2.9) is not formalised.
-/
namespace MobilityMatters.Survey.MovingTargetSearch.ColemanAway

open scoped BigOperators

/-- Algorithm 1's logarithm of guessed evasiveness. -/
noncomputable def guessExponent (i : ℕ) : ℝ :=
  3 * 2 ^ i * Real.sqrt (i + 1) - 1

/-- Algorithm 1's guessed evasiveness, distinct from target speed. -/
noncomputable def guess (i : ℕ) : ℝ := (2 : ℝ) ^ guessExponent i

/-- For every round index `i : ℕ`, the guessed-evasiveness exponent satisfies `2 ≤ guessExponent i`, i.e. `3 * 2^i * √(i+1) - 1 ≥ 2`, because `2^i ≥ 1` and `√(i+1) ≥ 1`. -/
lemma guessExponent_ge_two (i : ℕ) : 2 ≤ guessExponent i := by
  have hp : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hs : (1 : ℝ) ≤ Real.sqrt (i + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
  have hm := mul_le_mul hp hs (by norm_num : (0 : ℝ) ≤ 1)
    (by positivity : (0 : ℝ) ≤ 2 ^ i)
  unfold guessExponent
  nlinarith

/-- The first guessed evasiveness is `guess 0 = 4`: the exponent is `3 * 1 * √1 - 1 = 2`, so `2^2 = 4`. -/
lemma guess_zero : guess 0 = 4 := by
  norm_num [guess, guessExponent, Real.rpow_natCast]

/-- For every round index `i : ℕ`, `4 ≤ guess i`; follows from `guessExponent_ge_two` by monotonicity of `2^x` in the exponent. -/
lemma four_le_guess (i : ℕ) : 4 ≤ guess i := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (guessExponent_ge_two i)
  norm_num [Real.rpow_natCast] at h
  exact h

/-- Normalised start of round n for guessed-evasiveness sequence g.
Source Lemma 2 multiplied by 2/d. -/
noncomputable def returnTime (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 2 * g n + (2 * g n - 1) * returnTime g n

/-- If every guess satisfies `1 ≤ g n`, then `returnTime g n` is nonnegative for all `n`. Proved by induction on `n` from `returnTime g 0 = 0` and the recurrence. -/
lemma returnTime_nonneg {g : ℕ → ℝ} (hg : ∀ n, 1 ≤ g n) (n : ℕ) :
    0 ≤ returnTime g n := by
  induction n with
  | zero => simp [returnTime]
  | succ n ih =>
    have hgn := hg n
    exact add_nonneg (by linarith) (mul_nonneg (by linarith) ih)

/-- For any guess sequence `g` (no hypothesis) and any `n`, the increment is `returnTime g (n+1) - returnTime g n = 2 * (g n + (g n - 1) * returnTime g n)`; pure algebra from the recurrence defining `returnTime`. -/
lemma returnTime_increment (g : ℕ → ℝ) (n : ℕ) :
    returnTime g (n + 1) - returnTime g n =
      2 * (g n + (g n - 1) * returnTime g n) := by
  simp only [returnTime]
  ring

lemma returnTime_mono {g : ℕ → ℝ} (hg : ∀ n, 1 ≤ g n) :
    Monotone (returnTime g) := by
  apply monotone_nat_of_le_succ
  intro n
  have := returnTime_increment g n
  have := returnTime_nonneg hg n
  have hgn := hg n
  have hm := mul_nonneg (by linarith : 0 ≤ g n - 1) (returnTime_nonneg hg n)
  nlinarith

lemma returnTime_one : returnTime guess 1 = 8 := by
  norm_num [returnTime, guess_zero]

/-- A version of source Lemma 7, including the empty product.
No analytic estimate of this product is claimed. -/
lemma returnTime_product_bound {g : ℕ → ℝ} (hg : ∀ n, 1 ≤ g n) (n : ℕ) :
    returnTime g n + 1 ≤
      (2 : ℝ) ^ (n + 1) * ∏ j ∈ Finset.range n, g j := by
  induction n with
  | zero => norm_num [returnTime]
  | succ n ih =>
    have ht := returnTime_nonneg hg n
    have hgn := hg n
    have hp1 : 1 ≤ (∏ j ∈ Finset.range n, g j) :=
      Finset.one_le_prod₀ (fun j _ => hg j)
    have hpow : 2 ≤ (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      nlinarith
    have hb : 2 ≤ (2 : ℝ) ^ (n + 1) * ∏ j ∈ Finset.range n, g j := by
      have hm := mul_le_mul hpow hp1 (by norm_num : (0 : ℝ) ≤ 1)
        (by positivity : (0 : ℝ) ≤ 2 ^ (n + 1))
      simpa using hm
    have hm := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 2 * g n - 1)
    rw [Finset.prod_range_succ, pow_succ]
    simp only [returnTime]
    nlinarith

/-- Source Lemma 8, one summation by parts before iteration. -/
lemma summation_by_parts (f g : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), g j * f j) =
      (∑ j ∈ Finset.range (n + 1), g j) * f n -
      ∑ j ∈ Finset.range n,
        (∑ k ∈ Finset.range (j + 1), g k) * (f (j + 1) - f j) := by
  simpa only [smul_eq_mul, Nat.add_sub_cancel] using
    Finset.sum_range_by_parts' g f (n + 1)

/-- Source Lemma 5, algebra only. Existence of a catching trip is not asserted. -/
lemma capture_ratio_identity (d u tau : ℝ) :
    (d + d * tau) / (1 - u) = (1 + tau) * (d / (1 - u)) := by
  ring

/-- Reusing the 2022 guesses does not certify the required small-speed ratio. -/
lemma old_guesses_round_two :
    returnTime (fun i => (2 : ℝ) ^ (2 ^ i : ℕ)) 2 + 1 = 37 := by
  norm_num [returnTime]

/-- Geometric guesses fail even the polynomial envelope at E=1025. -/
lemma geometric_guesses_fail_envelope :
    (5618 : ℝ) / 100 * 1025 ^ 4 <
      returnTime (fun i => (4 : ℝ) ^ (i + 1)) 6 + 1 := by
  norm_num [returnTime]

/-- Replacing all square roots by the last square root loses the cancellation
needed in the source's product estimate; the obstruction already occurs at i=4. -/
lemma last_root_envelope_too_large :
    4 * guessExponent 4 + 6 < 1 + 189 * Real.sqrt 6 := by
  have h5 : Real.sqrt 5 ≤ 9 / 4 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have h6 : (12 : ℝ) / 5 ≤ Real.sqrt 6 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  norm_num [guessExponent] at *
  linarith

#print axioms returnTime_product_bound
#print axioms summation_by_parts
#print axioms old_guesses_round_two
#print axioms geometric_guesses_fail_envelope
#print axioms last_root_envelope_too_large


noncomputable def evasivenessBound (E : ℝ) : ℝ :=
  if E ≤ 4 then 9 else (5618 : ℝ) / 100 *
    E ^ ((4 : ℝ) - (Real.logb 2 (Real.logb 2 E)) ^ (-(2 : ℝ)))

noncomputable def speedBound (u : ℝ) : ℝ :=
  if u ≤ 3 / 4 then 9 else (5618 : ℝ) / 100 *
    (1 - u) ^ ((-(4 : ℝ)) + (Real.logb 2 (Real.logb 2 (1 / (1-u)))) ^ (-(2 : ℝ)))

lemma guess_mono : Monotone guess := by
  intro i j hij
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hp : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hij
  have hs : Real.sqrt (i + 1) ≤ Real.sqrt (j + 1) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hm := mul_le_mul hp hs (Real.sqrt_nonneg _) (by positivity : (0 : ℝ) ≤ 2 ^ j)
  unfold guessExponent
  linarith

lemma guess_unbounded (E : ℝ) : ∃ n, E ≤ guess n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt E (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, le_trans (le_of_lt hn) ?_⟩
  have hs : (1 : ℝ) ≤ Real.sqrt (n + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
  have hp : (n : ℝ) + 1 ≤ 2 ^ n := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n)))
  have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 3 * 2 ^ n)
  have he : (n : ℝ) ≤ guessExponent n := by unfold guessExponent; nlinarith
  simpa only [Real.rpow_natCast, guess] using
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he

lemma round_bound_small (E : ℝ) (hE : E ≤ 4) (r : ℕ) (hr : r < 2) :
    ∃ n : ℕ, n % 2 = r ∧ E ≤ guess n ∧
      1 + returnTime guess n ≤ evasivenessBound E := by
  refine ⟨r, Nat.mod_eq_of_lt hr, le_trans hE (four_le_guess r), ?_⟩
  rw [evasivenessBound, ite_eq_left hE]
  interval_cases r <;> norm_num [returnTime, guess_zero]

lemma loglog_guess_lower (i : ℕ) :
    (i : ℝ) + 1 ≤ Real.logb 2 (Real.logb 2 (guess i)) := by
  have hs : (1 : ℝ) ≤ Real.sqrt (i + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
  have hp : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 3 * 2 ^ i)
  have he : (2 : ℝ) ^ (i + 1) ≤ guessExponent i := by
    unfold guessExponent
    rw [pow_succ]
    nlinarith
  rw [guess, Real.logb_rpow (by norm_num) (by norm_num)]
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 2 ^ (i + 1)) he
  simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h

lemma envelope_mono {x y : ℝ} (hx : 4 ≤ x) (hxy : x ≤ y) :
    (5618 : ℝ) / 100 * x ^ (4 - (Real.logb 2 (Real.logb 2 x)) ^ (-(2 : ℝ))) ≤
    (5618 : ℝ) / 100 * y ^ (4 - (Real.logb 2 (Real.logb 2 y)) ^ (-(2 : ℝ))) := by
  have hlx : 2 ≤ Real.logb 2 x := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 4) hx
    have h4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
      norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    simpa only [h4] using h
  have hllx : 1 ≤ Real.logb 2 (Real.logb 2 x) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) hlx
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hlxy := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by linarith : 0 < x) hxy
  have hllxy := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by linarith : 0 < Real.logb 2 x) hlxy
  have hh := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < Real.logb 2 (Real.logb 2 x))
    hllxy (by norm_num : (-(2 : ℝ)) ≤ 0)
  have hh1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1)
    hllx (by norm_num : (-(2 : ℝ)) ≤ 0)
  rw [Real.one_rpow] at hh1
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact le_trans (Real.rpow_le_rpow (by linarith) hxy (by linarith))
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))

lemma constant_bound : (2 : ℝ) ^ ((321 : ℝ) / 500) ≤ 7 / 4 := by
  have hp : ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 8 := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hpos : 0 ≤ (2 : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
  have h : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 7 / 4 := by
    by_contra hn
    have ht := pow_lt_pow_left₀ (lt_of_not_ge hn) (by norm_num : (0 : ℝ) ≤ 7 / 4) (by decide : (4 : ℕ) ≠ 0)
    rw [hp] at ht
    norm_num at ht
  exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) h

lemma guess_one_le : guess 1 ≤ 200 := by
  have hs : Real.sqrt 2 ≤ 17 / 12 := by rw [Real.sqrt_le_iff]; norm_num
  have he : guessExponent 1 ≤ 15 / 2 := by norm_num [guessExponent]; linarith
  have hp : ((2 : ℝ) ^ ((15 : ℝ) / 2)) ^ (2 : ℕ) = 32768 := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hpos := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((15 : ℝ) / 2)
  have hb : (2 : ℝ) ^ ((15 : ℝ) / 2) ≤ 200 := by nlinarith
  exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) he) hb

/-- The sharp recurrence envelope for round `i + 2`, `i ≥ 1` (Coleman2024Linear, Theorem 2
proof, (2.14) on pp.13–16), PROVED: from `returnTime_product_bound`, `weighted_sqrt_sharp` and
`loglog_guess_lower`; the numerical factor is bounded by
32 * 2^(321/500) ≤ 56 < 56.18 (`constant_bound`). -/
lemma returnTime_sharp_bound (i : ℕ) (hi : 1 ≤ i) :
    1 + returnTime guess (i + 2) ≤
      (5618 : ℝ) / 100 * (guess i) ^
        (4 - (Real.logb 2 (Real.logb 2 (guess i))) ^ (-(2 : ℝ))) := by
  let a := guessExponent i
  let L := Real.logb 2 (Real.logb 2 (guess i))
  have hi0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hs0 : 0 < Real.sqrt ((i : ℝ) + 1) := Real.sqrt_pos.mpr hi0
  have hs2 := Real.sq_sqrt hi0.le
  have ha : 0 ≤ a := le_trans (by norm_num) (guessExponent_ge_two i)
  have hL : (i : ℝ) + 1 ≤ L := loglog_guess_lower i
  have hh := Real.rpow_le_rpow_of_nonpos hi0 hL (by norm_num : (-(2 : ℝ)) ≤ 0)
  have hid : a * (((i : ℝ) + 1) ^ (-(2 : ℝ))) ≤
      3 * (2 : ℝ) ^ i / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1)) := by
    rw [Real.rpow_neg hi0.le, Real.rpow_two]
    apply (le_div_iff₀ (mul_pos hi0 hs0)).mpr
    dsimp [a, guessExponent]
    field_simp
    have hmul := congrArg (fun x : ℝ => 3 * (2 : ℝ) ^ i * x) hs2
    nlinarith only [hmul, hs0]
  have ht := le_trans (mul_le_mul_of_nonneg_left hh ha) hid
  have hsharp := weighted_sqrt_sharp i hi
  have hexp : 1 + 3 * (∑ j ∈ Finset.range (i + 2), (2 : ℝ) ^ j * Real.sqrt (j + 1)) ≤
      5 + 321 / 500 + a * (4 - L ^ (-(2 : ℝ))) := by
    dsimp [a, guessExponent] at *
    simp only [pow_add] at hsharp
    norm_num at hsharp
    nlinarith
  have hprod : (2 : ℝ) ^ (i + 2 + 1) * ∏ j ∈ Finset.range (i + 2), guess j =
      (2 : ℝ) ^ (1 + 3 * (∑ j ∈ Finset.range (i + 2), (2 : ℝ) ^ j * Real.sqrt (j + 1))) := by
    simp only [guess, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    simp only [guessExponent, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    push_cast
    ring
  calc
    1 + returnTime guess (i + 2) ≤
        (2 : ℝ) ^ (i + 2 + 1) * ∏ j ∈ Finset.range (i + 2), guess j := by
      simpa [add_comm] using returnTime_product_bound (fun n => le_trans (by norm_num) (four_le_guess n)) (i+2)
    _ = _ := hprod
    _ ≤ (2 : ℝ) ^ (5 + 321 / 500 + a * (4 - L ^ (-(2 : ℝ)))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = 32 * (2 : ℝ) ^ ((321 : ℝ) / 500) *
        (guess i) ^ (4 - L ^ (-(2 : ℝ))) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simp only [guess, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [a]
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_right constant_bound
        (Real.rpow_nonneg (le_trans (by norm_num) (four_le_guess i)) (4 - L ^ (-(2 : ℝ))))
      have hp := Real.rpow_nonneg (le_trans (by norm_num) (four_le_guess i)) (4 - L ^ (-(2 : ℝ)))
      dsimp [L] at *
      nlinarith

theorem round_bound (E : ℝ) (hE : 1 ≤ E) (r : ℕ) (hr : r < 2) :
    ∃ n : ℕ, n % 2 = r ∧ E ≤ guess n ∧
      1 + returnTime guess n ≤ evasivenessBound E := by
  have _ := hE
  by_cases hsmall : E ≤ 4
  · exact round_bound_small E hsmall r hr
  have h4 : 4 < E := lt_of_not_ge hsmall
  have hg1 : ∀ n, 1 ≤ guess n := fun n => le_trans (by norm_num) (four_le_guess n)
  have hmono := returnTime_mono hg1
  have hraw : ∀ x, 4 ≤ x → x ≤ E →
      (5618 : ℝ) / 100 * x ^ (4 - (Real.logb 2 (Real.logb 2 x)) ^ (-(2 : ℝ))) ≤ evasivenessBound E := by
    intro x hx hxE
    rw [evasivenessBound, ite_eq_right hsmall]
    exact envelope_mono hx hxE
  by_cases hinit : E ≤ guess 1
  · have hb : 1 + returnTime guess 2 ≤ (5618 : ℝ) / 100 *
        (4 : ℝ) ^ (4 - (Real.logb 2 (Real.logb 2 4)) ^ (-(2 : ℝ))) := by
      have hg := guess_one_le
      have hl4 : Real.logb 2 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
        norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num [returnTime, guess_zero, hl4,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      linarith
    have hbE := le_trans hb (hraw 4 (le_refl _) h4.le)
    interval_cases r
    · exact ⟨2, by norm_num, le_trans hinit (guess_mono (by decide)), hbE⟩
    · exact ⟨1, by norm_num, hinit, le_trans (by linarith [hmono (by decide : 1 ≤ 2)]) hbE⟩
  · obtain ⟨k, hk⟩ := guess_unbounded E
    let m := Nat.find (show ∃ n, E ≤ guess n from ⟨k, hk⟩)
    have hm : E ≤ guess m := Nat.find_spec (show ∃ n, E ≤ guess n from ⟨k, hk⟩)
    have hm2 : 2 ≤ m := by
      by_contra hn
      have h := guess_mono (show m ≤ 1 by omega)
      exact hinit (le_trans hm h)
    let i := m - 1
    have hi : 1 ≤ i := by dsimp [i]; omega
    have hprev : guess i < E := lt_of_not_ge (Nat.find_min (show ∃ n, E ≤ guess n from ⟨k, hk⟩) (show i < m by dsimp [i]; omega))
    have hb := le_trans (returnTime_sharp_bound i hi) (hraw (guess i) (four_le_guess i) hprev.le)
    by_cases hp : m % 2 = r
    · refine ⟨m, hp, hm, le_trans ?_ hb⟩
      have h := hmono (show m ≤ i + 2 by dsimp [i]; omega)
      linarith
    · refine ⟨m + 1, by omega, le_trans hm (guess_mono (by omega)), ?_⟩
      have he : m + 1 = i + 2 := by dsimp [i]; omega
      simpa [he] using hb

theorem speedBound_eq (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) :
    speedBound u = evasivenessBound (1 / (1-u)) := by
  have _ := hu
  have hp : 0 < 1 - u := sub_pos.mpr hu1
  have hc : u ≤ 3 / 4 ↔ 1 / (1-u) ≤ 4 := by
    rw [div_le_iff₀ hp]
    constructor <;> intro h <;> linarith
  unfold speedBound evasivenessBound
  by_cases h : u ≤ 3 / 4
  · rw [ite_eq_left h, ite_eq_left (hc.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hc.mpr h)]
    congr 1
    rw [one_div, ← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring

end MobilityMatters.Survey.MovingTargetSearch.ColemanAway
