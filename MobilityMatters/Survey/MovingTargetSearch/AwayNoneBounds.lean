module

public import MobilityMatters.Survey.MovingTargetSearch.ColemanAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fAwayNone
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Target moving away, nothing known: the bounds of Coleman et al. 2022 and Jawhar–Kranakis 2026

Both papers write their competitive ratio in `M = max {d, 1/(1-u)}` (`awayM`), where `d ≥ 1` is the
initial distance and `0 ≤ u < 1` the speed of the target.  The two generated rows
(`obligation_Coleman2022Line_line_one_away_none_0`,
`obligation_Jawhar2026Linear_line_two_f2f_away_none_0`) ask only for finite capture and are proved
in `Proofs.lean`; this file proves the ratios, over the same generated models.

Sources.
* [Coleman2022Line], *Line Search for an Oblivious Moving Target*, OPODIS 2022, LIPIcs 253, paper 12:
  Algorithm 7 and Lemma 15, p. 12:15; Theorem 16, pp. 12:17–12:18 ("where log is the base-2
  logarithm").
* [Jawhar2026Linear], *Capturing a Moving Target by Two Robots in the F2F Model*, arXiv 2503.15688v2,
  Section 5: Algorithm 10 (NKAway) and Theorem 5.1.  The statement does not name the base of its
  logarithm.  Its proof guesses in powers of two and deduces `2^(i-1) ≤ log (1/(1-v))` from
  `2^(2^(i-1)) < 1/(1-v)`: this is taking the logarithm to base 2, the base [Coleman2022Line] names
  for the same guesses.  The bound is stated here in base 2; that is our reading.
* [Coleman2024Linear], Algorithm 2 and Theorem 3, p. 18: the trajectory used as the witness.

| Source | Lean name | Status |
| --- | --- | --- |
| [Coleman2022Line] Theorem 16, the printed bound | `coleman2022Bound` | DEFINED |
| [Coleman2022Line] Theorem 16, as an upper bound, for `M ≥ 5/4` | `coleman2022_away_none_upper` | PROVED (witness: Algorithm 2 of [Coleman2024Linear], not Algorithm 7) |
| [Coleman2022Line] Theorem 16, for `M ≥ 2` (the instances with `log log M ≥ 0`) | `coleman2022_away_none_upper_two` | PROVED (same witness) |
| [Coleman2022Line] Theorem 16, for all `d ≥ 1`, `0 ≤ u < 1`, as printed | `coleman2022_away_none_not_all` | REFUTED over the model |
| Failure at every `(d, u)` with `M ≤ 8/7`, for every algorithm | `coleman2022_fails_small`, `coleman2022_away_none_not_on` | PROVED (ours) |
| Failure wherever the printed bound is below `(3-u)/(1-u)` | `coleman2022_fails_of_lt` | PROVED (ours) |
| [Coleman2022Line] Theorem 16 for `8/7 < M < 5/4` | — | NOT DECIDED here, apart from `coleman2022_fails_of_lt` |
| [Coleman2022Line] Lemma 15 and Theorem 16 for Algorithm 7 itself | — | NOT FORMALISED |
| [Jawhar2026Linear] Theorem 5.1, the printed bound, base 2 | `jawhar2026Bound` | DEFINED |
| [Jawhar2026Linear] Theorem 5.1, as an upper bound, on every instance | `jawhar2026_away_none_upper` | PROVED (witness: both robots walk together on Algorithm 2 of [Coleman2024Linear], not Algorithm 10) |
| [Jawhar2026Linear] Theorem 5.1 for Algorithm 10 itself; Theorem 5.2 (three turns) | — | NOT FORMALISED |

**Why Theorem 16 fails for small `M`.**  Its proof lets the robot find the target in round `i + 1` and
uses the failed guesses of round `i - 1`, so it needs a round `i ≥ 1`.  At `d = 1`, `u = 0` we have
`M = 1`, `log M = 0`, and the printed bound is `1` (in Lean `logb 2 0 = 0`; the factor `log² M` is `0`),
while every algorithm has ratio at least `(3-u)/(1-u) = 3` on one of the two sides
(`away_pair_lower`).  For `1 < M < 2^(1/8)` the printed bound is even below `1`.

**What the rows say.**  They are upper bounds: some algorithm of the model attains the printed ratio.
The papers prove the ratio for a specific algorithm; the witness here is another one, whose proved
ratio is at most the printed one (`noneBound_le_coleman2022`, `noneBound_le_jawhar2026`).
-/

namespace MobilityMatters.Survey.MovingTargetSearch.AwayNoneBounds

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Assemble.Search (rayPoint dist_line)
open MobilityMatters.Survey.MovingTargetSearch.Models
open MobilityMatters.Survey.MovingTargetSearch.ColemanAway

/-! ## The printed bounds -/

/-- The parameter `M = max {d, 1/(1-u)}` of both papers. -/
noncomputable def awayM (d u : ℝ) : ℝ := max d (1 / (1 - u))

/-- The printed bound of [Coleman2022Line], Theorem 16, p. 12:17. -/
noncomputable def coleman2022Bound (d u : ℝ) : ℝ :=
  1 + 16 / d * (Real.logb 2 (Real.logb 2 (awayM d u)) + 3) * awayM d u ^ 8 *
    Real.logb 2 (awayM d u) ^ 2

/-- The printed bound of [Jawhar2026Linear], Theorem 5.1, with logarithms to base 2. -/
noncomputable def jawhar2026Bound (d u : ℝ) : ℝ :=
  12 * awayM d u ^ 7 + 192 * (Real.logb 2 (Real.logb 2 (awayM d u)) + 3) * awayM d u ^ 10 *
    Real.logb 2 (awayM d u) ^ 2 * (1 / d)

/-! ## Logarithms to base 2 -/

/-- `2^p ≤ x^q` gives `p ≤ q log₂ x`. -/
lemma le_mul_logb {x : ℝ} (p q : ℕ) (h : (2 : ℝ) ^ p ≤ x ^ q) :
    (p : ℝ) ≤ q * Real.logb 2 x := by
  have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h
  rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this

/-- `x^q ≤ 2^p` gives `q log₂ x ≤ p`. -/
lemma mul_logb_le {x : ℝ} (hx : 0 < x) (p q : ℕ) (h : x ^ q ≤ (2 : ℝ) ^ p) :
    q * Real.logb 2 x ≤ (p : ℝ) := by
  have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h
  rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this

/-- `log₂ y ≤ (3/4) y` for `y > 0`. -/
lemma logb_le_three_quarters {y : ℝ} (hy : 0 < y) : Real.logb 2 y ≤ 3 / 4 * y := by
  have h2 := Real.log_two_gt_d9
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < y / 2)
  rw [Real.log_div hy.ne' (by norm_num)] at h
  have h2' := Real.log_two_lt_d9
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

/-- `log₂ L + 3 = log₂ (8 L)` for `L > 0`. -/
lemma logb_add_three {L : ℝ} (hL : 0 < L) : Real.logb 2 L + 3 = Real.logb 2 (8 * L) := by
  rw [Real.logb_mul (by norm_num) hL.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  push_cast; ring

/-- The factor `(log log M + 3) log² M` is never below `-3/256`. -/
lemma loglog_factor_lower {L : ℝ} (hL : 0 ≤ L) :
    -(3 / 256) ≤ (Real.logb 2 L + 3) * L ^ 2 := by
  rcases hL.eq_or_lt with h0 | hpos
  · rw [← h0]; norm_num
  · rw [logb_add_three hpos]
    have hs : 0 < 8 * L := by positivity
    rcases le_total 1 (8 * L) with h1 | h1
    · have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1
      have : 0 ≤ Real.logb 2 (8 * L) * L ^ 2 := by positivity
      linarith
    · have h := logb_le_three_quarters (inv_pos.mpr hs)
      rw [Real.logb_inv] at h
      have h3 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ L ^ 2)
      have h4 : 3 / 4 * (8 * L)⁻¹ * L ^ 2 = 3 / 32 * L := by field_simp; norm_num
      rw [h4] at h3
      nlinarith

/-! ## The ratio of [Coleman2024Linear] is below both printed bounds -/

lemma one_le_awayM {d u : ℝ} (hd : 1 ≤ d) : 1 ≤ awayM d u := le_trans hd (le_max_left _ _)

/-- `d/(1-u) ≤ M²`. -/
lemma evasiveness_le_sq {d u : ℝ} (hd : 1 ≤ d) (hu1 : u < 1) :
    d / (1 - u) ≤ awayM d u ^ 2 := by
  have hv : 0 < 1 - u := by linarith
  have h1 : d ≤ awayM d u := le_max_left _ _
  have h2 : 1 / (1 - u) ≤ awayM d u := le_max_right _ _
  calc d / (1 - u) = d * (1 / (1 - u)) := by ring
    _ ≤ awayM d u * awayM d u := mul_le_mul h1 h2 (by positivity) (by linarith)
    _ = _ := by ring

/-- For `E ≥ 4` the ratio of [Coleman2024Linear] for a known distance is at most `48 E⁴`. -/
lemma envelope_le {E : ℝ} (hE : 4 ≤ E) :
    (5618 : ℝ) / 100 * E ^ ((4 : ℝ) - (Real.logb 2 (Real.logb 2 E)) ^ (-(2 : ℝ))) ≤
      48 * E ^ 4 := by
  have hE0 : 0 < E := by linarith
  set lam := Real.logb 2 E with hlam
  have hl2 : 2 ≤ lam := by
    have := le_mul_logb (x := E) 2 1 (by norm_num; exact hE)
    norm_num at this; exact this
  set l := Real.logb 2 lam with hl
  have hl1 : 1 ≤ l := by
    have := le_mul_logb (x := lam) 1 1 (by norm_num; exact hl2)
    norm_num at this; exact this
  have hsq : l ^ 2 ≤ 4 * lam := by
    have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr (by linarith)
    have hss : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt (by linarith)
    have h1 : l = 2 * Real.logb 2 (Real.sqrt lam) := by
      rw [hl]; nth_rewrite 1 [← hss]; rw [Real.logb_pow]; norm_num
    have h2 := logb_le_three_quarters hs
    have h3 : l ≤ 2 * Real.sqrt lam := by linarith
    nlinarith
  set r := l ^ (-(2 : ℝ)) with hr
  have hr' : r = (l ^ 2)⁻¹ := by
    rw [hr, Real.rpow_neg (by linarith), Real.rpow_two]
  have hlr : 1 / 4 ≤ r * lam := by
    rw [hr', inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have hy : (5618 : ℝ) / 4800 ≤ E ^ r := by
    have h1 := mul_logb_le (x := (5618 : ℝ) / 4800) (by norm_num) 1 4 (by norm_num)
    have h2 : Real.logb 2 (E ^ r) = r * lam := Real.logb_rpow_eq_mul_logb_of_pos hE0
    refine (Real.logb_le_logb (b := 2) (by norm_num) (by norm_num)
      (Real.rpow_pos_of_pos hE0 r)).1 ?_
    rw [h2]; push_cast at h1; linarith
  have hEr : 0 < E ^ r := Real.rpow_pos_of_pos hE0 r
  have h4 : E ^ (4 : ℝ) = E ^ 4 := by exact_mod_cast Real.rpow_natCast E 4
  rw [Real.rpow_sub hE0, h4, ← mul_div_assoc, div_le_iff₀ hEr]
  have := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 48 * E ^ 4)
  linarith

/-- For `d/(1-u) > 4`: `M ≥ 2`, and the ratio of [Coleman2024Linear] is at most `1 + 48 M⁸/d`. -/
lemma noneBound_le_large {d u : ℝ} (hd : 1 ≤ d) (hu1 : u < 1) (hE : 4 < d / (1 - u)) :
    2 ≤ awayM d u ∧ noneBound d u ≤ 1 + 48 * awayM d u ^ 8 / d := by
  have hM1 : 1 ≤ awayM d u := one_le_awayM hd
  have hEM := evasiveness_le_sq hd hu1
  refine ⟨by nlinarith, ?_⟩
  have hdp : 0 < d := by linarith
  rw [noneBound, ite_eq_right (not_le.mpr hE)]
  have h1 := envelope_le hE.le
  have h2 : (d / (1 - u)) ^ 4 ≤ (awayM d u ^ 2) ^ 4 := by gcongr
  have h3 : (awayM d u ^ 2) ^ 4 = awayM d u ^ 8 := by ring
  gcongr
  linarith

/-- For `M ≥ 5/4`, `(log log M + 3) log² M · M⁸ ≥ 1/2`. -/
lemma printed_factor_ge {M : ℝ} (hM : 5 / 4 ≤ M) :
    8 ≤ 16 * (Real.logb 2 (Real.logb 2 M) + 3) * M ^ 8 * Real.logb 2 M ^ 2 := by
  have hL : 8 / 25 ≤ Real.logb 2 M := by
    have h : (2 : ℝ) ^ 8 ≤ M ^ 25 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hM 25)
    have := le_mul_logb 8 25 h
    push_cast at this; linarith
  have hA : 4 / 3 ≤ Real.logb 2 (Real.logb 2 M) + 3 := by
    rw [logb_add_three (by linarith)]
    have h8 : (64 : ℝ) / 25 ≤ 8 * Real.logb 2 M := by linarith
    have h : (2 : ℝ) ^ 4 ≤ (8 * Real.logb 2 M) ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h8 3)
    have := le_mul_logb 4 3 h
    push_cast at this; linarith
  generalize Real.logb 2 (Real.logb 2 M) + 3 = A at hA ⊢
  generalize Real.logb 2 M = L at hL ⊢
  have hA0 : 0 ≤ A := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hM0 : 0 ≤ M := by linarith
  calc (8 : ℝ) ≤ 16 * (4 / 3) * (5 / 4) ^ 8 * (8 / 25) ^ 2 := by norm_num
    _ ≤ 16 * A * M ^ 8 * L ^ 2 := by gcongr

/-- For `M ≥ 2`, `(log log M + 3) log² M ≥ 3`. -/
lemma loglog_factor_ge_three {M : ℝ} (hM : 2 ≤ M) :
    3 ≤ (Real.logb 2 (Real.logb 2 M) + 3) * Real.logb 2 M ^ 2 := by
  have hL : 1 ≤ Real.logb 2 M := by
    have := le_mul_logb (x := M) 1 1 (by norm_num; exact hM)
    norm_num at this; exact this
  have hll := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hL
  nlinarith [mul_le_mul hL hL (by norm_num) (by linarith)]

/-- **On `M ≥ 5/4` the ratio of [Coleman2024Linear], Theorem 3, implies the printed bound of
[Coleman2022Line], Theorem 16.** -/
theorem noneBound_le_coleman2022 {d u : ℝ} (hd : 1 ≤ d) (hu1 : u < 1)
    (hM : 5 / 4 ≤ awayM d u) : noneBound d u ≤ coleman2022Bound d u := by
  have hdp : 0 < d := by linarith
  have hform : coleman2022Bound d u = 1 +
      (16 * (Real.logb 2 (Real.logb 2 (awayM d u)) + 3) * awayM d u ^ 8 *
        Real.logb 2 (awayM d u) ^ 2) / d := by
    unfold coleman2022Bound; ring
  rw [hform]
  rcases le_or_gt (d / (1 - u)) 4 with hE | hE
  · rw [noneBound, ite_eq_left hE]
    have := printed_factor_ge hM
    gcongr
  · obtain ⟨hM2, hle⟩ := noneBound_le_large hd hu1 hE
    refine hle.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (loglog_factor_ge_three hM2)
      (by positivity : 0 ≤ 16 * awayM d u ^ 8)
    have h4 : 48 * awayM d u ^ 8 ≤ 16 * (Real.logb 2 (Real.logb 2 (awayM d u)) + 3) *
        awayM d u ^ 8 * Real.logb 2 (awayM d u) ^ 2 := by linarith
    have h5 := div_le_div_of_nonneg_right h4 hdp.le
    linarith

/-- **On every instance the ratio of [Coleman2024Linear], Theorem 3, implies the printed bound of
[Jawhar2026Linear], Theorem 5.1**, with logarithms to base 2. -/
theorem noneBound_le_jawhar2026 {d u : ℝ} (hd : 1 ≤ d) (hu1 : u < 1) :
    noneBound d u ≤ jawhar2026Bound d u := by
  have hdp : 0 < d := by linarith
  have hM1 : 1 ≤ awayM d u := one_le_awayM hd
  have hform : jawhar2026Bound d u = 12 * awayM d u ^ 7 + 192 * (awayM d u ^ 10 *
      ((Real.logb 2 (Real.logb 2 (awayM d u)) + 3) * Real.logb 2 (awayM d u) ^ 2)) / d := by
    unfold jawhar2026Bound; ring
  rw [hform]
  rcases le_or_gt (d / (1 - u)) 4 with hE | hE
  · rw [noneBound, ite_eq_left hE]
    have h8 : 8 / d ≤ 8 := div_le_self (by norm_num) hd
    have hL : 0 ≤ Real.logb 2 (awayM d u) := Real.logb_nonneg (by norm_num) hM1
    generalize awayM d u = M at hM1 hL ⊢
    have hM7 : 1 ≤ M ^ 7 := one_le_pow₀ hM1
    rcases lt_or_ge M (12 / 11) with hs | hs
    · have hX := loglog_factor_lower hL
      generalize (Real.logb 2 (Real.logb 2 M) + 3) * Real.logb 2 M ^ 2 = X at hX ⊢
      have hM3 : M ^ 3 ≤ (12 / 11) ^ 3 := pow_le_pow_left₀ (by linarith) hs.le 3
      have h10 : 0 ≤ M ^ 10 := by positivity
      have h1 : -(9 / 4 * M ^ 10) ≤ 192 * (M ^ 10 * X) := by nlinarith
      have h2 : -(9 / 4 * M ^ 10) ≤ 192 * (M ^ 10 * X) / d := by
        rw [le_div_iff₀ hdp]
        nlinarith [mul_nonneg h10 (by linarith : 0 ≤ d - 1)]
      have h3 : M ^ 10 = M ^ 7 * M ^ 3 := by ring
      have h4 : M ^ 7 * M ^ 3 ≤ M ^ 7 * (12 / 11) ^ 3 := by gcongr
      rw [h3] at h2
      rw [h3]
      norm_num at h4
      linarith
    · have hL8 : 1 ≤ 8 * Real.logb 2 M := by
        have h : (2 : ℝ) ^ 1 ≤ M ^ 8 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hs 8)
        have := le_mul_logb 1 8 h
        push_cast at this; linarith
      have hA : 0 ≤ Real.logb 2 (Real.logb 2 M) + 3 := by
        rw [logb_add_three (by linarith)]
        exact Real.logb_nonneg (by norm_num) hL8
      have : 0 ≤ 192 * (M ^ 10 *
        ((Real.logb 2 (Real.logb 2 M) + 3) * Real.logb 2 M ^ 2)) / d := by positivity
      linarith
  · obtain ⟨hM2, hle⟩ := noneBound_le_large hd hu1 hE
    refine hle.trans ?_
    have h3 := loglog_factor_ge_three hM2
    have h7 : 1 ≤ awayM d u ^ 7 := one_le_pow₀ hM1
    have h810 : awayM d u ^ 8 ≤ awayM d u ^ 10 := pow_le_pow_right₀ hM1 (by norm_num)
    have h10 : 0 ≤ awayM d u ^ 10 := by positivity
    have : 48 * awayM d u ^ 8 / d ≤ 192 * (awayM d u ^ 10 *
        ((Real.logb 2 (Real.logb 2 (awayM d u)) + 3) * Real.logb 2 (awayM d u) ^ 2)) / d := by
      refine div_le_div_of_nonneg_right ?_ hdp.le
      linarith [mul_le_mul_of_nonneg_left h3 h10]
    linarith

/-! ## The rows -/

/-- The row of [Coleman2022Line], Theorem 16, on the instances with `c ≤ M`, for any `c ≥ 5/4`. -/
theorem coleman2022_upper_of_ge (c : ℝ) (hc : 5 / 4 ≤ c) :
    RClaimAt model_line_one_away_none Bound.finite Bound.finite Bound.finite
      (fun w => c ≤ awayM (model_line_one_away_none.realParam .targetDist w)
        (model_line_one_away_none.realParam .targetSpeed w))
      (fun w => coleman2022Bound (model_line_one_away_none.realParam .targetDist w)
        (model_line_one_away_none.realParam .targetSpeed w)) := by
  obtain ⟨p, hp⟩ := exists_sourcePlan
  obtain ⟨hadm, hcap⟩ := none_engine p hp
  refine ⟨⟨lineStrategy 1 (fun _ => p 1) (fun w => noneBound w.d w.u), hadm⟩,
    trivial, trivial, trivial, ?_, ?_⟩
  · have hw : WellFormed axes_line_one_away_none ⟨1, 2, 0, false, c, 0⟩ :=
      ⟨rfl, ⟨rfl, by norm_num⟩, rfl, by change (1 : ℝ) ≤ c; linarith, le_rfl,
        fun _ => by norm_num⟩
    exact ⟨⟨_, hw⟩, rfl, le_max_left c _⟩
  · intro w _ hD
    have hu1 : w.1.u < 1 := w.2.2.2.2.2.2 w.2.2.2.1
    exact ⟨hcap w.1 w.2, noneBound_le_coleman2022 w.2.2.2.2.1 hu1 (le_trans hc hD)⟩

/-- **[Coleman2022Line], Theorem 16, on `M ≥ 5/4`**: some algorithm of one robot that knows
neither `d` nor `u` captures every target with `max {d, 1/(1-u)} ≥ 5/4` within the printed ratio. -/
theorem coleman2022_away_none_upper :
    RClaimAt model_line_one_away_none (Bound.finite) (Bound.finite) (Bound.finite)
      (fun w => (5 : ℝ) / 4 ≤ max (model_line_one_away_none.realParam .targetDist w)
        ((1 : ℝ) / ((1 : ℝ) - model_line_one_away_none.realParam .targetSpeed w)))
      (fun w => (1 : ℝ) + (16 : ℝ) / (model_line_one_away_none.realParam .targetDist w) *
        (Real.logb 2 (Real.logb 2 (max (model_line_one_away_none.realParam .targetDist w)
          ((1 : ℝ) / ((1 : ℝ) - model_line_one_away_none.realParam .targetSpeed w)))) + 3) *
        (max (model_line_one_away_none.realParam .targetDist w)
          ((1 : ℝ) / ((1 : ℝ) - model_line_one_away_none.realParam .targetSpeed w))) ^ 8 *
        (Real.logb 2 (max (model_line_one_away_none.realParam .targetDist w)
          ((1 : ℝ) / ((1 : ℝ) - model_line_one_away_none.realParam .targetSpeed w)))) ^ 2) :=
  coleman2022_upper_of_ge (5 / 4) le_rfl

/-- **[Coleman2022Line], Theorem 16, on `M ≥ 2`**, the instances with `log log M ≥ 0`. -/
theorem coleman2022_away_none_upper_two :
    RClaimAt model_line_one_away_none Bound.finite Bound.finite Bound.finite
      (fun w => (2 : ℝ) ≤ awayM (model_line_one_away_none.realParam .targetDist w)
        (model_line_one_away_none.realParam .targetSpeed w))
      (fun w => coleman2022Bound (model_line_one_away_none.realParam .targetDist w)
        (model_line_one_away_none.realParam .targetSpeed w)) :=
  coleman2022_upper_of_ge 2 (by norm_num)

/-- **[Jawhar2026Linear], Theorem 5.1, on every instance**, with logarithms to base 2: some
algorithm of two face-to-face robots that know neither `d` nor `u` captures every target moving away
within the printed ratio.  The two robots walk together on the trajectory of [Coleman2024Linear]. -/
theorem jawhar2026_away_none_upper :
    RClaimAt model_line_two_f2f_away_none (Bound.finite) (Bound.finite) (Bound.finite)
      (fun _ => True)
      (fun w => (12 : ℝ) * (max (model_line_two_f2f_away_none.realParam .targetDist w)
          ((1 : ℝ) / ((1 : ℝ) - model_line_two_f2f_away_none.realParam .targetSpeed w))) ^ 7 +
        (192 : ℝ) *
        (Real.logb 2 (Real.logb 2 (max (model_line_two_f2f_away_none.realParam .targetDist w)
          ((1 : ℝ) / ((1 : ℝ) - model_line_two_f2f_away_none.realParam .targetSpeed w)))) + 3) *
        (max (model_line_two_f2f_away_none.realParam .targetDist w)
          ((1 : ℝ) / ((1 : ℝ) - model_line_two_f2f_away_none.realParam .targetSpeed w))) ^ 10 *
        (Real.logb 2 (max (model_line_two_f2f_away_none.realParam .targetDist w)
          ((1 : ℝ) / ((1 : ℝ) - model_line_two_f2f_away_none.realParam .targetSpeed w)))) ^ 2 *
        ((1 : ℝ) / (model_line_two_f2f_away_none.realParam .targetDist w))) := by
  obtain ⟨p, hp⟩ := exists_sourcePlan
  obtain ⟨-, hcap⟩ := none_engine p hp
  obtain ⟨hzero, hlip, -⟩ := hp 1 le_rfl
  have hadm : Admissible axes_line_two_f2f_away_none
      (lineStrategy 2 (fun _ => p 1) (fun w => noneBound w.d w.u)) :=
    lineStrategy_admissible axes_line_two_f2f_away_none 2 rfl rfl _ _
      (fun _ _ => hzero) (fun _ _ => hlip) (fun _ _ _ _ _ => rfl)
  refine ⟨⟨_, hadm⟩, trivial, trivial, trivial, ?_, ?_⟩
  · have hw : WellFormed axes_line_two_f2f_away_none ⟨2, 2, 0, false, 1, 0⟩ :=
      ⟨rfl, ⟨rfl, by norm_num⟩, rfl, le_rfl, le_rfl, fun _ => by norm_num⟩
    exact ⟨⟨_, hw⟩, rfl, trivial⟩
  · rintro ⟨w, hw⟩ _ _
    have hu1 : w.u < 1 := hw.2.2.2.2.2 hw.2.2.1
    refine ⟨?_, noneBound_le_jawhar2026 hw.2.2.2.1 hu1⟩
    -- the same target, met by a single robot
    obtain ⟨t, ht0, htT, hc⟩ := hcap { w with k := 1 } ⟨rfl, hw.2⟩
    exact ⟨t, ht0, htT, fun _ => hc ⟨0, Nat.one_pos⟩⟩

/-! ## The failure for small `M` -/

/-- A unit-speed trajectory is continuous on `t ≥ 0`. -/
lemma continuousOn_of_unitSpeed {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : ∀ s t, 0 ≤ s → s ≤ t → dist (γ s) (γ t) ≤ 1 * (t - s)) :
    ContinuousOn γ (Set.Ici 0) := by
  have hl : LipschitzOnWith 1 γ (Set.Ici 0) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [Real.dist_eq, NNReal.coe_one]
    rcases le_total a b with hab | hab
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact h a b ha hab
    · rw [dist_comm, abs_of_nonneg (by linarith)]
      exact h b a hb hab
  exact hl.continuousOn

/-- The instance with a target moving away on ray `r` of the line. -/
def awayInst (k r : ℕ) (d u : ℝ) : MTInstance := ⟨k, 2, r, false, d, u⟩

/-- **The lower bound `(3-u)/(1-u)` at a fixed pair `(d, u)`**: a strategy that captures the target
of both sides at distance `d` and speed `u` claims at least this ratio on one of the two.  This is
the argument of [Coleman2022Line], Theorem 1, for the two instances alone: `away_lower_attained`
(`Proofs.lean`) has the target at distance `1` and asks for capture everywhere. -/
theorem away_pair_lower (axes : MTAxes) (hdom : axes.domain = .line)
    (hdir : axes.direction = .away) (alg : MTStrategy) (hadm : Admissible axes alg)
    {d u : ℝ} (hd : 1 ≤ d) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hs0 : CapturesWithin alg (awayInst alg.k 0 d u))
    (hs1 : CapturesWithin alg (awayInst alg.k 1 d u)) :
    (3 - u) / (1 - u) ≤ alg.T (awayInst alg.k 0 d u) ∨
      (3 - u) / (1 - u) ≤ alg.T (awayInst alg.k 1 d u) := by
  obtain ⟨hk, hstart, hspeed, -, hcomm⟩ := hadm
  have hk1 : 1 ≤ alg.k := one_le_of_robotsOk hk
  set w0 := awayInst alg.k 0 d u with hw0def
  set w1 := awayInst alg.k 1 d u with hw1def
  have hwf : ∀ r : ℕ, r < 2 → WellFormed axes (awayInst alg.k r d u) := by
    intro r hr
    refine ⟨hk, ?_, ?_, hd, hu0, fun _ => hu1⟩
    · rw [hdom]; exact ⟨rfl, hr⟩
    · rw [hdir]; rfl
  have hw0 : WellFormed axes w0 := hwf 0 (by norm_num)
  have hw1 : WellFormed axes w1 := hwf 1 (by norm_num)
  have hp0 : ∀ t, targetPos w0 t = !₂[d + u * t, 0] := by
    intro t; simp [w0, awayInst, targetPos, targetDist, rayPoint_two_zero]
  have hp1 : ∀ t, targetPos w1 t = !₂[-(d + u * t), 0] := by
    intro t; simp [w1, awayInst, targetPos, targetDist, rayPoint_two_one]
  have hv : 0 < 1 - u := by linarith
  have ho0 : optTime w0 = d / (1 - u) := by simp [w0, awayInst, optTime]
  have ho1 : optTime w1 = d / (1 - u) := by simp [w1, awayInst, optTime]
  obtain ⟨t0, ht00, ht0T, hcap0⟩ := hs0
  obtain ⟨t1, ht10, ht1T, hcap1⟩ := hs1
  rw [ho0] at ht0T
  rw [ho1] at ht1T
  let j0 : Fin alg.k := ⟨0, by omega⟩
  have hsp : ∀ w, WellFormed axes w → ∀ j s t, 0 ≤ s → s ≤ t →
      dist (alg.γ w j s) (alg.γ w j t) ≤ 1 * (t - s) := fun w hw j s t => hspeed w hw j s t
  have hunit : ∀ w, WellFormed axes w → (∀ s t, 0 ≤ s → s ≤ t →
      dist (targetPos w s) (targetPos w t) ≤ 1 * (t - s)) →
      ∀ j, IsClosed (Set.Ici (0 : ℝ) ∩ (fun v => alg.γ w j v - targetPos w v) ⁻¹' {0}) :=
    fun w hw ht j => ((continuousOn_of_unitSpeed (hsp w hw j)).sub
      (continuousOn_of_unitSpeed ht)).preimage_isClosed_of_isClosed isClosed_Ici
        isClosed_singleton
  have hT0 : ∀ s t, 0 ≤ s → s ≤ t → dist (targetPos w0 s) (targetPos w0 t) ≤ 1 * (t - s) := by
    intro s t _ hst
    rw [hp0, hp0, dist_line, abs_le]
    constructor <;> nlinarith
  have hT1 : ∀ s t, 0 ≤ s → s ≤ t → dist (targetPos w1 s) (targetPos w1 t) ≤ 1 * (t - s) := by
    intro s t _ hst
    rw [hp1, hp1, dist_line, abs_le]
    constructor <;> nlinarith
  let E : Set ℝ := ⋃ j : Fin alg.k,
      ((Set.Ici 0 ∩ (fun v => alg.γ w0 j v - targetPos w0 v) ⁻¹' {0}) ∪
        (Set.Ici 0 ∩ (fun v => alg.γ w1 j v - targetPos w1 v) ⁻¹' {0}))
  have hmem : ∀ v, v ∈ E ↔ 0 ≤ v ∧ ∃ j, alg.γ w0 j v = targetPos w0 v ∨
      alg.γ w1 j v = targetPos w1 v := by
    intro v
    simp only [E, Set.mem_iUnion, Set.mem_union, Set.mem_inter_iff,
      Set.mem_Ici, Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
    constructor
    · rintro ⟨j, ⟨hv, hj⟩ | ⟨hv, hj⟩⟩
      · exact ⟨hv, j, Or.inl hj⟩
      · exact ⟨hv, j, Or.inr hj⟩
    · rintro ⟨hv, j, hj | hj⟩
      · exact ⟨j, Or.inl ⟨hv, hj⟩⟩
      · exact ⟨j, Or.inr ⟨hv, hj⟩⟩
  have hclosed : IsClosed E :=
    isClosed_iUnion_of_finite fun j => (hunit w0 hw0 hT0 j).union (hunit w1 hw1 hT1 j)
  have ht0E : t0 ∈ E := (hmem t0).2 ⟨ht00, j0, Or.inl (hcap0 j0)⟩
  have ht1E : t1 ∈ E := (hmem t1).2 ⟨ht10, j0, Or.inr (hcap1 j0)⟩
  have hbdd : BddBelow E := ⟨0, fun v hv => ((hmem v).1 hv).1⟩
  set τ := sInf E with hτ
  have hτE : τ ∈ E := hclosed.csInf_mem ⟨t0, ht0E⟩ hbdd
  have hτle : ∀ v ∈ E, τ ≤ v := fun v hv => csInf_le hbdd hv
  obtain ⟨hτ0, j, hj⟩ := (hmem τ).1 hτE
  have hsame : SameKnown axes.knowledge w0 w1 := ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hbefore : ∀ i s, 0 ≤ s → s < τ → alg.γ w0 i s = alg.γ w1 i s := by
    intro i s hs hsτ
    by_contra hne
    obtain ⟨j, v, hv0, hvs, hmet⟩ := (hcomm w0 w1 hw0 hw1).met hsame i s hs hne
    linarith [hτle v ((hmem v).2 ⟨hv0, j, hmet⟩)]
  have hat : ∀ i, alg.γ w0 i τ = alg.γ w1 i τ := by
    intro i
    rcases eq_or_lt_of_le hτ0 with h0 | hpos
    · rw [← h0, hstart w0 hw0 i, hstart w1 hw1 i]
    · apply dist_le_zero.mp
      by_contra hneg
      push Not at hneg
      set D := dist (alg.γ w0 i τ) (alg.γ w1 i τ)
      set δ := min τ (D / 4) with hδ
      have hδpos : 0 < δ := lt_min hpos (by linarith)
      have hδτ : δ ≤ τ := min_le_left _ _
      have hδD : δ ≤ D / 4 := min_le_right _ _
      have hs0 : 0 ≤ τ - δ := by linarith
      have heq := hbefore i (τ - δ) hs0 (by linarith)
      have h1 := hsp w0 hw0 i (τ - δ) τ hs0 (by linarith)
      have h2 := hsp w1 hw1 i (τ - δ) τ hs0 (by linarith)
      have htri := dist_triangle (alg.γ w0 i τ) (alg.γ w0 i (τ - δ)) (alg.γ w1 i τ)
      rw [dist_comm (alg.γ w0 i τ) (alg.γ w0 i (τ - δ))] at htri
      nth_rewrite 2 [heq] at htri
      linarith
  have hnn : ∀ s, 0 ≤ s → 0 ≤ d + u * s := fun s hs => by nlinarith
  have key : ∀ T t, t ≤ T * (d / (1 - u)) → d + u * τ ≤ τ →
      (d + u * τ) + (d + u * t) ≤ t - τ → (3 - u) / (1 - u) ≤ T := by
    intro T t hT h1 h2
    rw [← mul_div_assoc, le_div_iff₀ hv] at hT
    rw [div_le_iff₀ hv]
    have h3 : d ≤ (1 - u) * τ := by linarith
    have h4 : 2 * d + (1 + u) * τ ≤ T * d := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hv.le
    have h6 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 + u)
    have h7 : d * (3 - u) ≤ d * (T * (1 - u)) := by linarith
    exact le_of_mul_le_mul_left h7 (by linarith)
  rcases hj with hj | hj
  · right
    have h1 := hsp w0 hw0 j 0 τ le_rfl hτ0
    rw [hstart w0 hw0 j, hj, hp0, ← linePoint_zero, dist_line, one_mul, zero_sub, abs_neg,
      abs_of_nonneg (hnn τ hτ0), sub_zero] at h1
    have h2 := hsp w1 hw1 j τ t1 hτ0 (hτle t1 ht1E)
    rw [← hat j, hj, hcap1 j, hp0, hp1, dist_line, one_mul,
      show d + u * τ - -(d + u * t1) = (d + u * τ) + (d + u * t1) by ring,
      abs_of_nonneg (by linarith [hnn τ hτ0, hnn t1 ht10])] at h2
    exact key _ t1 ht1T h1 h2
  · left
    have h1 := hsp w1 hw1 j 0 τ le_rfl hτ0
    rw [hstart w1 hw1 j, hj, hp1, ← linePoint_zero, dist_line, one_mul, zero_sub, neg_neg,
      abs_of_nonneg (hnn τ hτ0), sub_zero] at h1
    have h2 := hsp w0 hw0 j τ t0 hτ0 (hτle t0 ht0E)
    rw [hat j, hj, hcap0 j, hp0, hp1, dist_line, one_mul,
      show -(d + u * τ) - (d + u * t0) = -((d + u * τ) + (d + u * t0)) by ring, abs_neg,
      abs_of_nonneg (by linarith [hnn τ hτ0, hnn t0 ht00])] at h2
    exact key _ t0 ht0T h1 h2

/-- **The printed bound of [Coleman2022Line], Theorem 16, fails wherever it is below
`(3-u)/(1-u)`**: every algorithm of the model misses it on one of the two sides at `(d, u)`. -/
theorem coleman2022_fails_of_lt {d u : ℝ} (hd : 1 ≤ d) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hlt : coleman2022Bound d u < (3 - u) / (1 - u)) (alg : model_line_one_away_none.Algo) :
    ∃ w : model_line_one_away_none.World, model_line_one_away_none.admits alg w ∧
      model_line_one_away_none.realParam .targetDist w = d ∧
      model_line_one_away_none.realParam .targetSpeed w = u ∧
      ¬ (model_line_one_away_none.Solves alg w ∧
        model_line_one_away_none.cost alg w ≤ coleman2022Bound d u) := by
  obtain ⟨alg, hadm⟩ := alg
  have hwf : ∀ r : ℕ, r < 2 → WellFormed axes_line_one_away_none (awayInst alg.k r d u) :=
    fun r hr => ⟨hadm.1, ⟨rfl, hr⟩, rfl, hd, hu0, fun _ => hu1⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hs0, hc0⟩ := hcon ⟨_, hwf 0 (by norm_num)⟩ rfl rfl rfl
  obtain ⟨hs1, hc1⟩ := hcon ⟨_, hwf 1 (by norm_num)⟩ rfl rfl rfl
  rcases away_pair_lower axes_line_one_away_none rfl rfl alg hadm hd hu0 hu1 hs0 hs1 with h | h
  · exact absurd (h.trans hc0) (not_le.mpr hlt)
  · exact absurd (h.trans hc1) (not_le.mpr hlt)

/-- For `M ≤ 8/7` the printed bound of [Coleman2022Line] is below `(3-u)/(1-u)`. -/
lemma coleman2022Bound_lt_small {d u : ℝ} (hd : 1 ≤ d) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hM : awayM d u ≤ 8 / 7) : coleman2022Bound d u < (3 - u) / (1 - u) := by
  have hdp : 0 < d := by linarith
  have hv : 0 < 1 - u := by linarith
  have hM1 : 1 ≤ awayM d u := one_le_awayM hd
  have hform : coleman2022Bound d u = 1 +
      16 * ((Real.logb 2 (Real.logb 2 (awayM d u)) + 3) * Real.logb 2 (awayM d u) ^ 2 *
        awayM d u ^ 8) / d := by
    unfold coleman2022Bound; ring
  rw [hform]
  generalize awayM d u = M at hM hM1 ⊢
  have hL0 : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) hM1
  have hL1 : Real.logb 2 M ≤ 1 / 5 := by
    have h : M ^ 5 ≤ (2 : ℝ) ^ 1 :=
      le_trans (pow_le_pow_left₀ (by linarith) hM 5) (by norm_num)
    have := mul_logb_le (by linarith) 1 5 h
    push_cast at this; linarith
  have hX : (Real.logb 2 (Real.logb 2 M) + 3) * Real.logb 2 M ^ 2 ≤ 7 / 250 := by
    generalize Real.logb 2 M = L at hL0 hL1 ⊢
    rcases hL0.eq_or_lt with h0 | hpos
    · rw [← h0]; norm_num
    · rw [logb_add_three hpos]
      have h : (8 * L) ^ 10 ≤ (2 : ℝ) ^ 7 :=
        le_trans (pow_le_pow_left₀ (by positivity) (by linarith : 8 * L ≤ 8 / 5) 10)
          (by norm_num)
      have h7 := mul_logb_le (by positivity) 7 10 h
      push_cast at h7
      have hsq : L ^ 2 ≤ (1 / 5) ^ 2 := pow_le_pow_left₀ hL0 hL1 2
      have := mul_le_mul_of_nonneg_right (by linarith : Real.logb 2 (8 * L) ≤ 7 / 10)
        (by positivity : 0 ≤ L ^ 2)
      linarith
  have hM8 : M ^ 8 ≤ 3 := le_trans (pow_le_pow_left₀ (by linarith) hM 8) (by norm_num)
  have hM80 : 0 ≤ M ^ 8 := by positivity
  have h1 := mul_le_mul_of_nonneg_right hX hM80
  have h2 : 16 * ((Real.logb 2 (Real.logb 2 M) + 3) * Real.logb 2 M ^ 2 * M ^ 8) / d < 2 := by
    rw [div_lt_iff₀ hdp]; linarith
  have h3 : 3 ≤ (3 - u) / (1 - u) := by rw [le_div_iff₀ hv]; linarith
  linarith

/-- **The printed bound of [Coleman2022Line], Theorem 16, fails at every `(d, u)` with
`max {d, 1/(1-u)} ≤ 8/7`**, for every algorithm of the model. -/
theorem coleman2022_fails_small {d u : ℝ} (hd : 1 ≤ d) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hM : awayM d u ≤ 8 / 7) (alg : model_line_one_away_none.Algo) :
    ∃ w : model_line_one_away_none.World, model_line_one_away_none.admits alg w ∧
      model_line_one_away_none.realParam .targetDist w = d ∧
      model_line_one_away_none.realParam .targetSpeed w = u ∧
      ¬ (model_line_one_away_none.Solves alg w ∧
        model_line_one_away_none.cost alg w ≤ coleman2022Bound d u) :=
  coleman2022_fails_of_lt hd hu0 hu1 (coleman2022Bound_lt_small hd hu0 hu1 hM) alg

/-- No domain of parameters that contains a pair `(d, u)` with `max {d, 1/(1-u)} ≤ 8/7` carries the
printed bound of [Coleman2022Line], Theorem 16. -/
theorem coleman2022_away_none_not_on (P : ℝ → ℝ → Prop) {d u : ℝ} (hd : 1 ≤ d) (hu0 : 0 ≤ u)
    (hu1 : u < 1) (hM : awayM d u ≤ 8 / 7) (hP : P d u) :
    ¬ RClaimAt model_line_one_away_none Bound.finite Bound.finite Bound.finite
      (fun w => P (model_line_one_away_none.realParam .targetDist w)
        (model_line_one_away_none.realParam .targetSpeed w))
      (fun w => coleman2022Bound (model_line_one_away_none.realParam .targetDist w)
        (model_line_one_away_none.realParam .targetSpeed w)) := by
  rintro ⟨alg, -, -, -, -, h⟩
  obtain ⟨w, hadm, hwd, hwu, hnot⟩ := coleman2022_fails_small hd hu0 hu1 hM alg
  have := h w hadm (by simp only [hwd, hwu]; exact hP)
  simp only [hwd, hwu] at this
  exact hnot this

/-- **[Coleman2022Line], Theorem 16, as printed, is false over the model**: at `d = 1`, `u = 0` the
printed bound is `1`, and no algorithm attains it on both sides. -/
theorem coleman2022_away_none_not_all :
    ¬ RClaimAt model_line_one_away_none Bound.finite Bound.finite Bound.finite
      (fun _ => True)
      (fun w => coleman2022Bound (model_line_one_away_none.realParam .targetDist w)
        (model_line_one_away_none.realParam .targetSpeed w)) :=
  coleman2022_away_none_not_on (fun _ _ => True) (d := 1) (u := 0) le_rfl le_rfl (by norm_num)
    (by norm_num [awayM]) trivial

end MobilityMatters.Survey.MovingTargetSearch.AwayNoneBounds

#print axioms MobilityMatters.Survey.MovingTargetSearch.AwayNoneBounds.coleman2022_away_none_upper
#print axioms MobilityMatters.Survey.MovingTargetSearch.AwayNoneBounds.jawhar2026_away_none_upper
#print axioms MobilityMatters.Survey.MovingTargetSearch.AwayNoneBounds.coleman2022_away_none_not_all
