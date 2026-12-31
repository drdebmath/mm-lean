module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesTransfer

/-!
# Online exploration, variant `estimates`: the least debt of a component, and better bounds for `ϑ` near `2.4` and near `2.7`

Hub task #7529, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Results.**
1. The debt `(8 S - 4)/3` of `EstimatesTransfer` is not the least one.  It belongs to levels of weight `s = 1/2`.  With the best weight,
   every debt above `debtLimit S = 1/(1 + S - √(S² + 2 S - 2))` is reached, at the same price for all pass counts, and no chain of
   such levels does better, also if every level has its own weights.
2. For `477/200 ≤ ϑ < 49/20` and `107/40 ≤ ϑ < 14/5` no algorithm has a ratio below `debtStepBound ϑ`, which is above the best bound
   known before, `EstimatesTransfer.transferBound`, on these ranges (`transferBound_lt_debtStep`).

**Row E2 is not proved here**: it stays open for `5/3 < ϑ < 941/251`.

| `ϑ` from | weight `s` | debt `D` | `(8 S - 4)/3` | this file | known before |
|---|---|---|---|---|---|
| `477/200` | `277/400` | `0.5244` | `0.608` | `216/125 = 1.728` | at most `1.7277` up to `ϑ = 12/5` |
| `12/5` | `7/10` | `0.5383` | `0.612` | `1081/625 = 1.7296` | at most `1.7294` up to `ϑ = 97/40` |
| `97/40` | `57/80` | `0.5614` | `0.617` | `8657/5000 = 1.7314` | at most `1.7312` up to `ϑ = 49/20` |
| `107/40` | `2/5` | `0.7059` | `0.712` | `1767/1000` | `1.7625` |
| `27/10` | `2/5` | `0.7128` | `0.722` | `8853/5000 = 1.7706` | `1.77` |
| `11/4` | `19/50` | `0.7245` | `0.738` | `2221/1250 = 1.7768` | `1.77` |

## The idea

* *One level.*  A level with weights `s` and `r ≤ s` turns debt `D` into every debt above `(D s + S - s)/(1 - s + r (1 - s/2))`
  (`EstimatesTransfer.transfer_step`).  With `r = s` the fixed point is `(S - s)/(1 - s - s²/2)`.
* *The best weight* (`debtRoot`) is `x = S - √(S² + 2 S - 2)`, the smaller root of `x² - 2 S x + 2 - 2 S`.  There the fixed point is
  `1/(1 + x)`.  The reason is the identity `(S - s)(1 + x) - (1 - s - s²/2) = (s - x)²/2` (`debtLimit_mul_le`).
* *No chain is better* (`debt_levels_lower`).  By this identity a level of any weight keeps a debt above `1/(1 + x)` above it.  The least-debt statements `debt_levels_iff` and `debt_transfer` need `√3 - 1 < S < 1` and `2 debtRoot S ≤ σ`.
* *The games `debtGameA`–`debtGameC`* have `S = 91/125`, `456/625`, `3657/5000`, all below `√3 - 1`; `debt_levels_iff` and `debt_transfer` do not apply to them.  They use `transfer_debt` with `s = r` instead.
* *The debt is below `1` for every `S < 1`* (`debt_every_target`).  So the debt does not stop the method at the ratio `15/8`.  It does stop at
  the ratio `2`: for `S ≥ 1` every chain has a debt above `1` (`debt_levels_two`).
* *Below `S = 3/4`* the best weight is above `1/2` and needs `2 x ≤ σ`.  If `σ` is smaller, `s = σ/2` still beats `1/2` for `ϑ > 2`
  (`debt_transfer_wide`, `debt_wide_lt_half`).  The games near `ϑ = 2.4` use this.
* *The games* are those of `EstimatesTransfer`: a start, an end, one plain inner node, two components, and its check `transferCheck`
  (`decide +kernel`).  `debt_of_check` takes the component as a hypothesis, `transfer_debt` supplies it.

## Numerical search (not used in the proofs; about 15 CPU-minutes, local, so NOT upper limits)

The five-node game with two components and the debts proved here.

| `ϑ` | ratio found | known before |
|---|---|---|
| `2.3` | `1.7117` (no gain) | `1.7206` |
| `2.36` | `1.7245` (no gain) | `1.7249` |
| `2.38` | `1.7276` | `1.7263` |
| `2.385` | `1.7284` | `1.7267` |
| `2.4` | `1.7298` | `1.7277` |
| `2.425` | `1.7317` | `1.7294` |
| `2.675` | `1.7677` | `1.7625` |
| `2.7` | `1.7710` | `1.77` |
| `2.75` | `1.7773` | `1.77` |
| `2.79` | `1.7822` | `1.77` |
| `2.89` | `1.7937` (no gain) | `1.80` |

## Status

| source | Lean | status |
|---|---|---|
| (none) the debts of all chains of levels, each with its own weights | `debt_levels_iff` | PROVED (hypotheses: `√3 - 1 < S < 1`, `2 debtRoot S ≤ σ`) |
| (none) no chain has a debt of `debtLimit S` or less | `debt_levels_lower` | PROVED (hypotheses: `√3 - 1 < S`, `DebtLevels σ S D`) |
| (none) a debt above `1` for `S ≥ 1` | `debt_levels_two` | PROVED (hypotheses: `1 ≤ S`, `DebtLevels σ S D`) |
| (none) components with every debt above `debtLimit S`, at the price of all pass counts | `debt_transfer` | PROVED (hypotheses: `√3 - 1 < S < 1`, `2 debtRoot S ≤ σ`, `debtLimit S < D`) |
| (none) a debt below `(8 S - 4)/3` and below `1` | `debt_better`, `debtLimit_lt_half` | PROVED (hypotheses: `1 ≤ σ`, `3/4 < S < 1`; for the second `√3 - 1 < S ≠ 3/4`) |
| (none) a debt below `1` for every target below `2` | `debt_every_target` | PROVED (hypotheses: `1 ≤ σ`, `S < 1`) |
| (none) the weight `σ/2` | `debt_transfer_wide`, `debt_wide_lt_half` | PROVED (hypotheses: `σ/2 + σ²/8 < 1`; for the first `0 < σ ≤ 2`, `(S - σ/2)/(1 - σ/2 - σ²/8) < D`; for the second `1 < σ`, `S (10 + 2 σ) < 8 + σ`) |
| (none) from the check to a ratio, for any component | `debt_meets`, `debt_of_check` | PROVED (hypotheses: the table `C` has `7` numbers and is valid for `p/q`, `0 < q`, `L0, L1, N > 0`, `TransferTours Ts`, `Ts ≠ []`, the check succeeds, `D (L0 + L1) N ≤ B`; for the second also: `q ≤ p`, `D < 1`, `TransferDebt (p/q - 1) (M/N - 1) D`, the algorithm explores every instance, `p/q ≤ θ`) |
| (none) instances that meet these hypotheses | `debt_instances`, `debt_nonvacuous` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7 with the six values above for `min(ϑ, 2)` | `ratio_ge_debtA` … `ratio_ge_debtF`, `ratio_ge_debtStep` | PROVED (hypotheses: the algorithm explores every instance; `θ` at least the entry of the first table) |
| (none) the best bound so far on `model_estimates`, for all `ϑ ≥ 1` | `needsAt_debtBound`, `transferBound_le_debtBound` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* The bound `min(ϑ, 2)` for `5/3 < ϑ < 941/251`, and a better bound than before outside the two ranges of result 2.
* The least debt of components that are not chains of the levels of `EstimatesShort`: levels with unequal inner parts, with two modes
  (`EstimatesTargets`), or that are not chains.  `debt_levels_lower` says nothing about them.
* The least debt for `σ < 2 debtRoot S`, where only the weight `σ/2` is used here.
* Games with more nodes or more components.  Randomised algorithms.
-/

@[expose] public section

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDebt

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.EstimatesLower
open MobilityMatters.Survey.OnlineExploration.EstimatesWide
open MobilityMatters.Survey.OnlineExploration.EstimatesShort
open MobilityMatters.Survey.OnlineExploration.EstimatesPorts
open MobilityMatters.Survey.OnlineExploration.EstimatesTransfer

/-! ## The best weight of a level, and the least debt -/

/-- The best weight `s` of a level for the target `1 + S`: the smaller root of `s² - 2 S s + 2 - 2 S`. -/
noncomputable def debtRoot (S : ℝ) : ℝ := S - √(S ^ 2 + 2 * S - 2)

/-- **The least debt** for the target `1 + S`. -/
noncomputable def debtLimit (S : ℝ) : ℝ := 1 / (1 + debtRoot S)

theorem debt_disc {S : ℝ} (h : √3 - 1 < S) : 0 < S ^ 2 + 2 * S - 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have := mul_pos (show 0 < S + 1 - √3 by linarith) (show 0 < S + 1 + √3 by linarith [Real.sqrt_nonneg 3])
  nlinarith

theorem debt_pos {S : ℝ} (h : √3 - 1 < S) : 0 < S := by
  have : (1 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- The equation of the best weight. -/
theorem debtRoot_eq {S : ℝ} (h : √3 - 1 < S) : S * (1 + debtRoot S) = 1 + debtRoot S ^ 2 / 2 := by
  have := Real.sq_sqrt (debt_disc h).le
  unfold debtRoot
  nlinarith

theorem debtRoot_lt {S : ℝ} (h : √3 - 1 < S) : debtRoot S < S := by
  have := Real.sqrt_pos.2 (debt_disc h)
  unfold debtRoot
  linarith

theorem debtRoot_add_pos {S : ℝ} (h : √3 - 1 < S) : 0 < 1 + debtRoot S := by
  have h0 := debt_pos h
  have : √(S ^ 2 + 2 * S - 2) < S + 1 := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  unfold debtRoot
  linarith

theorem debtRoot_pos {S : ℝ} (h : √3 - 1 < S) (h1 : S < 1) : 0 < debtRoot S := by
  have : √(S ^ 2 + 2 * S - 2) < S := (Real.sqrt_lt' (debt_pos h)).2 (by linarith)
  unfold debtRoot
  linarith

/-- For `S ≥ 3/4` the best weight is at most `1/2`, so that it can be used for every `ϑ ≥ 2`. -/
theorem debtRoot_le_half {S : ℝ} (h : 3 / 4 ≤ S) : debtRoot S ≤ 1 / 2 := by
  have : S - 1 / 2 ≤ √(S ^ 2 + 2 * S - 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  unfold debtRoot
  linarith

/-- No weight `s` beats the best one. -/
theorem debtLimit_mul_le {S : ℝ} (h : √3 - 1 < S) (s : ℝ) : debtLimit S * (1 - s - s ^ 2 / 2) ≤ S - s := by
  have h1 := debtRoot_eq h
  unfold debtLimit
  rw [div_mul_eq_mul_div, div_le_iff₀ (debtRoot_add_pos h), one_mul]
  nlinarith [sq_nonneg (s - debtRoot S)]

theorem debtLimit_pos {S : ℝ} (h : √3 - 1 < S) : 0 < debtLimit S := one_div_pos.2 (debtRoot_add_pos h)

theorem debtLimit_le {S : ℝ} (h : √3 - 1 < S) : debtLimit S ≤ S := by
  unfold debtLimit
  rw [div_le_iff₀ (debtRoot_add_pos h), debtRoot_eq h]
  nlinarith [sq_nonneg (debtRoot S)]

/-- The best weight attains the least debt. -/
theorem debtLimit_mul {S : ℝ} (h : √3 - 1 < S) :
    debtLimit S * (1 - debtRoot S - debtRoot S ^ 2 / 2) = S - debtRoot S := by
  have h1 := debtRoot_eq h
  unfold debtLimit
  rw [div_mul_eq_mul_div, div_eq_iff (debtRoot_add_pos h).ne', one_mul]
  nlinarith

theorem debtRoot_gap {S : ℝ} (h : √3 - 1 < S) : 0 < 1 - debtRoot S - debtRoot S ^ 2 / 2 := by
  have h1 := debtRoot_eq h
  have := mul_pos (sub_pos.2 (debtRoot_lt h)) (debtRoot_add_pos h)
  nlinarith

/-- **The least debt is below `1` for every target below `2`.** -/
theorem debtLimit_lt_one {S : ℝ} (h : √3 - 1 < S) (h1 : S < 1) : debtLimit S < 1 := (debtLimit_le h).trans_lt h1

/-- **The least debt is below `(8 S - 4)/3`**, the debt of the weight `1/2`, except at `S = 3/4`, where both are `2/3`. -/
theorem debtLimit_lt_half {S : ℝ} (h : √3 - 1 < S) (hS : S ≠ 3 / 4) : debtLimit S < (8 * S - 4) / 3 := by
  have h1 := debtRoot_eq h
  have hx : 1 / 2 - debtRoot S ≠ 0 := by
    intro h0
    rw [show debtRoot S = 1 / 2 by linarith] at h1
    exact hS (by linarith)
  have := sq_pos_of_ne_zero hx
  unfold debtLimit
  rw [div_lt_iff₀ (debtRoot_add_pos h)]
  nlinarith

/-! ## All chains of levels -/

/-- **The debts of all chains of levels.**  Start with one edge, and put any number of levels of `EstimatesTransfer.transfer_step` on it.
Every level may have its own weights `s` and `r`. -/
inductive DebtLevels (σ S : ℝ) : ℝ → Prop
  | base (s : ℝ) (hs0 : 0 < s) (h1 : s ≤ 1) (hsσ : s ≤ σ) : DebtLevels σ S ((1 + S) / s)
  | step (D D' s r : ℝ) (hs0 : 0 < s) (h1 : s ≤ 1) (hsσ : s ≤ σ) (hr0 : 0 ≤ r) (hrs : r ≤ s) (hrσ : 2 * r ≤ σ)
      (hgap : 2 * s - 1 < r * (1 - s / 2)) (hD : D * s + (S - s) < D' * (1 - s + r * (1 - s / 2)))
      (h : DebtLevels σ S D) : DebtLevels σ S D'

/-- Every such chain is a component with this debt, as the next level or the game needs it. -/
theorem DebtLevels.pair {σ S D : ℝ} (h : DebtLevels σ S D) : TransferPairDebt σ S D := by
  induction h with
  | base s hs0 h1 hsσ => exact transfer_base hs0 h1 hsσ
  | step D D' s r hs0 h1 hsσ hr0 hrs hrσ hgap hD _ ih => exact (transfer_step hs0 h1 hsσ hr0 hrs hrσ hgap hD ih).pair

/-- **No chain of levels has a debt of `debtLimit S` or less**, whatever the weights of its levels are, for every `σ`. -/
theorem debt_levels_lower {σ S D : ℝ} (hS : √3 - 1 < S) (h : DebtLevels σ S D) : debtLimit S < D := by
  have h0 := debt_pos hS
  have hL := debtLimit_pos hS
  induction h with
  | base s hs0 h1 _ =>
    have : 1 + S ≤ (1 + S) / s := by rw [le_div_iff₀ hs0]; nlinarith
    linarith [debtLimit_le hS]
  | step D D' s r hs0 h1 _ hr0 hrs _ hgap hD _ ih =>
    have hc : 0 < 1 - s + r * (1 - s / 2) := by linarith
    have hr : r * (1 - s / 2) ≤ s * (1 - s / 2) := mul_le_mul_of_nonneg_right hrs (by linarith)
    have k1 := debtLimit_mul_le hS s
    have k2 := mul_lt_mul_of_pos_right ih hs0
    have k3 : debtLimit S * (1 - s + r * (1 - s / 2)) ≤ debtLimit S * (1 - s + s * (1 - s / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hL.le
    refine lt_of_mul_lt_mul_right (?_ : debtLimit S * (1 - s + r * (1 - s / 2)) < _) hc.le
    nlinarith

/-- **Every debt above `debtLimit S` is reached**, by levels that all have the weight `debtRoot S`. -/
theorem debt_levels_reach {σ S D : ℝ} (hS : √3 - 1 < S) (h1 : S < 1) (hσ : 2 * debtRoot S ≤ σ) (hD : debtLimit S < D) :
    DebtLevels σ S D := by
  have a0 := debtRoot_pos hS h1
  have a1 := debtRoot_lt hS
  have a2 := debtRoot_gap hS
  have a3 := debtLimit_mul hS
  have a4 := mul_lt_mul_of_pos_right hD a2
  have b1 : debtRoot S ≤ 1 := by linarith
  have b2 : debtRoot S ≤ σ := by linarith
  have b3 : 2 * debtRoot S - 1 < debtRoot S * (1 - debtRoot S / 2) := by nlinarith
  obtain ⟨D₁, k1, k2⟩ := ports_limit (P := DebtLevels σ S) (.base _ a0 b1 b2) a0 b1 b3
    (fun D D' hd h => .step D D' _ _ a0 b1 b2 a0.le le_rfl hσ b3 hd h) (D := D) (by nlinarith)
  exact .step _ _ _ _ a0 b1 b2 a0.le le_rfl hσ b3 k1 k2

/-- **The debts of the chains are exactly those above `debtLimit S`.** -/
theorem debt_levels_iff {σ S D : ℝ} (hS : √3 - 1 < S) (h1 : S < 1) (hσ : 2 * debtRoot S ≤ σ) :
    DebtLevels σ S D ↔ debtLimit S < D := ⟨debt_levels_lower hS, debt_levels_reach hS h1 hσ⟩

/-- **For the target `2` and above, chains of levels have a debt above `1`**: they cannot be used in `transfer_value`. -/
theorem debt_levels_two {σ S D : ℝ} (hS : 1 ≤ S) (h : DebtLevels σ S D) : 1 < D := by
  have h3 : √3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hS' : √3 - 1 < S := by linarith
  refine lt_of_le_of_lt ?_ (debt_levels_lower hS' h)
  have : S ≤ √(S ^ 2 + 2 * S - 2) := Real.le_sqrt_of_sq_le (by linarith)
  unfold debtLimit
  rw [le_div_iff₀ (debtRoot_add_pos hS')]
  unfold debtRoot
  linarith

/-! ## Components with a smaller debt, at the price of all pass counts -/

/-- **A component with every debt above `debtLimit S`**, at the price `k - 1` for `k` passes. -/
theorem debt_transfer {σ S D : ℝ} (hS : √3 - 1 < S) (h1 : S < 1) (hσ : 2 * debtRoot S ≤ σ) (hD : debtLimit S < D) :
    TransferDebt σ S D := by
  have a0 := debtRoot_pos hS h1
  have a1 := debtRoot_lt hS
  have a2 := debtRoot_gap hS
  have a3 := debtLimit_mul hS
  have a4 := mul_lt_mul_of_pos_right hD a2
  exact transfer_debt a0 (by linarith) (by linarith) a0.le le_rfl hσ (by nlinarith) (by nlinarith)

/-- **For `ϑ ≥ 2` and `S > 3/4` there is a component whose debt is below `(8 S - 4)/3`.** -/
theorem debt_better {σ S : ℝ} (hσ : 1 ≤ σ) (h0 : 3 / 4 < S) (h1 : S < 1) :
    ∃ D, D < (8 * S - 4) / 3 ∧ D < 1 ∧ TransferDebt σ S D := by
  have h3 : √3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hS : √3 - 1 < S := by linarith
  obtain ⟨D, k1, k2⟩ := exists_between (lt_min (debtLimit_lt_half hS h0.ne') (debtLimit_lt_one hS h1))
  exact ⟨D, k2.trans_le (min_le_left _ _), k2.trans_le (min_le_right _ _),
    debt_transfer hS h1 (by linarith [debtRoot_le_half h0.le]) k1⟩

/-- **The debt does not stop the method at `15/8`**: for `ϑ ≥ 2` every target below `2` has a component with a debt below `1`. -/
theorem debt_every_target {σ S : ℝ} (hσ : 1 ≤ σ) (h1 : S < 1) : ∃ D, D < 1 ∧ TransferDebt σ S D := by
  rcases lt_or_ge (3 / 4) S with h | h
  · obtain ⟨D, -, k2, k3⟩ := debt_better hσ h h1
    exact ⟨D, k2, k3⟩
  · exact ⟨3 / 4, by norm_num, transfer_debt_half hσ (by linarith)⟩

/-- **Below `S = 3/4` with the weight `s = σ/2`**: every debt above `(S - σ/2)/(1 - σ/2 - σ²/8)`. -/
theorem debt_transfer_wide {σ S D : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hgap : σ / 2 + σ ^ 2 / 8 < 1)
    (hD : (S - σ / 2) / (1 - σ / 2 - σ ^ 2 / 8) < D) : TransferDebt σ S D := by
  rw [div_lt_iff₀ (by linarith)] at hD
  exact transfer_debt (s := σ / 2) (r := σ / 2) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
    (by nlinarith) (by nlinarith)

/-- **This debt is below `(8 S - 4)/3`** for `ϑ > 2` and `S < (8 + σ)/(10 + 2 σ)`. -/
theorem debt_wide_lt_half {σ S : ℝ} (hσ : 1 < σ) (hgap : σ / 2 + σ ^ 2 / 8 < 1) (hS : S * (10 + 2 * σ) < 8 + σ) :
    (S - σ / 2) / (1 - σ / 2 - σ ^ 2 / 8) < (8 * S - 4) / 3 := by
  rw [div_lt_iff₀ (by linarith)]
  have := mul_pos (sub_pos.2 hσ) (sub_pos.2 hS)
  nlinarith

/-- **The hypotheses can be met**: at `ϑ = 2`, `S = 4/5` a chain has debt `4/5`, and a component has a debt below `4/5 = (8 S - 4)/3`;
at `ϑ = 12/5`, `S = 7296/10000` the weight `σ/2` gives debt `5383/10000`, below `(8 S - 4)/3`. -/
theorem debt_instances : DebtLevels 1 (4 / 5) (4 / 5) ∧ (∃ D, D < 4 / 5 ∧ TransferDebt 1 (4 / 5) D) ∧
    TransferDebt (7 / 5) (7296 / 10000) (5383 / 10000) ∧ (5383 / 10000 : ℝ) < (8 * (7296 / 10000) - 4) / 3 := by
  have h3 : √3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hS : √3 - 1 < (4 / 5 : ℝ) := by linarith
  refine ⟨debt_levels_reach hS (by norm_num) ?_ ?_, ?_, debt_transfer_wide (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    by norm_num⟩
  · linarith [debtRoot_le_half (S := 4 / 5) (by norm_num)]
  · exact (debtLimit_lt_half hS (by norm_num)).trans_eq (by norm_num)
  · obtain ⟨D, k1, -, k3⟩ := debt_better (σ := 1) (S := 4 / 5) le_rfl (by norm_num) (by norm_num)
    exact ⟨D, k1.trans_eq (by norm_num), k3⟩

/-! ## Games with these components -/

section five

open EstimatesMiddle

variable {C : Compact} {p q : ℕ}

/-- **From a check to a game with the value `M / N` at debt `D`.**  `EstimatesTransfer.transfer_meets` without its condition on `D`,
which comes from the weight `1/2`. -/
theorem debt_meets {Ts : List (List ℕ)} {L0 L1 M N B : ℕ} {D : ℝ} (hn : C.n = 7) (hV : C.Valid p q) (hq : 0 < q)
    (h0 : 0 < L0) (h1 : 0 < L1) (hN : 0 < N) (hTs : TransferTours Ts) (hne : Ts ≠ [])
    (hc : transferCheck C Ts L0 L1 M N B = true) (hB : D * (L0 + L1) * N ≤ B) :
    ∃ H : TransferHost (Fin 3) (Fin 2) ((p : ℝ) / q - 1), (∃ l, H.Play l) ∧ H.Value ((M : ℝ) / N - 1) D := by
  unfold transferCheck at hc
  simp only [force_eq] at hc
  obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.1 hc
  have hJ0 : transferTab (transferStart (Nat.div (Nat.sub (Nat.pow 2 1024) 1) 4294967295)) false false 0 = 0 := by decide +kernel
  revert g1 g2 hJ0
  generalize Nat.div (Nat.sub (Nat.pow 2 1024) 1) 4294967295 = J
  intro g1 g2 hJ0
  have hP : Compact.Packed C ⟨pack C.lo, pack C.hi, J, Nat.mul 2147483648 J⟩ := by
    intro x hx y hy
    have h3 := List.all_eq_true.1 (List.all_eq_true.1 g1 x (List.mem_range.2 (by omega))) y (List.mem_range.2 (by omega))
    obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.1 h3
    rw [hn]
    exact ⟨Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5⟩
  have hs0 : (Compact.after (List.range C.n) 0 [0]) = ([1, 2, 3, 4, 5, 6], 0) := by rw [hn]; decide
  have hw := transfer_of_scan (p := p) (q := q) hn hV hP hTs 7 _ _ _ _ ?_ ?_ ?_ ?_ ?_ g2
  · have hval := transfer_five_value (g₀ := transferTab (transferStart J)) (S := (M : ℝ) / N - 1) (D := D) hn hV hq h0 h1 hTs hN hw
      hJ0 (by ring) hB
    obtain ⟨T, hT⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨transferHost C hn hV hq L0 L1 h0 h1, ⟨_, (transfer_tour_play hn hV hq h0 h1 hTs hT).1⟩, hval⟩
  · refine ⟨fun y hy hys _ => Compact.ew_eq hP _ 0 _ _ y (by omega) hy ?_, trivial⟩
    have h := Compact.hit_new (C := C) 0 y [] (List.range C.n) 0 (by simp) (by simp)
    have e2 : rem 0 (List.range C.n) = [1, 2, 3, 4, 5, 6] ∧ Compact.rnk (List.range C.n) 0 0 = 0 := by rw [hn]; decide
    simp only [Compact.after, e2.1, e2.2] at h
    exact h.symm
  · simp [Compact.ps]
  · simp [Compact.ps]
  · intro x
    simp only [Compact.ps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · exact hs0

/-- **From a check and a component to all algorithms**: `EstimatesTransfer.transfer_of_check` for a component of any debt `D < 1`. -/
theorem debt_of_check {Ts : List (List ℕ)} {L0 L1 M N B : ℕ} {D : ℝ} (hn : C.n = 7) (hV : C.Valid p q) (hq : 0 < q)
    (hpq : q ≤ p) (h0 : 0 < L0) (h1 : 0 < L1) (hN : 0 < N) (hTs : TransferTours Ts) (hne : Ts ≠ [])
    (hc : transferCheck C Ts L0 L1 M N B = true) (hD1 : D < 1) (hG : TransferDebt ((p : ℝ) / q - 1) ((M : ℝ) / N - 1) D)
    (hB : D * (L0 + L1) * N ≤ B) (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : (p : ℝ) / q ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ (M : ℝ) / N ≤ ratio A I := by
  obtain ⟨H, k1, k2⟩ := debt_meets hn hV hq h0 h1 hN hTs hne hc hB
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hσ : (1 : ℝ) ≤ (p : ℝ) / q := by rw [le_div_iff₀ hq', one_mul]; exact_mod_cast hpq
  have := transfer_value (θ := θ) H (by linarith)
    (by rw [add_sub_cancel]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hD1 hG k1 k2 A hsol (by linarith)
  rwa [add_sub_cancel] at this

end five

/-! ## The six games -/

section games

open EstimatesMiddle

def debtGameA : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 108555, 96812, 200116, 96812, 110447, 99208,
    108555, 0, 1, 61005, 72748, 72748, 131365,
    96812, 1, 0, 72748, 81184, 84491, 139800,
    200116, 61005, 72748, 0, 1, 72748, 141105,
    96812, 72748, 81184, 1, 0, 84491, 139800,
    110447, 72748, 84491, 72748, 84491, 0, 131912,
    99208, 131365, 139800, 141105, 139800, 131912, 0]
  hi := [0, 258903, 96812, 477276, 96812, 263416, 236611,
    258903, 0, 1, 145496, 173503, 173503, 313305,
    96812, 1, 0, 173503, 193623, 201511, 333423,
    477276, 145496, 173503, 0, 1, 173503, 336535,
    96812, 173503, 193623, 1, 0, 201511, 333423,
    263416, 173503, 201511, 173503, 201511, 0, 314610,
    236611, 313305, 333423, 336535, 333423, 314610, 0]
  tab := []
  tours := []
  off := [1237, 517, 157, 37, 7, 1, 0]
  msk := digits [
    0xc289113030291283030810184891830301a318b0a0646c181850c18303031830586063060b0e2a64c1c3848,
    0x81912414488101489020248902030a183030a18301840818188100c28910b030250a83030810184081818810,
    0x81014488101840818184081804084080c0d020140d020188100c188100c0c488100c85020240c83028918242,
    0x40804024020020084080440108022040210104080840808022040410100000c4080804604041004084080c48,
    0x80440108012040210104080840808012040410100000c408080420404100000404204041020200000000404,
    0x104080840808204041020104080840808204041020000040420404102020000000040440804204020020084,
    0x4021008408044080802204021004000020000410202081004000020000420402102004000020000820404102,
    0x210310200400002000021020108100400002000022040110200400003408080120401100840804401080120,
    0x1000008040000240802204011020040000340804011020108000040440804204021020000040404104,
    0x20000210201081004000020000410202081000004042040410202000000004042040410202000004000020,
    0x20208000000800200000000000000000800200000020008000000008200400002000000010000080400,
    0x2000000000000020000000000000000000020000002000800000000020000000000000000080020,
    0x8002000000002080000000082000000000000000000000000000000000000000000000000000000000000,
    0x20008000000000200000000000000000800200000020208000000800200000000000000,
    0x20000000000,
    0x0,
    0x0,
    0x80020000000000000000080020000002000800000080820000000000000000000000000000000000000000,
    0x8002000000000000000008002000000002080000000082000000000000000000000000000000080000,
    0x8000000800200000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000800000080020000000000000000000000000000000000000080020000000000000000080020000002,
    0x8002000000000000000000000000000000000000008002000,
    0x10000000000000000000000000000000000]
  pick := digits [
    0x404060606060606040405050404000001010100030302020202010101010101000001010100000001010000,
    0x1010101010101010101010101010101070707070a0a0707070707070a0a0b0b0b0a09090606060807070707,
    0xe0e06060c0c0d0d06060c0c070707070707070707070a0a0707070704040a0a040404040101010101010101,
    0x11151414111111131212121210101111111111111010050510100c0c0606060c0f0f0d0d0d0d060606060606,
    0x1010101006060606060606060606060606060606060606060606060612121212151512121212121216161111,
    0x707070704040707070700000707070701011717171705051212121212121212121215151212121210101515,
    0x1919121218181818191919190101181818180101121212121010121212120c0c121212120606171717170505,
    0x181818181818181804041a1a1a1a0404191919191919191918181818191919190c0c181818180c0c12121919,
    0x12121111111014140606061c070707071b1b1111111111111b1b1111111b1313010113131818181818181818,
    0x60606060606060616161e1e1e1e1111111111111d1d11111b1b1b1b11111b1b121212121515121212121212,
    0x1d1d0e1d181818181818181818181818181818181b1b1a1a1a1a1b1b1f1f0606060606060606060606060606,
    0x1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d0e0e1d1d1d1d0e1d1d1d1d1d1d1d1d1d1d081d1d1d1d0e0e0e1d1d1d,
    0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e1616202020200e0e0e0e0e0e20200e0e0e201d1d0e0e0e1d,
    0x70720200707072004040a0a040404041d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d0e0e0e0e,
    0x1818181804041a1a1a1a0404181818181818181818181b1b1818181804040a0a040404040707070707070707,
    0x1818181818181818181818181818181818181818181818181b1b1a1a1a1a1b1b181818181818181818181818,
    0x18181818181818181818181818181818]

/-- The offline plays used by `debtGameA`. -/
def debtToursA : List (List ℕ) := [[0, 5, 2, 1, 3, 4, 6], [0, 4, 3, 1, 2, 5, 6], [0, 1, 2, 5, 4, 3, 6], [0, 4, 3, 1, 2, 5, 3, 6], [0, 5, 4, 3, 1, 2, 6], [0, 2, 1, 3, 4, 5, 6], [0, 4, 3, 2, 1, 5, 6], [0, 4, 3, 1, 2, 5, 2, 6], [0, 5, 1, 2, 4, 3, 6], [0, 5, 3, 1, 2, 4, 3, 6], [0, 4, 3, 5, 3, 1, 2, 6], [0, 1, 2, 4, 3, 5, 6], [0, 5, 1, 2, 3, 4, 6], [0, 2, 1, 5, 4, 3, 6], [0, 2, 1, 5, 3, 4, 6], [0, 4, 3, 2, 1, 5, 3, 6], [0, 5, 4, 3, 2, 1, 6], [0, 2, 1, 4, 3, 5, 6], [0, 4, 3, 2, 1, 5, 1, 6], [0, 5, 2, 1, 4, 3, 6], [0, 2, 1, 4, 3, 5, 3, 6], [0, 4, 3, 5, 3, 2, 1, 6], [0, 2, 1, 4, 3, 5, 1, 6], [0, 2, 1, 3, 4, 5, 4, 6], [0, 4, 3, 1, 5, 1, 2, 6], [0, 4, 3, 1, 2, 5, 1, 6], [0, 5, 2, 1, 3, 4, 1, 6], [0, 5, 3, 4, 1, 2, 6], [0, 2, 1, 5, 1, 4, 3, 6], [0, 4, 3, 5, 1, 2, 6], [0, 4, 3, 5, 2, 1, 6], [0, 2, 1, 3, 4, 1, 5, 6], [0, 5, 3, 4, 2, 1, 6]]

theorem debtGameA_valid : debtGameA.Valid 477 200 := by decide +kernel

theorem debtToursA_ok : TransferTours debtToursA := by decide +kernel

theorem debtGameA_check : transferCheck debtGameA debtToursA 28008 28008 1728 1000 29374791 = true := by
  decide +kernel

/-- **`216/125` for every `θ ≥ 477/200`** (debt `D = 1311/2500`, weight `s = 277/400`). -/
theorem ratio_ge_debtA (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 477/200 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ 216/125 ≤ ratio A I := by
  obtain ⟨I, h1, h2⟩ := debt_of_check (D := 1311/2500) rfl debtGameA_valid (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) debtToursA_ok (by decide) debtGameA_check (by norm_num)
    (transfer_debt (s := 277/400) (r := 277/400) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num)) (by norm_num) A hsol θ (by push_cast; linarith)
  exact ⟨I, h1, le_trans (by norm_num) h2⟩

def debtGameB : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 110570, 98370, 185085, 98370, 112592, 99541,
    110570, 0, 1, 60999, 73199, 73199, 131753,
    98370, 1, 0, 73199, 81975, 85399, 140529,
    185085, 60999, 73199, 0, 1, 73199, 141874,
    98370, 73199, 81975, 1, 0, 85399, 140529,
    112592, 73199, 85399, 73199, 85399, 0, 132313,
    99541, 131753, 140529, 141874, 140529, 132313, 0]
  hi := [0, 265368, 98370, 444204, 98370, 270220, 238898,
    265368, 0, 1, 146397, 175677, 175677, 316207,
    98370, 1, 0, 175677, 196740, 204957, 337269,
    444204, 146397, 175677, 0, 1, 175677, 340497,
    98370, 175677, 196740, 1, 0, 204957, 337269,
    270220, 175677, 204957, 175677, 204957, 0, 317551,
    238898, 316207, 337269, 340497, 337269, 317551, 0]
  tab := []
  tours := []
  off := [1237, 517, 157, 37, 7, 1, 0]
  msk := digits [
    0xc289113030291283030810184891830301a318b0a0646c181850c18303031830586063060b0e2a64c1c3848,
    0x81912414488101489020248902030a183030a18301840818188100c28910b030250a83030810184081818810,
    0x81014488101840818184081804084080c0d020140d020188100c188100c0c488100c85020240c83028918242,
    0x40804024020020084080440108022040210104080840808022040410100000c4080804604041004084080c48,
    0x80440108012040210104080840808012040410100000c408080420404100000404204041020200000000404,
    0x104080840808204041020104080840808204041020000040420404102020000000040440804204020020084,
    0x4021008408044080802204021004000020000410202081004000020000420402102004000020000820404102,
    0x210310200400002000021020108100400002000022040110200400003408080120401100840804401080120,
    0x1000008040000240802204011020040000340804011020108000040440804204021020000040404104,
    0x20000210201081004000020000410202081000004042040410202000000004042040410202000004000020,
    0x20208000000800200000000000000000800200000020008000000008200400002000000010000080400,
    0x2000000000000020000000000000000000020000002000800000000020000000000000000080020,
    0x8002000000002080000000082000000000000000000000000000000000000000000000000000000000000,
    0x200080000000002000000000000000008002000000a0208000000800200000000000000,
    0x20000000000,
    0x0,
    0x0,
    0x80020000000000000000080020000002000800000080820000000000000000000000000000000000000000,
    0x8002000000000000000008002000000002080000000082000000000000000000000000000000080000,
    0x8000000800200000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000800000080020000000000000000000000000000000000000080020000000000000000080020000002,
    0x8002000000000000000000000000000000000000008002000,
    0x10000000000000000000000000000000000]
  pick := digits [
    0x404060606060606040405050404000001010100030302020202010101010101000001010100000001010000,
    0x1010101010101010101010101010101070707070a0a0707070707070a0a0b0b0b0a09090606060807070707,
    0xe0e06060c0c0d0d06060c0c070707070707070707070a0a0707070704040a0a040404040101010101010101,
    0x11151414111111131212121210101111111111111010050510100c0c0606060c0f0f0d0d0d0d060606060606,
    0x1010101006060606060606060606060606060606060606060606060612121212151512121212121216161111,
    0x707070704040707070700000707070701011717171705051212121212121212121215151212121210101515,
    0x1919121218181818191919190101181818180101121212121010121212120c0c121212120606171717170505,
    0x181818181818181804041a1a1a1a0404191919191919191918181818191919190c0c181818180c0c12121919,
    0x12121111111014140606061c070707071b1b1111111111111b1b1111111b1313010113131818181818181818,
    0x60606060606060616161e1e1e1e1111111111111d1d11111b1b1b1b11111b1b121212121515121212121212,
    0x1d1d0e1d181818181818181818181818181818181b1b1a1a1a1a1b1b1f1f0606060606060606060606060606,
    0x1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d0e0e1d1d1d1d0e1d1d1d1d1d1d1d1d1d1d081d1d1d1d0e0e0e1d1d1d,
    0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e1616202020200e0e0e0e0e0e20200e0e0e201d1d0e0e0e1d,
    0x70720200707072004040a0a040404041d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d0e0e0e0e,
    0x1818181804041a1a1a1a0404181818181818181818181b1b1818181804040a0a040404040707070707070707,
    0x1818181818181818181818181818181818181818181818181b1b1a1a1a1a1b1b181818181818181818181818,
    0x18181818181818181818181818181818]

/-- The offline plays used by `debtGameB`. -/
def debtToursB : List (List ℕ) := [[0, 5, 2, 1, 3, 4, 6], [0, 4, 3, 1, 2, 5, 6], [0, 1, 2, 5, 4, 3, 6], [0, 4, 3, 1, 2, 5, 3, 6], [0, 5, 4, 3, 1, 2, 6], [0, 2, 1, 3, 4, 5, 6], [0, 4, 3, 2, 1, 5, 6], [0, 4, 3, 1, 2, 5, 2, 6], [0, 5, 1, 2, 4, 3, 6], [0, 5, 3, 1, 2, 4, 3, 6], [0, 4, 3, 5, 3, 1, 2, 6], [0, 1, 2, 4, 3, 5, 6], [0, 5, 1, 2, 3, 4, 6], [0, 2, 1, 5, 4, 3, 6], [0, 2, 1, 5, 3, 4, 6], [0, 4, 3, 2, 1, 5, 3, 6], [0, 5, 4, 3, 2, 1, 6], [0, 2, 1, 4, 3, 5, 6], [0, 4, 3, 2, 1, 5, 1, 6], [0, 5, 2, 1, 4, 3, 6], [0, 2, 1, 4, 3, 5, 3, 6], [0, 4, 3, 5, 3, 2, 1, 6], [0, 2, 1, 4, 3, 5, 1, 6], [0, 2, 1, 3, 4, 5, 4, 6], [0, 4, 3, 1, 5, 1, 2, 6], [0, 4, 3, 1, 2, 5, 1, 6], [0, 5, 2, 1, 3, 4, 1, 6], [0, 5, 3, 4, 1, 2, 6], [0, 2, 1, 5, 1, 4, 3, 6], [0, 4, 3, 5, 1, 2, 6], [0, 4, 3, 5, 2, 1, 6], [0, 2, 1, 3, 4, 1, 5, 6], [0, 5, 3, 4, 2, 1, 6]]

theorem debtGameB_valid : debtGameB.Valid 12 5 := by decide +kernel

theorem debtToursB_ok : TransferTours debtToursB := by decide +kernel

theorem debtGameB_check : transferCheck debtGameB debtToursB 29280 29280 17296 10000 315228480 = true := by
  decide +kernel

/-- **`1081/625` for every `θ ≥ 12/5`** (debt `D = 5383/10000`, weight `s = 7/10`). -/
theorem ratio_ge_debtB (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 12/5 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ 1081/625 ≤ ratio A I := by
  obtain ⟨I, h1, h2⟩ := debt_of_check (D := 5383/10000) rfl debtGameB_valid (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) debtToursB_ok (by decide) debtGameB_check (by norm_num)
    (transfer_debt (s := 7/10) (r := 7/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num)) (by norm_num) A hsol θ (by push_cast; linarith)
  exact ⟨I, h1, le_trans (by norm_num) h2⟩

def debtGameC : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 132621, 101145, 145955, 101145, 116379, 100249,
    132621, 0, 1, 61082, 74062, 74062, 132601,
    101145, 1, 0, 74062, 83419, 87042, 141958,
    145955, 61082, 74062, 0, 1, 74062, 136079,
    101145, 74062, 83419, 1, 0, 87042, 141958,
    116379, 74062, 87042, 74062, 87042, 0, 133172,
    100249, 132601, 141958, 136079, 141958, 133172, 0]
  hi := [0, 321605, 101145, 145955, 101145, 116379, 243103,
    321605, 0, 1, 148123, 179600, 179600, 321557,
    101145, 1, 0, 179600, 202291, 211076, 344248,
    145955, 148123, 179600, 0, 1, 179600, 329991,
    101145, 179600, 202291, 1, 0, 211076, 344248,
    116379, 179600, 211076, 179600, 211076, 0, 322942,
    243103, 321557, 344248, 329991, 344248, 322942, 0]
  tab := []
  tours := []
  off := [1237, 517, 157, 37, 7, 1, 0]
  msk := digits [
    0xc281912430291283030830184891830301a318b0a0646c1818148d8303031830586063060b0e2a64c1c3040,
    0x81912414488101489020240c81030250a830291281840818188100c28910b030250a83030830184081818810,
    0x81014488101840818184081804084080c0d020140d020188100c188100c0c488100c89024240c83028918242,
    0x40804024021020084080440108022040210104080840808022040410100000c4080804604041004084080c48,
    0x80440108012040210104080840808012040410100000c408080420404100000404204041020200000000404,
    0x104080840208012040410104080840208022040410000040420404102020000000040440804204020020084,
    0x4021008408044080802204021004000020000410202081004000020000420402100804000034080801204011,
    0x210310200400002000021020108100400002008022040110200400003408080120401100840804401082020,
    0x1000008040000240802204011020040000340804011020108000040440804204021020000040404104,
    0x20000210201081004000020000410202081000004042040410202000000004042040410202000004000020,
    0x20208000000800200000000000000000800200000000208000000008200400002000000010000080400,
    0x2000000000080020000000000000000080020000002020800000080020000000000000000080020,
    0x8002000000002080000000082000000000000000000000000000000000000000000000000000000000000,
    0x200080000000002000000000000000008002000000a0208000000800200000000000000,
    0x20000000000,
    0x8002000000200080000008082000000000000000008002000000200080000008082000000,
    0x800200000000000000000800200000000208000000008200,
    0x80020000000000000000080020000002000800000080820000000000000000000000000000000000000000,
    0x8002000000000000000008002000000002080000000082000000000000000000000000000000080000,
    0x8000000800200000000000000000000000000000000000000000000000000000000000000200000000000,
    0x2000800000080020000000000000000000000000000000000000080020000000000000000080020000002,
    0x8002000000000000000000000000000000000000008002000,
    0x10000000000000000000000000000000000]
  pick := digits [
    0x303050505050505030304040303000001010100020202020202010101010101000001010000000001010000,
    0x101010101010101010101010101010106060606070705050505050507070505070702020101010206060606,
    0xa0a090908080808090908080202020202020202020207070202020203030707070707070101010101010101,
    0x5100f0f050505020e0e0e0e0d0d0505050505050d0d04040d0d0808090909080c0c0b0b0b0b090909090909,
    0xd0d0d0d0909090909090909090909090909090909090909090909090e0e0e0e10100e0e0e0e0e0e11110505,
    0x606060603030505050505050303040404030000010100000e0e0e0e0e0e0e0e0e0e10100e0e0e0e0d0d1010,
    0xd0d0404040404040303040403030303040403030e0e0e0e0d0d0505050509090d0d0404040d080809090808,
    0x131313131313131303031212121203030909090909090909090909090909090909090909090909090d0d0d0d,
    0xe0e0e0e050d0f0f090909140606060607070505050505050707050505070202010102021313131313131313,
    0x9090909090909091111161616160505050505051515050507070707050507070e0e0e0e10100e0e0e0e0e0e,
    0x15150a1513131313131313131313131313131313070712121212070717170909090917171717171709090909,
    0x151515151515151515151515151515150a0a151515150a1515151515151515151518151515150a0a0a151515,
    0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1111191919190a0a0a0a0a0a19190a0a0a1915150a0a0a15,
    0x60619190606061903031a1a030303031515151515151515151515151515151515151515151515150a0a0a0a,
    0x1313131303031212121203031313131313131313131307071313131303031a1a030303030606060606060606,
    0x1313131313131313131313131313131313131313131313130707121212120707131313131313131313131313,
    0x13131313131313131313131313131313]

/-- The offline plays used by `debtGameC`. -/
def debtToursC : List (List ℕ) := [[0, 5, 2, 1, 3, 4, 6], [0, 4, 3, 1, 2, 5, 6], [0, 5, 2, 1, 4, 3, 6], [0, 5, 4, 3, 1, 2, 6], [0, 2, 1, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6], [0, 4, 3, 1, 2, 5, 2, 6], [0, 5, 3, 4, 1, 2, 6], [0, 5, 1, 2, 3, 4, 6], [0, 4, 3, 2, 1, 5, 6], [0, 2, 1, 5, 3, 4, 6], [0, 2, 1, 5, 4, 3, 6], [0, 4, 3, 2, 1, 5, 3, 6], [0, 5, 4, 3, 2, 1, 6], [0, 4, 3, 2, 1, 5, 1, 6], [0, 2, 1, 4, 3, 5, 3, 6], [0, 4, 3, 5, 3, 2, 1, 6], [0, 2, 1, 4, 3, 5, 1, 6], [0, 5, 2, 1, 3, 4, 1, 6], [0, 4, 3, 1, 5, 1, 2, 6], [0, 2, 1, 5, 1, 4, 3, 6], [0, 4, 3, 5, 1, 2, 6], [0, 4, 3, 5, 2, 1, 6], [0, 2, 1, 3, 4, 1, 5, 6], [0, 5, 1, 2, 4, 3, 6], [0, 5, 3, 4, 2, 1, 6], [0, 4, 3, 5, 3, 1, 2, 6]]

theorem debtGameC_valid : debtGameC.Valid 97 40 := by decide +kernel

theorem debtToursC_ok : TransferTours debtToursC := by decide +kernel

theorem debtGameC_check : transferCheck debtGameC debtToursC 31476 31476 17314 10000 353412528 = true := by
  decide +kernel

/-- **`8657/5000` for every `θ ≥ 97/40`** (debt `D = 2807/5000`, weight `s = 57/80`). -/
theorem ratio_ge_debtC (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 97/40 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ 8657/5000 ≤ ratio A I := by
  obtain ⟨I, h1, h2⟩ := debt_of_check (D := 2807/5000) rfl debtGameC_valid (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) debtToursC_ok (by decide) debtGameC_check (by norm_num)
    (transfer_debt (s := 57/80) (r := 57/80) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num)) (by norm_num) A hsol θ (by push_cast; linarith)
  exact ⟨I, h1, le_trans (by norm_num) h2⟩

def debtGameD : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 137323, 116376, 202546, 116376, 52203, 95564,
    137323, 0, 1, 58051, 73432, 73432, 125420,
    116376, 1, 0, 73432, 87010, 91961, 139070,
    202546, 58051, 73432, 0, 1, 73432, 125420,
    116376, 73432, 87010, 1, 0, 91961, 139070,
    52203, 73432, 91961, 73432, 91961, 0, 126014,
    95564, 125420, 139070, 125420, 139070, 126014, 0]
  hi := [0, 137323, 116376, 541810, 116376, 139643, 255633,
    137323, 0, 1, 155286, 196430, 196430, 335498,
    116376, 1, 0, 196430, 232751, 245995, 372012,
    541810, 155286, 196430, 0, 1, 196430, 335498,
    116376, 196430, 232751, 1, 0, 245995, 372012,
    139643, 196430, 245995, 196430, 245995, 0, 337087,
    255633, 335498, 372012, 335498, 372012, 337087, 0]
  tab := []
  tours := []
  off := [1237, 517, 157, 37, 7, 1, 0]
  msk := digits [
    0xc289113030291283030830184891830301a318b0a0646c181814898303031830586063060b0e2a64c1c3860,
    0x81912414488101489020240c83030250a830291281840818188100c28910a430250a83030830184081818810,
    0x81014488101840818184081804084080c0d020140c420188100c180900c0c488100c89024240c83028910a42,
    0x40804021020020084080440108022040210104080840808022040410100000c4080820204041004084080c48,
    0x80440808012040210104080940808012040410100000c408080420404100000404204041020200000000404,
    0x104080840808012040410104080840208022040410000040420404102020000000040440804204020020084,
    0x4021008408064080802204021004000020000410202081004000020000420402100804000034080801604011,
    0x210310200400002000021020108100400002008022040110200400003408080120401100840804408080120,
    0x1000008040000240802204011020040000340804204020108000040440804204021020000040440804,
    0x20000210201081004000020000410202081000004042040410202001000004042040402202001004000020,
    0x120208000000808200000000000000000800200000000208000000008200400002000000010000080400,
    0x2000800000080020000000000000000000020000002020800000000820000000000000080080020,
    0x8002000000002080000000082000000000000000000000000000000000000000000000000000000000000,
    0x200080000000000000000000000000008002000000a0208000000808200000000000000,
    0x20000000000,
    0x8002000000200080000008082000000000000000008002000000200080000008082000000,
    0x800200000000000000000800200000000008000000808200,
    0x80020000000000000000080020000002020800000880820000000000000000000000000000000000000000,
    0x8002000000000000000008002000000002080000000082000000000000000000000000000000000000,
    0x8000000800200000000000000000000000000000000000000000000000000000000000000200000000000,
    0x800000080020000000000000000000000000000000000000080020000000000000000080000000002,
    0x8002000000000000000000000000000000000000008002000,
    0x10000000000000000000000000000000000000000110000000000000000000000000000000000]
  pick := digits [
    0x404060606060606040405050404000001010000030302020202010101010101000000000000000001010000,
    0x1010101010101010101010101010101070707070a0a0707070707070a0a0b0b0a0a09090606080807070707,
    0xd0d06060c0c0c0c06060c0c070707070707070707070a0a0707070704040a0a040404040101010101010101,
    0x11141313060606061212121210101111111111111010050510100c0c06060c0c0f0f0e0e0e0e060606060606,
    0x1010101006060606060606060606060606060606060606060606060612121212141412121212161615151111,
    0x707070704041111111111110404050505040000010100001616161612121616161613131616161610101414,
    0x10100505050505050404050505040404050504041212121210101111111111111010050505100c0c06060c0c,
    0x1818181818181818040417171717040406060606060606060606060606060606060606060606060610101010,
    0x151511111111131306060616070707071a1a1111111111111a1a11111a1a1919010119191818181818181818,
    0x60606060606060615151c1c1c1c1111111111111b1b11111a1a1a1a11111a1a121212121414121212121616,
    0x1b1b0d1b181818181818181818181818181818181a1a171717171a1a1d1d060606061d1d1d1d1d1d06060606,
    0x1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b0d0d1b1b1b1b0d1b1b1b1b1b1b1b0d0d0d0d0d0d1b1b0d0d0d1b1b1b,
    0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d15151e1e1e1e0d0d0d0d0d0d1b1b1b1b0d1b1b1b0d0d0d1b,
    0x7071e1e0707040404040a0a040404041b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b0d0d0d0d,
    0x181818180404171717170404181818181818181818181a1a1818181a04040a0a040404040707070707070707,
    0x1818181818181818181818181818181818181818181818181a1a171717171a1a181818181818181818181818,
    0x18181818181818181818181818181818]

/-- The offline plays used by `debtGameD`. -/
def debtToursD : List (List ℕ) := [[0, 5, 2, 1, 3, 4, 6], [0, 4, 3, 1, 2, 5, 6], [0, 1, 2, 5, 4, 3, 6], [0, 4, 3, 1, 2, 5, 3, 6], [0, 5, 4, 3, 1, 2, 6], [0, 2, 1, 3, 4, 5, 6], [0, 4, 3, 2, 1, 5, 6], [0, 4, 3, 1, 2, 5, 2, 6], [0, 5, 1, 2, 4, 3, 6], [0, 5, 3, 1, 2, 4, 3, 6], [0, 4, 3, 5, 3, 1, 2, 6], [0, 1, 2, 4, 3, 5, 6], [0, 5, 1, 2, 3, 4, 6], [0, 2, 1, 5, 3, 4, 6], [0, 2, 1, 5, 4, 3, 6], [0, 4, 3, 2, 1, 5, 3, 6], [0, 5, 4, 3, 2, 1, 6], [0, 2, 1, 4, 3, 5, 6], [0, 4, 3, 2, 1, 5, 1, 6], [0, 2, 1, 4, 3, 5, 3, 6], [0, 4, 3, 5, 3, 2, 1, 6], [0, 2, 1, 4, 3, 5, 1, 6], [0, 2, 1, 5, 1, 4, 3, 6], [0, 5, 2, 1, 3, 4, 1, 6], [0, 4, 3, 1, 5, 1, 2, 6], [0, 5, 2, 1, 4, 3, 6], [0, 5, 3, 4, 1, 2, 6], [0, 4, 3, 5, 1, 2, 6], [0, 4, 3, 5, 2, 1, 6], [0, 2, 1, 3, 4, 1, 5, 6], [0, 5, 3, 4, 2, 1, 6]]

theorem debtGameD_valid : debtGameD.Valid 107 40 := by decide +kernel

theorem debtToursD_ok : TransferTours debtToursD := by decide +kernel

theorem debtGameD_check : transferCheck debtGameD debtToursD 49566 49566 1767 1000 69977279 = true := by
  decide +kernel

/-- **`1767/1000` for every `θ ≥ 107/40`** (debt `D = 7059/10000`, weight `s = 2/5`). -/
theorem ratio_ge_debtD (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 107/40 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ 1767/1000 ≤ ratio A I := by
  obtain ⟨I, h1, h2⟩ := debt_of_check (D := 7059/10000) rfl debtGameD_valid (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) debtToursD_ok (by decide) debtGameD_check (by norm_num)
    (transfer_debt (s := 2/5) (r := 2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num)) (by norm_num) A hsol θ (by push_cast; linarith)
  exact ⟨I, h1, le_trans (by norm_num) h2⟩

def debtGameE : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 160216, 108997, 197358, 108997, 130999, 87928,
    160216, 0, 1, 77088, 67908, 68092, 115401,
    108997, 1, 0, 67908, 80738, 85310, 128231,
    197358, 77088, 67908, 0, 1, 68092, 115401,
    108997, 67908, 80738, 1, 0, 85310, 128231,
    130999, 68092, 85310, 68092, 85310, 0, 115888,
    87928, 115401, 128231, 115401, 128231, 115888, 0]
  hi := [0, 432583, 108997, 532866, 108997, 130999, 237405,
    432583, 0, 1, 208137, 183351, 183848, 311582,
    108997, 1, 0, 183351, 217992, 230337, 346223,
    532866, 208137, 183351, 0, 1, 183848, 311582,
    108997, 183351, 217992, 1, 0, 230337, 346223,
    130999, 183848, 230337, 183848, 230337, 0, 312897,
    237405, 311582, 346223, 311582, 346223, 312897, 0]
  tab := []
  tours := []
  off := [1237, 517, 157, 37, 7, 1, 0]
  msk := digits [
    0xc289113030291283030810184891830301a318b0a0646c181850c18303031830586063060b0e2a64c1c3848,
    0x81912414488101489020248902030a183030a18301840818188100c28910a430250a83030830184081818811,
    0x81014488101840818184081804084080c89020140c4201881028180900c0c488100c85024240c83028910a42,
    0x40804021020020084080440108022040210104080840208022040410100000c4080804604041004084080c48,
    0x80440808012040210104080140808012040410100000c408080420404100000404204041020200000000404,
    0x104080840808204041020104080840808204041020000040420404102020000000040440804204020020084,
    0x4021008408044010802204021004000020000410202081004000020000420402102004000020000820404102,
    0x210310200400002000021020108100400002000022040110200400003408080120401100840804408080120,
    0x1000008040000240802204011020040000340804204020108000040440804204021020000040440804,
    0x20000210201081004000020000410202081000004042040410202000000004042040410202001004000020,
    0x120208000000808200000000000000000800200000020008000000008200400002000000010000080400,
    0x2000800000080020000000000000000000020000002020800000000820000000000000000080020,
    0x8002000000002080000000082000000000000000000000000000000000000000000000000000000000000,
    0x200080000000000000000000000080008002000000a0208000000808200000000000000,
    0x20000000000,
    0x0,
    0x0,
    0x80020000000000000040080020000002020800000880820000000000000000000000000000000000000000,
    0x8002000000000000000008002000000002080000000082000000000000000000000000000000000000,
    0x8000000800200000000000000000000000000000000000000000000000000000000000000000000000000,
    0x800000080020000000000000000000000000000000000000080020000000000000000080000000002,
    0x8002000000000000000000000000000000000000008002000,
    0x10000000000000000000000000000000000000000110000000000000000000000000000000000]
  pick := digits [
    0x404060606060606040405050404000001010000030302020202010101010101000001010100000001010000,
    0x1010101010101010101010101010101070707070a0a0707070707070a0a0b0b0a0a09090606080807070707,
    0xd0d06060c0c0c0c06060c0c070707070707070707070a0a0707070704040a0a040404040101010101010101,
    0x11141313060606061212121210100611111111111010050510100c0c06060c0c0f0f0e0e0e0e060606060606,
    0x1010101006060606060606060606060606060606060606060606060612121212141412121212161615151111,
    0x1818181804041818181800001818181801011717171705051616161612121616161613131616161610101414,
    0x1212121212121212121212120606191919190606121212121010121212120c0c121212120606171717170505,
    0x121212121212121210101a1a1a1a1010121212121212121212121212121212120c0c191919190c0c12121212,
    0x151511111111131306060616181818181c1c1111111111111c1c11111c1c1b1b01011b1b1212121212121212,
    0x60606060606060615151e1e1e1e1111111111111d1d11111c1c1c1c11111c1c121212121414121212121616,
    0x1d1d0d1d191912121212191919191919121212121c1c1a1a1a1a1c1c1f1f0606060606060606060606060606,
    0x1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d0d0d1d1d1d1d0d1d1d1d1d1d1d1d0d0d0d0d0d0d1d1d0d0d0d1d1d1d,
    0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1515202020200d0d0d0d0d0d1d1d1d1d0d1d1d1d0d0d0d1d,
    0x1a1a20201a1a202010101414101010101d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d0d0d0d0d,
    0x191919190404212121210404121212121212121212121c1c1212121c10101414101010101a1a1a1a1a1a1a1a,
    0x1212121212121212191912121212191919191919121212121c1c1a1a1a1a1c1c191919191919191919191919,
    0x19191212121219191919191912121212]

/-- The offline plays used by `debtGameE`. -/
def debtToursE : List (List ℕ) := [[0, 5, 2, 1, 3, 4, 6], [0, 4, 3, 1, 2, 5, 6], [0, 1, 2, 5, 4, 3, 6], [0, 4, 3, 1, 2, 5, 3, 6], [0, 5, 4, 3, 1, 2, 6], [0, 2, 1, 3, 4, 5, 6], [0, 4, 3, 2, 1, 5, 6], [0, 4, 3, 1, 2, 5, 2, 6], [0, 5, 1, 2, 4, 3, 6], [0, 5, 3, 1, 2, 4, 3, 6], [0, 4, 3, 5, 3, 1, 2, 6], [0, 1, 2, 4, 3, 5, 6], [0, 5, 1, 2, 3, 4, 6], [0, 2, 1, 5, 3, 4, 6], [0, 2, 1, 5, 4, 3, 6], [0, 4, 3, 2, 1, 5, 3, 6], [0, 5, 4, 3, 2, 1, 6], [0, 2, 1, 4, 3, 5, 6], [0, 4, 3, 2, 1, 5, 1, 6], [0, 2, 1, 4, 3, 5, 3, 6], [0, 4, 3, 5, 3, 2, 1, 6], [0, 2, 1, 4, 3, 5, 1, 6], [0, 2, 1, 5, 1, 4, 3, 6], [0, 5, 4, 1, 2, 3, 4, 6], [0, 5, 2, 1, 4, 3, 2, 6], [0, 4, 3, 1, 5, 1, 2, 6], [0, 4, 3, 2, 5, 2, 1, 6], [0, 5, 2, 1, 4, 3, 6], [0, 5, 3, 4, 1, 2, 6], [0, 4, 3, 5, 1, 2, 6], [0, 4, 3, 5, 2, 1, 6], [0, 2, 1, 3, 4, 1, 5, 6], [0, 5, 3, 4, 2, 1, 6], [0, 5, 2, 1, 3, 4, 1, 6]]

theorem debtGameE_valid : debtGameE.Valid 27 10 := by decide +kernel

theorem debtToursE_ok : TransferTours debtToursE := by decide +kernel

theorem debtGameE_check : transferCheck debtGameE debtToursE 47168 47168 17706 10000 672427008 = true := by
  decide +kernel

/-- **`8853/5000` for every `θ ≥ 27/10`** (debt `D = 891/1250`, weight `s = 2/5`). -/
theorem ratio_ge_debtE (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 27/10 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ 8853/5000 ≤ ratio A I := by
  obtain ⟨I, h1, h2⟩ := debt_of_check (D := 891/1250) rfl debtGameE_valid (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) debtToursE_ok (by decide) debtGameE_check (by norm_num)
    (transfer_debt (s := 2/5) (r := 2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num)) (by norm_num) A hsol θ (by push_cast; linarith)
  exact ⟨I, h1, le_trans (by norm_num) h2⟩

def debtGameF : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 152435, 115240, 237090, 115240, 50601, 89797,
    152435, 0, 1, 77049, 70125, 70711, 118017,
    115240, 1, 0, 70125, 83811, 88610, 131702,
    237090, 77049, 70125, 0, 1, 70711, 118017,
    115240, 70125, 83811, 1, 0, 88610, 131702,
    50601, 70711, 88610, 70711, 88610, 0, 118504,
    89797, 118017, 131702, 118017, 131702, 118504, 0]
  hi := [0, 419196, 115240, 651997, 115240, 139152, 246941,
    419196, 0, 1, 211884, 192843, 194455, 324546,
    115240, 1, 0, 192843, 230480, 243677, 362180,
    651997, 211884, 192843, 0, 1, 194455, 324546,
    115240, 192843, 230480, 1, 0, 243677, 362180,
    139152, 194455, 243677, 194455, 243677, 0, 325886,
    246941, 324546, 362180, 324546, 362180, 325886, 0]
  tab := []
  tours := []
  off := [1237, 517, 157, 37, 7, 1, 0]
  msk := digits [
    0xc289113030291283030830184891830301a318b0a0646c181844858303031830586063060b0e2a64c1c3860,
    0x8191241448810140d008240c81030a10a830291281840818188100c28910a430250a83030830184081818811,
    0x81014488101840818184081804084080c89020140c4201881028180900c0c488100c85024240c83028910a42,
    0x40804021020020084080440108022040210104080840808022040410100000c4080804204041004084080c48,
    0x80440808012040210104080140808012040410100000c408080420404100000404204041020200000000404,
    0x104080840808012040410104080840208022040410000040420404102020000000040440804204020020084,
    0x4021008408044080802204021004000020000410202081004000024080420402010804000034080801204011,
    0x210310200400002000021020108100400002000022040110200400003408080120401100840804408080120,
    0x1000008040000240802204011020040000340804204020108000040440804204021020000040440804,
    0x20000210201081004000020000410202081000004042040410202001000004042040402202001004000020,
    0x120208000000808200000000000000000800200000000208000000008200400002000000010000080400,
    0x2000800000080020000000000000000000020000002020800000000820000000000000000080020,
    0x8002000000002080000000082000000000000000000000000000000000000000000000000000000000000,
    0x200080000000000000000000000080008002000000a0208000000808200000000000000,
    0x20000000000,
    0x200080000008002000000000000000008002000000200080000008082000000,
    0x800200000000000000000000200000000000000000800200000020208000000008200,
    0x80020000000000000040080020000002020800000880820000000000000000000000000000000000000000,
    0x8002000000000000000008002000000002080000000082000000000000000000000000000000000000,
    0x8000000800200000000000000000000000000000000000000000000000000000000000000000000000000,
    0x800000080020000000000000000000000000000000000000080020000000000000000080000000002,
    0x8002000000000000000000000000000000000000008002000,
    0x10000000000000000000000000000000400000000110000000000000000000000000000000000]
  pick := digits [
    0x404060606060606040405050404000001010000030302020202010101010101000001010000000001010000,
    0x1010101010101010101010101010101070707070a0a0707070707070a0a0b0b0a0a09090606080807070707,
    0xd0d06060c0c0c0c06060c0c070707070707070707070a0a0707070704040a0a040404040101010101010101,
    0x11141313060606061212121210100611111111111010050510100c0c06060c0c0f0f0e0e0e0e060606060606,
    0x1010101006060606060606060606060606060606060606060606060612121212141412121212161615151111,
    0x1717171704041111111111110404050505040000010100001616161612121616161613131616161610101414,
    0x1010050505050505101005051010101005051010121212121010121212120c0c1010050505100c0c0606060c,
    0x121212121212121210101818181810101010101010100c0c0c0c0c0c101010100c0c10100c0c0c1010101010,
    0x151511111111131306060616171717171a1a1111111111111a1a11111a1a1919010119191212121212121212,
    0x60606060606060615151c1c1c1c1111111111111b1b11111a1a1a1a11111a1a121212121414121212121616,
    0x1b1b0d1b1e1e121212121e1e1e1e1e1e121212121a1a181818181a1a1d1d0606060606060606060606060606,
    0x1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b0d0d1b1b1b1b0d1b1b1b1b1b1b1b0d0d0d0d0d0d1b1b0d0d0d1b1b1b,
    0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d15151f1f1f1f0d0d0d0d0d0d1b1b1b1b0d1b1b1b0d0d0d1b,
    0x181f1f1f1818101010101414101010101b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b0d0d0d0d,
    0x1e1e1e1e0404202020200404121212121212121212121a1a1212121a10101414101010101818181818181818,
    0x12121212121212121e1e121212121e1e1e1e1e1e121212121a1a181818181a1a1e1e1e1e1e1e1e1e1e1e1e1e,
    0x1e1e121212121e1e1e1e1e1e12121212]

/-- The offline plays used by `debtGameF`. -/
def debtToursF : List (List ℕ) := [[0, 5, 2, 1, 3, 4, 6], [0, 4, 3, 1, 2, 5, 6], [0, 1, 2, 5, 4, 3, 6], [0, 4, 3, 1, 2, 5, 3, 6], [0, 5, 4, 3, 1, 2, 6], [0, 2, 1, 3, 4, 5, 6], [0, 4, 3, 2, 1, 5, 6], [0, 4, 3, 1, 2, 5, 2, 6], [0, 5, 1, 2, 4, 3, 6], [0, 5, 3, 1, 2, 4, 3, 6], [0, 4, 3, 5, 3, 1, 2, 6], [0, 1, 2, 4, 3, 5, 6], [0, 5, 1, 2, 3, 4, 6], [0, 2, 1, 5, 3, 4, 6], [0, 2, 1, 5, 4, 3, 6], [0, 4, 3, 2, 1, 5, 3, 6], [0, 5, 4, 3, 2, 1, 6], [0, 2, 1, 4, 3, 5, 6], [0, 4, 3, 2, 1, 5, 1, 6], [0, 2, 1, 4, 3, 5, 3, 6], [0, 4, 3, 5, 3, 2, 1, 6], [0, 2, 1, 4, 3, 5, 1, 6], [0, 2, 1, 5, 1, 4, 3, 6], [0, 5, 2, 1, 4, 3, 2, 6], [0, 4, 3, 2, 5, 2, 1, 6], [0, 5, 2, 1, 4, 3, 6], [0, 5, 3, 4, 1, 2, 6], [0, 4, 3, 5, 1, 2, 6], [0, 4, 3, 5, 2, 1, 6], [0, 2, 1, 3, 4, 1, 5, 6], [0, 4, 3, 1, 5, 1, 2, 6], [0, 5, 3, 4, 2, 1, 6], [0, 5, 2, 1, 3, 4, 1, 6]]

theorem debtGameF_valid : debtGameF.Valid 11 4 := by decide +kernel

theorem debtToursF_ok : TransferTours debtToursF := by decide +kernel

theorem debtGameF_check : transferCheck debtGameF debtToursF 51421 51421 17768 10000 745090290 = true := by
  decide +kernel

/-- **`2221/1250` for every `θ ≥ 11/4`** (debt `D = 1449/2000`, weight `s = 19/50`). -/
theorem ratio_ge_debtF (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 11/4 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ 2221/1250 ≤ ratio A I := by
  obtain ⟨I, h1, h2⟩ := debt_of_check (D := 1449/2000) rfl debtGameF_valid (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) debtToursF_ok (by decide) debtGameF_check (by norm_num)
    (transfer_debt (s := 19/50) (r := 19/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num)) (by norm_num) A hsol θ (by push_cast; linarith)
  exact ⟨I, h1, le_trans (by norm_num) h2⟩

/-- **The hypotheses of `debt_of_check` and `transfer_value` can be met with a debt below `(8 S - 4)/3`**: `ϑ = 12/5`, `S = 7296/10000`. -/
theorem debt_nonvacuous : (5383 / 10000 : ℝ) < (8 * (7296 / 10000) - 4) / 3 ∧ TransferDebt (7 / 5) (7296 / 10000) (5383 / 10000) ∧
    ∃ H : TransferHost (Fin 3) (Fin 2) (7 / 5), (∃ l, H.Play l) ∧ H.Value (7296 / 10000) (5383 / 10000) := by
  have h := debt_meets (D := 5383 / 10000) rfl debtGameB_valid (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    debtToursB_ok (by decide) debtGameB_check (by norm_num)
  rw [show ((12 : ℕ) : ℝ) / (5 : ℕ) - 1 = 7 / 5 by norm_num,
    show ((17296 : ℕ) : ℝ) / (10000 : ℕ) - 1 = 7296 / 10000 by norm_num] at h
  exact ⟨debt_instances.2.2.2, debt_instances.2.2.1, h⟩

end games

/-! ## Over the survey's model -/

open MobilityMatters.Survey.OnlineExploration.EstimatesReturn (returnBound)
open MobilityMatters.Survey.OnlineExploration.EstimatesFree (freeBound)
open MobilityMatters.Survey.OnlineExploration.EstimatesTargets (targetsBound targetsRoot)

/-- The value of the best of the six games that can be used at `θ`. -/
noncomputable def debtStepBound (θ : ℝ) : ℝ :=
  if 11 / 4 ≤ θ then 2221/1250
  else if 27 / 10 ≤ θ then 8853/5000
  else if 107 / 40 ≤ θ then 1767/1000
  else if 97 / 40 ≤ θ then 8657/5000
  else if 12 / 5 ≤ θ then 1081/625
  else 216/125

theorem ratio_ge_debtStep (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 477 / 200 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ debtStepBound θ ≤ ratio A I := by
  unfold debtStepBound
  split_ifs with h1 h2 h3 h4 h5
  · exact ratio_ge_debtF A hsol θ h1
  · exact ratio_ge_debtE A hsol θ h2
  · exact ratio_ge_debtD A hsol θ h3
  · exact ratio_ge_debtC A hsol θ h4
  · exact ratio_ge_debtB A hsol θ h5
  · exact ratio_ge_debtA A hsol θ hθ

/-- The range of `ϑ` where the games of this file are better than `EstimatesTransfer.transferBound`. -/
def DebtRange (θ : ℝ) : Prop := (477 / 200 ≤ θ ∧ θ < 49 / 20) ∨ (107 / 40 ≤ θ ∧ θ < 14 / 5)

open Classical in
/-- The best bound proved so far: `debtStepBound` on `DebtRange`, else `EstimatesTransfer.transferBound`. -/
noncomputable def debtBound (θ : ℝ) : ℝ := if DebtRange θ then debtStepBound θ else transferBound θ

theorem debt_shortRoot_lt {θ v : ℝ} (h0 : 0 ≤ 5 + θ - 2 * v) (h : 2 * (4 - 2 * v) * (θ + 1) + (4 - 2 * v) ^ 2 < 4) :
    shortRoot θ < v := by
  refine (min_le_left _ _).trans_lt ?_
  have : 5 + θ - 2 * v < √((θ + 1) ^ 2 + 4) := (Real.lt_sqrt h0).2 (by nlinarith)
  linarith

/-- The bound known before, below `ϑ = 49/20`. -/
theorem debt_transferBound_lt {θ v : ℝ} (h1 : 477 / 200 ≤ θ) (h2 : θ < 49 / 20) (hv : 17 / 10 ≤ v) (hv2 : v ≤ 7 / 4)
    (hs : 2 * (4 - 2 * v) * (θ + 1) + (4 - 2 * v) ^ 2 < 4) (hw : 9 + 3 * θ < v * (7 + θ)) : transferBound θ < v := by
  have r3 : (173 / 100 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have e1 : transferBound θ = shortBound θ := by
    unfold transferBound targetsBound freeBound
    rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_right (fun h => by linarith [h.1]),
      ite_eq_right (fun h => by linarith [h.1])]
  have k := short_returnBound_le (θ := θ) (by linarith)
  rw [e1]
  unfold shortBound wideBound
  rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
  refine max_lt (debt_shortRoot_lt (by linarith) hs) (max_lt ((min_le_left _ _).trans_lt ?_) (by linarith))
  rw [div_lt_iff₀ (by linarith)]
  exact hw

/-- **The gain**: on the ranges `[477/200, 49/20)` and `[107/40, 14/5)`, which lie inside `(5/3, 941/251)`, the games of this file beat
`EstimatesTransfer.transferBound`. -/
theorem transferBound_lt_debtStep {θ : ℝ} (h : DebtRange θ) : transferBound θ < debtStepBound θ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · unfold debtStepBound
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
    split_ifs <;> exact debt_transferBound_lt h1 h2 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · rcases lt_or_ge θ (27 / 10) with h3 | h3
    · unfold transferBound transferStepBound debtStepBound
      rw [ite_eq_left ⟨by linarith, h3⟩, ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_left h1]
      norm_num
    · have r3 : (173 / 100 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have r4 : √3 < 9 / 5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
      have s0 : 8853/5000 ≤ debtStepBound θ := by
        unfold debtStepBound
        rw [ite_eq_left h3]
        split_ifs <;> norm_num
      refine lt_of_lt_of_le ?_ s0
      unfold transferBound targetsBound
      rw [ite_eq_right (fun h => by linarith [h.2]), ite_eq_left ⟨by linarith, by linarith⟩]
      refine max_lt ?_ ?_
      · unfold targetsRoot
        rw [div_lt_iff₀ (by linarith)]
        linarith
      · unfold freeBound EstimatesFree.freeStep
        rw [ite_eq_left ⟨by linarith, by linarith⟩, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h3]
        norm_num

/-- `debtBound` is nowhere below `EstimatesTransfer.transferBound`, and above it on `DebtRange`. -/
theorem transferBound_le_debtBound (θ : ℝ) : transferBound θ ≤ debtBound θ ∧ (DebtRange θ → transferBound θ < debtBound θ) := by
  unfold debtBound
  split_ifs with h
  · exact ⟨(transferBound_lt_debtStep h).le, fun _ => transferBound_lt_debtStep h⟩
  · exact ⟨le_rfl, fun h' => absurd h' h⟩

/-- **The lower bound `debtBound ϑ` on `model_estimates`**, for every `ϑ ≥ 1`.  It is weaker than row E2 for
`5/3 < ϑ < 941/251`. -/
theorem needsAt_debtBound :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w) (fun w => debtBound (model_estimates.q w)) := by
  intro alg hsol w₀ hw₀ hw ε hε
  by_cases h : DebtRange (model_estimates.q w₀)
  · obtain ⟨I, h1, h2⟩ := ratio_ge_debtStep alg (fun I => hsol I trivial) (model_estimates.q w₀)
      (by rcases h with h | h <;> linarith [h.1])
    have e : debtBound (model_estimates.q w₀) = debtStepBound (model_estimates.q w₀) := ite_eq_left h
    exact ⟨I, trivial, h1, by simp only [e]; exact (sub_le_self _ hε.le).trans h2⟩
  · obtain ⟨w, a1, a2, a3⟩ := needsAt_transferBound alg hsol w₀ hw₀ hw ε hε
    have e : debtBound (model_estimates.q w₀) = transferBound (model_estimates.q w₀) := ite_eq_right h
    exact ⟨w, a1, a2, by simp only [e]; exact a3⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesDebt
