module

public import MobilityMatters.Survey.MutualVisibility.Shared.LookSnap
public import MobilityMatters.Survey.MutualVisibility.Shared.DupOffRuleCases
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.UpAngleFeas
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertOffShared (piece of #6491)

Declarations shared by `PhaseCertLookS1Off` and `PhaseCertPostLookOff` (they were repeated word for word).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4–3.8 (auxiliary; rule cases of an `off`/`mid` robot, staying *Look*, snapshot, upward-move shape) | `off_rule_cases`, `sep_stay`, `look_snap`, `od_up` and the `od_*` helpers | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertOffShared

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- **The rule of an `off`/`mid` robot, by branch** (rule level, in the flipped frame): it stays,
or it takes one of the four moves of `offRule`. -/
theorem off_rule_cases (p : P) (col : Col) (O : Finset (P × Col))
    (hcol : col = cOff ∨ col = cMid) :
    (bRule p col O).2 = p ∨
    ((¬ (TwoPiv O ∧ p 1 < pY O)) ∧ col = cOff ∧ aboveS p O = ∅ ∧
        (∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid) ∧ lineS p O = ∅ ∧
        (bRule p col O).2 = vDest p O) ∨
    ((¬ (TwoPiv O ∧ p 1 < pY O)) ∧ col = cOff ∧
        ¬ (aboveS p O = ∅ ∧ (∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid)) ∧
        ¬ ((aboveS p O).Nonempty ∧ (∀ x ∈ aboveS p O, x.2 ∈ moverS1) ∧
          (∃ x ∈ lineS p O, x.2 = cCand ∨ x.2 = cMid)) ∧
        ((aboveS p O).card = 1 ∧ (∀ x ∈ aboveS p O, x.2 = cPivot) ∧ (pivs O).card = 1 ∧
          (∀ x ∈ O, x.2 ∉ candFam) ∧
          (∀ x ∈ lineS p O, |x.1 0 - aboveX p O| ≤ |p 0 - aboveX p O|)) ∧
        (bRule p col O).2 = !₂[p 0, aboveY p O]) ∨
    ((TwoPiv O ∧ p 1 < pY O) ∧ p 1 = secY O ∧ BothPivot O ∧ DodgeSel p O ∧
        (bRule p col O).2 = upDest' p O (sgn (p 0 - cx O)) 3) ∨
    ((TwoPiv O ∧ p 1 < pY O) ∧ p 1 = secY O ∧ ¬ BothPivot O ∧ AlignSel p O ∧
        (bRule p col O).2 = upDest p O (alignSide p O) 3) :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupOffRuleCases.off_rule_cases p col O hcol

/-- **A staying *Look***: if the new target of the looking robot is its position, its new
reservation is its position, separated from the others as before. -/
theorem sep_stay {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i j : Fin k) (hj : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle))
    (hpos : r.posAt (t + 1) i = r.posAt t i) (htgt : tgt r (t + 1) i = r.posAt t i)
    (h : SepAt r t i j) : SepAt r (t + 1) i j :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupOffRuleCases.sep_stay r t i j hj hpos htgt h

/-- The snapshot taken by an idle *Look* at `t` is the configuration at `t`. -/
theorem look_snap {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i : Fin k) (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (adv : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state (t + 1)).phase i = .looked adv cf) :
    cf = fun j => (r.posAt t j, colAt r t j) :=
  MobilityMatters.Survey.MutualVisibility.Shared.LookSnap.look_snap r t i hev hidle adv cf hph

/-- The squared distance in coordinates. -/
theorem od_dsq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem od_v0 (x y : ℝ) : (!₂[x, y] : P) 0 = x := by simp

theorem od_v1 (x y : ℝ) : (!₂[x, y] : P) 1 = y := by simp

theorem od_f0 (σ : ℝ) (x : P) : (flipX σ x) 0 = σ * x 0 := by simp [flipX]

theorem od_f1 (σ : ℝ) (x : P) : (flipX σ x) 1 = x 1 := by simp [flipX]

/-- `flipX σ` is linear. -/
theorem od_flip_comb (σ a b : ℝ) (x y : P) :
    flipX σ (a • x + b • y) = a • flipX σ x + b • flipX σ y := by
  ext m
  fin_cases m
  · simp [flipX]
    ring
  · simp [flipX]

/-- `flipX σ` (`σ = ±1`) keeps distances. -/
theorem od_dflip2 {σ : ℝ} (hσ2 : σ * σ = 1) (x y : P) :
    dist (flipX σ x) (flipX σ y) ^ 2 = dist x y ^ 2 := by
  rw [od_dsq, od_dsq, od_f0, od_f0, od_f1, od_f1]
  linear_combination ((x 0 - y 0) ^ 2) * hσ2

theorem od_sgn (a : ℝ) (h : sgn a ≠ 0) : sgn a = 1 ∨ sgn a = -1 := by
  unfold sgn at h ⊢
  split_ifs at h ⊢ <;> simp_all

/-- The angle of an upward move lies in `[0, π/8]`. -/
theorem od_angle (p : P) (O : Finset (P × Col)) (κ : ℝ) :
    0 ≤ upAngle' p O κ ∧ upAngle' p O κ ≤ Real.pi / 8 := UpAngleFeas.upAngle'_mem p O κ

/-- **Shape of the upward move by `3`**: it rises by exactly `3`, does not go towards the side
`-t`, and moves at most `2` horizontally. -/
theorem od_up (p : P) (O : Finset (P × Col)) (t : ℝ) (ht : t = 1 ∨ t = -1) :
    upDest' p O t 3 1 = p 1 + 3 ∧ 0 ≤ t * (upDest' p O t 3 0 - p 0) ∧
      (upDest' p O t 3 0 - p 0) ^ 2 ≤ 4 := by
  have ht2 : t * t = 1 := by rcases ht with h | h <;> rw [h] <;> norm_num
  obtain ⟨hα0, hα1⟩ := od_angle p O (-t)
  have hc : 0 < Real.cos (upAngle' p O (-t)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsn : 0 ≤ Real.sin (upAngle' p O (-t)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
  have hc2 : 3 / 4 ≤ Real.cos (upAngle' p O (-t)) ^ 2 := by
    have h2 : Real.cos (Real.pi / 3) ≤ Real.cos (2 * upAngle' p O (-t)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three] at h2
    rw [Real.cos_sq]
    linarith
  have hsc := Real.sin_sq_add_cos_sq (upAngle' p O (-t))
  unfold upDest'
  split_ifs with h
  · rw [od_v0, od_v1]
    refine ⟨?_, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hc.ne']
    · have e : t * (p 0 + t * (3 / Real.cos (upAngle' p O (-t))) * Real.sin (upAngle' p O (-t)) - p 0)
          = (t * t) * (3 / Real.cos (upAngle' p O (-t)) * Real.sin (upAngle' p O (-t))) := by ring
      rw [e, ht2, one_mul]
      exact mul_nonneg (div_nonneg (by norm_num) hc.le) hsn
    · have e : (p 0 + t * (3 / Real.cos (upAngle' p O (-t))) * Real.sin (upAngle' p O (-t)) - p 0) ^ 2
          = (t * t) * ((3 * Real.sin (upAngle' p O (-t))) ^ 2 / Real.cos (upAngle' p O (-t)) ^ 2) := by
        ring
      rw [e, ht2, one_mul, div_le_iff₀ (by positivity)]
      nlinarith
  · rw [od_v0, od_v1]
    refine ⟨rfl, by simp, by simp⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertOffShared
