module

public import MobilityMatters.Survey.EvacuationDiskThreeWireless.Plan
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact rational bounds for Algorithm A3. The shifted boundary cost reuses
A2's supporting-tangent bound; the outward radial cost uses a polynomial
certificate, without a square-root optimization assumption. -/

namespace MobilityMatters.Survey.EvacuationDisk.ThreeWireless

private theorem pi_lt_twenty_two_div_seven : Real.pi < (22 : ℝ) / 7 := by
  linarith only [Real.pi_lt_d4]

private theorem sqrt_three_lower : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
  apply Real.lt_sqrt_of_sq_lt
  norm_num

private theorem sqrt_three_upper : Real.sqrt 3 < (17321 : ℝ) / 10000 := by
  apply (Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 3)
    (by norm_num : (0 : ℝ) ≤ 17321 / 10000)).2
  norm_num

theorem y_pos : 0 < y := by
  unfold y
  linarith only [Real.pi_gt_three, sqrt_three_lower]

theorem y_lt_five_fourths : y < (5 : ℝ) / 4 := by
  unfold y
  linarith only [pi_lt_twenty_two_div_seven, sqrt_three_upper]

theorem y_lt_pi : y < Real.pi := by
  linarith only [y_lt_five_fourths, Real.pi_gt_three]

theorem searchEnd_pos : 0 < searchEnd := by
  unfold searchEnd
  linarith only [y_lt_pi, Real.pi_pos]

theorem y_le_searchEnd : y ≤ searchEnd := by
  unfold searchEnd
  linarith only [y_lt_five_fourths, Real.pi_gt_three]

theorem alpha_nonneg : 0 ≤ alpha := by
  unfold alpha searchEnd y
  linarith only [Real.pi_gt_three, sqrt_three_upper]

theorem alpha_le_third : alpha ≤ (1 : ℝ) / 3 := by
  unfold alpha searchEnd y
  linarith only [pi_lt_twenty_two_div_seven, sqrt_three_lower]

theorem bound_nonneg : 0 ≤ bound := by
  unfold bound
  linarith only [y_pos]

theorem bound_lt_422_div_100 : bound < (422 : ℝ) / 100 := by
  unfold bound y
  linarith only [pi_lt_twenty_two_div_seven, sqrt_three_upper]

theorem qAngle_sub_y : qAngle - y = searchEnd := by
  unfold qAngle searchEnd
  ring

theorem two_pi_sub_qAngle : 2 * Real.pi - qAngle = searchEnd := by
  unfold qAngle searchEnd
  ring

theorem bound_searcher_eq :
    1 + 2 * Real.pi / 3 + Real.sqrt 3 - y / 2 = bound := by
  unfold bound y
  ring

/-- Shift the A2 angle-cost estimate; no new concavity proof is needed. -/
theorem shifted_searcher_cost (s : ℝ) (h0 : 0 ≤ s) (hend : s ≤ searchEnd) :
    1 + s + 2 * Real.sin (s + y / 2) ≤ bound := by
  have hangle0 : 0 ≤ s + y / 2 := by
    linarith only [h0, y_pos]
  have hanglepi : s + y / 2 ≤ Real.pi := by
    unfold searchEnd at hend
    linarith only [hend]
  have hcost := TwoWireless.angle_cost_le hangle0 hanglepi
  linarith only [hcost, bound_searcher_eq]

/-- A rational budget for the outward radial phase. The squared-distance
hypothesis is the only geometric input. -/
theorem outward_budget (r beta z : ℝ)
    (hr0 : 0 ≤ r) (hr13 : r ≤ 1 / 3)
    (hb0 : 0 ≤ beta) (hb13 : beta ≤ 1 / 3 - r)
    (hz0 : 0 ≤ z)
    (hsq : z ^ 2 ≤ (1 - r) ^ 2 + 2 * r * (1 - Real.cos beta)) :
    r + z ≤ 201 / 200 := by
  have hcos : 2 * (1 - Real.cos beta) ≤ beta ^ 2 := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x := beta)]
  have hbeta_sq : beta ^ 2 ≤ (1 / 3 - r) ^ 2 := by
    have hproduct := mul_nonneg (sub_nonneg.mpr hb13)
      (show 0 ≤ (1 / 3 - r) + beta by linarith only [hr13, hb0])
    nlinarith only [hproduct]
  have hcos_mul := mul_le_mul_of_nonneg_left hcos hr0
  have hbeta_mul := mul_le_mul_of_nonneg_left hbeta_sq hr0
  have hcertificate : 0 ≤ (r - 1 / 9) ^ 2 * (4 / 9 - r) :=
    mul_nonneg (sq_nonneg _) (by linarith only [hr13])
  have hpoly : r * (1 / 3 - r) ^ 2 ≤ 4 / 729 := by
    nlinarith only [hcertificate]
  have hbudget : (4 : ℝ) / 729 < (1 - r) / 100 + 1 / 40000 := by
    calc
      (4 : ℝ) / 729 < 1 / 150 + 1 / 40000 := by norm_num
      _ ≤ (1 - r) / 100 + 1 / 40000 := by linarith only [hr13]
  have htarget0 : 0 ≤ (201 : ℝ) / 200 - r := by
    linarith only [hr13]
  have htarget_sq : z ^ 2 ≤ ((201 : ℝ) / 200 - r) ^ 2 := by
    nlinarith only [hsq, hcos_mul, hbeta_mul, hpoly, hbudget.le]
  have hz_le : z ≤ (201 : ℝ) / 200 - r :=
    (sq_le_sq₀ hz0 htarget0).mp htarget_sq
  linarith only [hz_le]

end MobilityMatters.Survey.EvacuationDisk.ThreeWireless
