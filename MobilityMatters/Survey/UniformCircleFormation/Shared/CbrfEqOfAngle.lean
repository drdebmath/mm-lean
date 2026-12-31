module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CbrfChord

@[expose] public section

/-!
# ASYNC uniform circle formation: equal angle from `w` on one side gives one ray

Shared proof of `cbrf_eq_of_angle`, `cbo_eq_of_angle` and `hdo_eq_of_angle` (Flocchini2017Uniform
arXiv, Lemmas 5.3.4–5.3.6, pp. 59–63, helper only).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6 helper | `ucf_eq_of_angle` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

theorem ucf_eq_cross_sub (w a b : P) : cross w (a - b) = cross w a - cross w b := by
  simp only [cross, PiLp.sub_apply]; ring

theorem ucf_eq_dot_sub (w a b : P) : dot w (a - b) = dot w a - dot w b := by
  simp only [dot, PiLp.sub_apply]; ring

/-- Two vectors strictly on one side of the line of `w`, at equal angle from `w`, are on one ray. -/
theorem ucf_eq_of_angle {w p q : P} (hw : w ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hs : 0 < cross w p * cross w q)
    (h : InnerProductGeometry.angle w p = InnerProductGeometry.angle w q) :
    ‖q‖ • p = ‖p‖ • q := by
  have hc := congrArg Real.cos h
  rw [ucf_chord_cos, ucf_chord_cos] at hc
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hnp : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hnq : 0 < ‖q‖ := norm_pos_iff.2 hq
  rw [div_eq_div_iff (by positivity) (by positivity)] at hc
  have hd : dot w p * ‖q‖ = dot w q * ‖p‖ := by
    have h2 : ‖w‖ * (dot w p * ‖q‖ - dot w q * ‖p‖) = 0 := by linear_combination hc
    rcases mul_eq_zero.1 h2 with h0 | h0
    · linarith
    · linarith
  have e1 : dot w (‖q‖ • p) = dot w (‖p‖ • q) := by
    rw [ucf_chord_dot_smul, ucf_chord_dot_smul]; linarith
  have e2 : dot (‖q‖ • p) (‖q‖ • p) = dot (‖p‖ • q) (‖p‖ • q) := by
    rw [← ucf_norm_sq, ← ucf_norm_sq, norm_smul, norm_smul, Real.norm_of_nonneg hnq.le,
      Real.norm_of_nonneg hnp.le]; ring
  have e3 : cross w (‖q‖ • p) = cross w (‖p‖ • q) := by
    have i1 := ucf_chord_id w (‖q‖ • p)
    have i2 := ucf_chord_id w (‖p‖ • q)
    rw [e1, e2] at i1
    have hsq : cross w (‖q‖ • p) ^ 2 = cross w (‖p‖ • q) ^ 2 := by linarith
    have hpos : 0 < cross w (‖q‖ • p) * cross w (‖p‖ • q) := by
      rw [ucf_chord_cross_smul, ucf_chord_cross_smul]
      have h3 : ‖q‖ * cross w p * (‖p‖ * cross w q) = (‖q‖ * ‖p‖) * (cross w p * cross w q) := by
        ring
      rw [h3]; exact mul_pos (mul_pos hnq hnp) hs
    have h4 : (cross w (‖q‖ • p) - cross w (‖p‖ • q)) * (cross w (‖q‖ • p) + cross w (‖p‖ • q))
        = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · linarith
    · exfalso
      have h6 : cross w (‖q‖ • p) = -cross w (‖p‖ • q) := by linarith
      rw [h6] at hpos
      nlinarith [sq_nonneg (cross w (‖p‖ • q))]
  have h0 : ‖q‖ • p - ‖p‖ • q = 0 := by
    apply chg_zero_of hw
    · rw [ucf_eq_cross_sub, e3, sub_self]
    · rw [ucf_eq_dot_sub, e1, sub_self]
  exact sub_eq_zero.1 h0

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
