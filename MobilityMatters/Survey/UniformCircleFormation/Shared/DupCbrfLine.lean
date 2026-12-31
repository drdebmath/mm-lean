module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CbrfParallel
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CbrfChord
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CbrfEqOfAngle

@[expose] public section

/-!
# Shared facts: a vector of the norm of `w` on the line of `w`, the anti-foot direction, segments on a line

Previously proved twice: `cbrf_line`, `cbrf_antiFoot`, `cbrf_seg_cross`
(AsyncCircleLookCentralHalfRaysFreshB.lean) and `cbo_line`, `cbo_antiFoot`, `cbo_seg_cross`
(AsyncCircleLookCentralHalfSafeBOffLine.lean); cleanup task #6672. The old names remain as thin
applications.

| Source | Lean name | Status |
| --- | --- | --- |
| elementary | `ucf_line`, `ucf_antiFoot`, `ucf_seg_cross` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A vector of the norm of `w` on the line of `w` is `w` or `-w`. -/
theorem ucf_line {w z : P} (hw : w ≠ 0) (hz : ‖z‖ = ‖w‖) (h : cross w z = 0) :
    z = w ∨ z = -w := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, z = t • w := ⟨_, ucf_parallel hw h⟩
  subst ht
  rw [norm_smul, Real.norm_eq_abs] at hz
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : |t| = 1 := by
    have h2 : (|t| - 1) * ‖w‖ = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h0 | h0
    · linarith
    · linarith
  rcases (abs_eq zero_le_one).1 h1 with h2 | h2
  · left; rw [h2, one_smul]
  · right; rw [h2, neg_one_smul]

/-- For `e` on `SEC S` with centre `o` and positive radius, `antiFoot S e - o = (1/3) • (e - o)`. -/
theorem ucf_antiFoot {S : Finset P} {e o : P} (ho : center S = o) (he : OnSEC S e)
    (hR : 0 < radius S) : antiFoot S e - o = (1 / 3 : ℝ) • (e - o) := by
  subst ho
  have h3 : radius S / 3 / radius S = 1 / 3 := by field_simp
  unfold antiFoot
  rw [show dist e (center S) = radius S from he, h3, add_sub_cancel_left]

/-- A point of a segment whose two ends lie on the line `cross w · = 0` through `o` lies on it. -/
theorem ucf_seg_cross {o a b q w : P} (hq : q ∈ segment ℝ a b)
    (ha : cross w (a - o) = 0) (hb : cross w (b - o) = 0) : cross w (q - o) = 0 := by
  obtain ⟨t, -, -, ht⟩ := chg_seg_param hq
  have h1 : q - o = t • ((b - o) - (a - o)) + (a - o) := by
    rw [sub_sub_sub_cancel_right, ← ht]; abel
  rw [h1, chg_cross_add, ucf_chord_cross_smul, ucf_eq_cross_sub, ha, hb, sub_self, mul_zero,
    add_zero]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
