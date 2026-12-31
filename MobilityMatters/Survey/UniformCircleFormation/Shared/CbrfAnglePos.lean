module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Shared fact: a vector off the line of `w` makes a positive angle with `w`

Elementary plane geometry. Previously proved three times: `cbrf_angle_pos`
(AsyncCircleLookCentralHalfRaysFreshB.lean), `cbo_angle_pos`
(AsyncCircleLookCentralHalfSafeBOffLine.lean) and `hdo_angle_pos`
(AsyncCircleLookHalfDiskOuterPaths.lean); cleanup task #5034. The old names remain as thin
applications of `ucf_angle_pos`.

| Source | Lean name | Status |
| --- | --- | --- |
| elementary | `ucf_angle_pos` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- If `cross w v ≠ 0` then the angle between `w` and `v` is strictly positive (the vectors are
not on one ray). -/
theorem ucf_angle_pos {w v : P} (hc : cross w v ≠ 0) : 0 < InnerProductGeometry.angle w v := by
  rcases (InnerProductGeometry.angle_nonneg w v).lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨-, r, -, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h.symm
    apply hc
    rw [hr]
    simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
