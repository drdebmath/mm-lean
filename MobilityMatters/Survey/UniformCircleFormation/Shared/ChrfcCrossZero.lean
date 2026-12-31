module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# ASYNC uniform circle formation: shared `cross v 0 = 0` (cleanup of task #6554)

One proof of the elementary fact that the `cross` product of any vector with the zero vector is
`0`. It replaces the identical private or public copies `chrfc_cross_zero`
(AsyncCircleLookCentralHalfRaysFreshC), `hxd_cross_zero`
(AsyncCirclePhaseHalfExitCoRadialLeaveInnerDisk) and `hshd_cross_zero`
(AsyncCirclePhaseHalfShortHandoffHalfDisk), which stay as thin applications. No survey row is
touched. The file imports only the definition file `AsyncCircleClasses`.

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) `cross v 0 = 0` | `ucf_cross_zero_right` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

noncomputable section

/-- The `cross` of a vector with the zero vector, as second argument, is zero. -/
theorem ucf_cross_zero_right (v : P) : cross v 0 = 0 := by
  simp only [cross, PiLp.zero_apply, mul_zero, sub_zero]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
