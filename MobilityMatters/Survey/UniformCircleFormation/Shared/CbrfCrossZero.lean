module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Shared fact: the cross product with the zero vector vanishes

Source: elementary (`cross w 0 = w₀ * 0 - w₁ * 0`). Previously proved separately, by the same
argument through a local `cross_smul` copy, in three files of `Survey/UniformCircleFormation`:
`cbrf_cross_zero` (AsyncCircleLookCentralHalfRaysFreshB.lean), `cbo_cross_zero`
(AsyncCircleLookCentralHalfSafeBOffLine.lean) and `hdo_cross_zero`
(AsyncCircleLookHalfDiskOuterPaths.lean); cleanup task #4972. The old names remain as thin
applications of `ucf_cross_zero`.

| Source | Lean name | Status |
| --- | --- | --- |
| elementary | `ucf_cross_zero` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- The cross product of any plane vector `w` with the zero vector is `0`. -/
theorem ucf_cross_zero (w : P) : cross w 0 = 0 := by
  simp only [cross, PiLp.zero_apply]; ring

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
