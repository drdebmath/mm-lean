module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# ASYNC uniform circle formation: shared `cross v v = 0` (cleanup of task #6661)

One proof of the elementary fact that the planar `cross` product of a vector with itself is `0`.
It replaces the identical proofs `chr_cross_self` (AsyncCircleCentralHalfCoRadialRadialInv),
`mv_cross_self` (AsyncCirclePhaseCoRadialMover) and `hxd_cross_self`
(AsyncCirclePhaseHalfExitCoRadialLeaveInnerDisk), which stay as thin applications. No survey row
is touched. The file imports only the definition file `AsyncCircleClasses`.

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) `cross v v = 0` | `ucf_cross_self` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

noncomputable section

/-- The planar cross product of a vector with itself vanishes: `cross v v = 0`. -/
theorem ucf_cross_self (v : P) : cross v v = 0 := by
  unfold cross; ring

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
