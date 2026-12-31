module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Shared fact: a nonzero plane vector has nonzero self dot product

Source: elementary (`dot v v = ‖v‖ ^ 2`). Each statement was previously proved in several files of
`Survey/UniformCircleFormation` under different names (cleanup task #4859).

| Source | Lean name | Status |
| --- | --- | --- |
| elementary | `ucf_dot_self_ne` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A nonzero vector `v` has nonzero self dot product `dot v v`. -/
theorem ucf_dot_self_ne {v : P} (hv : v ≠ 0) : dot v v ≠ 0 := by
  rw [← ucf_norm_sq]
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 hv)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
