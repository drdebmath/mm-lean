module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Shared fact: a nonzero plane vector has positive self dot product

Source: elementary (`dot v v = ‖v‖ ^ 2`). Previously proved separately in five files of
`Survey/UniformCircleFormation` (`chx_dot_pos`, `cs1_dot_pos`, `fsru_dot_pos`, `mllbe_dot_pos`,
`mllbs_dot_pos`; cleanup task #4882).

| Source | Lean name | Status |
| --- | --- | --- |
| elementary | `ucf_dot_pos` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A nonzero vector `v` has positive self dot product `dot v v`. -/
theorem ucf_dot_pos {v : P} (hv : v ≠ 0) : 0 < dot v v := by
  rw [← ucf_norm_sq]
  exact pow_pos (norm_pos_iff.2 hv) 2

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
