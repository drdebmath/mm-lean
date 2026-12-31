module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Shared fact: reflection in a line through `c` is an involution

Source: elementary. The statement was previously proved in five files of
`Survey/UniformCircleFormation` under different names (`lte_reflect_invol`, `fbw_invol`,
`axf_invol`, `mllbs_reflect_invol`, `hxt_reflect_invol`); cleanup task #6562.

| Source | Lean name | Status |
| --- | --- | --- |
| elementary | `ucf_reflect_invol` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- Reflecting twice in the line through `c` in direction `v` returns the original point. `hs : dot v v ≠ 0` says `v` is nonzero, so the division by `dot v v` in the reflection formula is by a nonzero number. -/
theorem ucf_reflect_invol {c v : P} (hs : dot v v ≠ 0) (y : P) :
    reflect c v (reflect c v y) = y := by
  have hsub : reflect c v y - c = (2 * dot (y - c) v / dot v v) • v - (y - c) := by
    unfold reflect
    abel
  have hd : dot (reflect c v y - c) v = dot (y - c) v := by
    rw [hsub]
    have hK : 2 * dot (y - c) v / dot v v * dot v v = 2 * dot (y - c) v :=
      div_mul_cancel₀ _ hs
    generalize 2 * dot (y - c) v / dot v v = K at hK ⊢
    simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hK ⊢
    linear_combination hK
  show c + (2 * dot (reflect c v y - c) v / dot v v) • v - (reflect c v y - c) = y
  rw [hd, hsub]
  abel

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
