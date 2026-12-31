module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcInj

@[expose] public section

/-!
# Clockwise angles from a fixed point separate a non-co-radial set

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, §4.1 (shared helper of `fc_theta_inj`, `su_theta_inj`, `wat_theta_inj`) | `ucf_theta_inj` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- Clockwise angles from a fixed point `x` separate the points of a non-co-radial set. -/
theorem ucf_theta_inj {S : Finset P} (hC : ¬ IsCoRadial S) {x a b : P} (ha : a ∈ S) (hb : b ∈ S)
    (h : cw (center S) x a = cw (center S) x b) : a = b := by
  apply ucf_eq_of_cw_eq_zero hC ha hb
  rw [ucf_cw_trans (center S) x a b, h, sub_self, ucf_tm_zero]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
