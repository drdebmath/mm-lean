module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03

@[expose] public section

/-!
# Shared helper: a zero clockwise angle identifies two points of a non-co-radial set

A support lemma for the clockwise-order arguments of `Survey/UniformCircleFormation`
([Flocchini2017Uniform], §4.1, angle sequences). If no two points of `S` lie on one ray from the
centre of `SED(S)`, two points of `S` at clockwise angle `0` about that centre are equal. It
replaces the identical proofs of `fc_inj` (`AsyncCircleFrameClasses`), `su_inj`
(`AsyncCircleTargetSymNoAxisPt`) and `wat_inj` (`AsyncCircleWalkerAngleTransport`), which are now
thin applications of it. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1, engine support | `ucf_eq_of_cw_eq_zero` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- On a non-co-radial set, two points at clockwise angle `0` about the centre of `SED(S)` are
equal: otherwise they would lie on one ray from the centre. -/
theorem ucf_eq_of_cw_eq_zero {S : Finset P} (hC : ¬ IsCoRadial S) {a b : P} (ha : a ∈ S)
    (hb : b ∈ S) (h : cw (center S) a b = 0) : a = b := by
  by_contra hab
  exact hC ⟨a, ha, b, hb, hab, ucf_sameRay_of_arg (ucf_cw_eq_zero h)⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
