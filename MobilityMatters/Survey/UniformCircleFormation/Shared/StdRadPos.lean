module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom

@[expose] public section

/-!
# Shared helper: a Valid set has positive radius

A support lemma for the similarity-invariance proofs of `Survey/UniformCircleFormation`
([Flocchini2017Uniform] (arXiv version), §4.1). It replaces the identical proofs of
`std_rad_pos` (`AsyncCircleStdEquivariant.lean`), `ffe_rad_pos`
(`AsyncFiveFinishEquivariant.lean`) and `fiveq_rad_pos` (`AsyncFiveWalkerEquivariant.lean`),
which stay as thin applications. Validity supplies two distinct points of the set, so
`radius_pos` applies. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1, smallest enclosing disk of a Valid set | `ucf_rad_pos` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- For a `Valid` set `S` (`IsValid S`), the radius of its smallest enclosing disc is positive: validity supplies two distinct points of `S`, so `radius_pos` applies. -/
theorem ucf_rad_pos {S : Finset P} (h : IsValid S) : 0 < radius S := by
  obtain ⟨x, hx⟩ := isValid_nonempty h
  obtain ⟨y, hy, hyx⟩ := isValid_exists_ne h x
  exact radius_pos hy hx hyx

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
