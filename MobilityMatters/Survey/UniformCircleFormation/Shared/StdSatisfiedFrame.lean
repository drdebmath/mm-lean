module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02

@[expose] public section

/-!
# Shared helper: a similarity frame preserves `Satisfied`

A support lemma for the similarity-invariance proofs of the walker and finish rules of
`Survey/UniformCircleFormation` ([Flocchini2017Uniform] (arXiv version), §4.1 pp. 29-31).
It replaces the identical proof bodies of `std_satisfied_frame`
(`AsyncCircleStdEquivariant.lean`), `ffe_satisfied_frame` (`AsyncFiveFinishEquivariant.lean`)
and `fiveq_satisfied_frame` (`AsyncFiveWalkerEquivariant.lean`). No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform §4.1 pp. 29-31 (satisfied points, similarity invariance) | `ucf_satisfied_frame` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A similarity frame preserves `Satisfied` of a point of a Valid set: the foot and the target
both commute with the frame, which is injective. -/
theorem ucf_satisfied_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    {x : P} (hx : x ∈ S) :
    Satisfied (S.image F.toLocal) (F.toLocal x) ↔ Satisfied S x := by
  unfold Satisfied
  rw [foot_frame F (isValid_nonempty hS), std_target_frame F hS hx, (frame_injective F).eq_iff]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
