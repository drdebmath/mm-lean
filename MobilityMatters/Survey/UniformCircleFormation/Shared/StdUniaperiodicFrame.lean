module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02

@[expose] public section

/-!
# Shared helper: a similarity frame preserves `IsUniAperiodic`

A support lemma for the similarity-invariance proofs of the walker and finish rules of
`Survey/UniformCircleFormation` ([Flocchini2017Uniform] (arXiv version), §4.1 pp. 29-31).
It replaces the identical proof bodies of `std_uniAperiodic_frame`
(`AsyncCircleStdEquivariant.lean`), `ffe_uniAperiodic_frame`
(`AsyncFiveFinishEquivariant.lean`) and `fiveq_uniAperiodic_frame`
(`AsyncFiveWalkerEquivariant.lean`). No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform §4.1 pp. 29-31, helper | `ucf_uniAperiodic_frame` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A similarity frame preserves `IsUniAperiodic` of a Valid set: the period and the card are
frame invariant, and so are `alphaMin` and `betaMin` (up to sign when the frame is reflected). -/
theorem ucf_uniAperiodic_frame (F : Frame) {T : Finset P} (hT : IsValid T) :
    IsUniAperiodic (T.image F.toLocal) ↔ IsUniAperiodic T := by
  have hn := isValid_nonempty hT
  unfold IsUniAperiodic IsAperiodic
  rw [period_frame F hn hT.2.1, Finset.card_image_of_injective _ (frame_injective F),
    fc_alphaMin F hn hT.2.1, fc_betaMin F hn hT.2.1]
  by_cases hd : 0 < F.R.det <;> simp [hd, ne_comm]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
