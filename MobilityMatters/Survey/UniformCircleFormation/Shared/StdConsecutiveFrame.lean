module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdNextReflIff

@[expose] public section

/-!
# Shared helper: a similarity frame preserves `Consecutive`

A support lemma for the similarity-invariance proofs of the walker and finish rules of
`Survey/UniformCircleFormation` ([Flocchini2017Uniform] (arXiv version), §4.1 pp. 29-31).
It replaces the identical proof bodies of `std_consecutive_frame`
(`AsyncCircleStdEquivariant.lean`), `ffe_consecutive_frame` (`AsyncFiveFinishEquivariant.lean`)
and `fiveq_consecutive_frame` (`AsyncFiveWalkerEquivariant.lean`). No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1, engine support | `ucf_consecutive_frame` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A similarity frame preserves consecutiveness on a set without co-radial points:
`F x` and `F y` are consecutive in the image of `S` exactly when `x` and `y` are consecutive
in `S`. -/
theorem ucf_consecutive_frame (F : Frame) {S : Finset P} (hC : ¬ IsCoRadial S)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    Consecutive (S.image F.toLocal) (F.toLocal x) (F.toLocal y) ↔ Consecutive S x y := by
  unfold Consecutive
  simp only [(frame_injective F).ne_iff]
  by_cases hd : 0 < F.R.det
  · rw [fc_next_rot F ⟨x, hx⟩ hC hd hx, fc_next_rot F ⟨x, hx⟩ hC hd hy]
    simp only [(frame_injective F).eq_iff]
  · rw [ucf_cwNext_refl_iff F hC hd hy hx, ucf_cwNext_refl_iff F hC hd hx hy, or_comm]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
