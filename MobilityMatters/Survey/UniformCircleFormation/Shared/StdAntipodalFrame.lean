module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom

@[expose] public section

/-!
# Shared helper: a similarity frame preserves `Antipodal`

A support lemma for the similarity-invariance proofs of the walker and finish rules of
`Survey/UniformCircleFormation` ([Flocchini2017Uniform] (arXiv version), §4.1 pp. 29-31).
It replaces the identical proof bodies of `std_antipodal_frame`
(`AsyncCircleStdEquivariant.lean`), `ffe_antipodal_frame` (`AsyncFiveFinishEquivariant.lean`)
and `fiveq_antipodal_frame` (`AsyncFiveWalkerEquivariant.lean`). No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1, engine support | `ucf_antipodal_frame` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A similarity frame preserves antipodality on a nonempty set: `F x` and `F y` are antipodal
in the image of `S` exactly when `x` and `y` are antipodal in `S`. -/
theorem ucf_antipodal_frame (F : Frame) {S : Finset P} (hS : S.Nonempty)
    (x y : P) :
    Antipodal (S.image F.toLocal) (F.toLocal x) (F.toLocal y) ↔ Antipodal S x y := by
  have H (T : Finset P) (a b : P) :
      a - center T = -(b - center T) ↔ a = antipode T b := by
    rw [sub_eq_iff_eq_add]
    unfold antipode
    rw [show center T - (b - center T) = -(b - center T) + center T by abel]
  unfold Antipodal
  simp only [onSEC_frame F hS, H, antipode_frame F hS, (frame_injective F).eq_iff]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
