module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom

@[expose] public section

/-!
# Shared helper: a similarity frame preserves the footprint set

A support lemma for the similarity-invariance proofs of `Survey/UniformCircleFormation`
([Flocchini2017Uniform] (arXiv version), §4.1 p. 29, footprints `F(S)`). It replaces the identical
proofs of `std_footSet_frame` (`AsyncCircleStdEquivariant.lean`), `fiveq_footSet_frame`
(`AsyncFiveWalkerEquivariant.lean`) and `bic_footSet_frame` (`AsyncPreRegularCoverBiCrit.lean`),
which stay as thin applications. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 p. 29, footprints commute with similarities | `ucf_footSet_frame` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A similarity frame maps the footprint set of a nonempty set to the footprint set of its image. -/
theorem ucf_footSet_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    footSet (S.image F.toLocal) = (footSet S).image F.toLocal := by
  classical
  unfold footSet
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun x _ => by
    simp only [Function.comp_apply]
    exact foot_frame F hS x

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
