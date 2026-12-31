module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdUnlockingFrame
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses

@[expose] public section

/-!
# Shared helper: a similarity frame preserves `IsLocked`

A support lemma for the similarity-invariance proofs of the walker and finish rules of
`Survey/UniformCircleFormation` ([Flocchini2017Uniform] (arXiv version), §4.1 pp. 29-31).
It replaces the identical proof bodies of `std_locked_frame`
(`AsyncCircleStdEquivariant.lean`), `ffe_locked_frame` (`AsyncFiveFinishEquivariant.lean`)
and `fiveq_locked_frame` (`AsyncFiveWalkerEquivariant.lean`). The frame invariance of
`IsImprovable` is a hypothesis, supplied by each caller from its own local lemmas. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform §4.1 pp. 29-31, helper | `ucf_locked_frame` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- A similarity frame preserves `IsLocked`, given that it preserves `IsImprovable` of every
class image: the number of analogy classes is frame invariant, and every class of the local set
is the image of a class of `S`. -/
theorem ucf_locked_frame (F : Frame) {S : Finset P} (hn : S.Nonempty) (hC : ¬ IsCoRadial S)
    (himp : ∀ C : Finset P,
      IsImprovable (S.image F.toLocal) (C.image F.toLocal) ↔ IsImprovable S C) :
    IsLocked (S.image F.toLocal) ↔ IsLocked S := by
  unfold IsLocked
  rw [numClasses_frame F hn hC]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨C, hC'⟩
    have hD : (C.image F.toGlobal).image F.toLocal = C := by
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        rw [F.toLocal_toGlobal]
        exact hz
      · intro hx
        exact ⟨F.toGlobal x, ⟨x, hx, rfl⟩, F.toLocal_toGlobal x⟩
    rw [← hD] at hC'
    exact ⟨_, (himp _).1 hC'⟩
  · rintro ⟨C, hC'⟩
    exact ⟨_, (himp C).2 hC'⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
