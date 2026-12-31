module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdConsecutiveFrame
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses

@[expose] public section

/-!
# Shared helper: a similarity frame preserves `IsUnlocking`

A support lemma for the similarity-invariance proofs of the walker and finish rules of
`Survey/UniformCircleFormation` ([Flocchini2017Uniform] (arXiv version), §4.1 pp. 29-31).
It replaces the identical proof bodies of `std_unlocking_frame`
(`AsyncCircleStdEquivariant.lean`), `ffe_unlocking_frame` (`AsyncFiveFinishEquivariant.lean`)
and `fiveq_unlocking_frame` (`AsyncFiveWalkerEquivariant.lean`). The frame invariance of
`IsLocked` and `IsMovable` is a hypothesis, supplied by each caller from its own local lemmas.
No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform §4.1 pp. 29-31, helper | `ucf_unlocking_frame` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A similarity frame preserves `IsUnlocking`, given that it preserves `IsLocked` of the set and
`IsMovable` of every class. -/
theorem ucf_unlocking_frame (F : Frame) {S : Finset P} (hn : S.Nonempty) (hC : ¬ IsCoRadial S)
    (hlock : IsLocked (S.image F.toLocal) ↔ IsLocked S)
    (hmov : ∀ C : Finset P, IsMovable (S.image F.toLocal) (C.image F.toLocal) ↔ IsMovable S C)
    (C : Finset P) :
    IsUnlocking (S.image F.toLocal) (C.image F.toLocal) ↔ IsUnlocking S C := by
  classical
  unfold IsUnlocking
  rw [hlock, hmov]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hm
  have hc : C ⊆ S := by
    obtain ⟨x, _, rfl⟩ := hm.1
    exact Finset.filter_subset _ _
  simp only [Finset.exists_mem_image]
  constructor
  · rintro ⟨x, hx, y, hy, he, hnm⟩
    rw [analogyClass_frame F hn hC hy, hmov] at hnm
    exact ⟨x, hx, y, hy, (ucf_consecutive_frame F hC (hc hx) hy).1 he, hnm⟩
  · rintro ⟨x, hx, y, hy, he, hnm⟩
    refine ⟨x, hx, y, hy, (ucf_consecutive_frame F hC (hc hx) hy).2 he, ?_⟩
    rwa [analogyClass_frame F hn hC hy, hmov]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
