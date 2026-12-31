module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses

@[expose] public section

/-!
# Shared helper: a similarity frame preserves `IsMovable`

A support lemma for the similarity-invariance proofs of the walker and finish rules of
`Survey/UniformCircleFormation` ([Flocchini2017Uniform] (arXiv version), §4.1 pp. 29-31).
It replaces the identical proof bodies of `std_movable_frame` (`AsyncCircleStdEquivariant.lean`),
`ffe_movable_frame` (`AsyncFiveFinishEquivariant.lean`) and `fiveq_movable_frame`
(`AsyncFiveWalkerEquivariant.lean`), which stay as thin applications (task #5080). No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 p. 29, movable classes are frame-invariant (non-co-radial `S`) | `ucf_movable_frame` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A similarity frame preserves `IsMovable` of a class `C` of a nonempty, non-co-radial
configuration `S`: analogy classes are frame-invariant (`fc_isAnalogyClass_frame`), and the
frame maps the smallest enclosing circles of `S` and `S \ C` to those of their images. -/
theorem ucf_movable_frame (F : Frame) {S : Finset P} (hS : S.Nonempty)
    (hc : ¬ IsCoRadial S) (C : Finset P) :
    IsMovable (S.image F.toLocal) (C.image F.toLocal) ↔ IsMovable S C := by
  classical
  unfold IsMovable
  rw [fc_isAnalogyClass_frame F hc]
  by_cases hclass : IsAnalogyClass S C
  · have hsub : C ⊆ S := by
      obtain ⟨x, _, rfl⟩ := hclass
      exact Finset.filter_subset _ _
    by_cases e : C = S
    · simp [e]
    have hd : (S \ C).Nonempty := by
      obtain ⟨y, hy, hyC⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne hsub e)
      exact ⟨y, Finset.mem_sdiff.2 ⟨hy, hyC⟩⟩
    have hi := frame_injective F
    rw [← Finset.image_sdiff S C hi, center_frame F hS, center_frame F hd, radius_frame F hS,
      radius_frame F hd]
    have hn : C.image F.toLocal ≠ S.image F.toLocal := fun he => e (Finset.image_injective hi he)
    simp [hclass, e, hn, hi.eq_iff, (ne_of_gt F.scale_pos)]
  · simp [hclass]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
