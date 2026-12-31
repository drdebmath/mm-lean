module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Shared helper: a similarity frame preserves `IsImprovable`

A support lemma for the similarity-invariance proofs of the walker and finish rules of
`Survey/UniformCircleFormation` ([Flocchini2017Uniform] (arXiv version), §4.1 pp. 29-31).
It replaces the identical proof bodies of `std_improvable_frame`
(`AsyncCircleStdEquivariant.lean`), `ffe_improvable_frame` (`AsyncFiveFinishEquivariant.lean`)
and `fiveq_improvable_frame` (`AsyncFiveWalkerEquivariant.lean`). The frame invariance of
`IsMovable`, `Satisfied` and `Reachable` is a hypothesis, supplied by each caller from its own
local lemmas. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 p. 29, improvable classes are frame-invariant | `ucf_improvable_frame` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A similarity frame preserves `IsImprovable`, given that it preserves `IsMovable` of the class,
and `Satisfied` and `Reachable` (at the target) of every point of `S`. -/
theorem ucf_improvable_frame (F : Frame) {S : Finset P} (C : Finset P)
    (hmov : IsMovable (S.image F.toLocal) (C.image F.toLocal) ↔ IsMovable S C)
    (hsat : ∀ x ∈ S, Satisfied (S.image F.toLocal) (F.toLocal x) ↔ Satisfied S x)
    (hreach : ∀ x ∈ S, Reachable (S.image F.toLocal) (F.toLocal x)
        (target (S.image F.toLocal) (F.toLocal x)) ↔ Reachable S x (target S x)) :
    IsImprovable (S.image F.toLocal) (C.image F.toLocal) ↔ IsImprovable S C := by
  classical
  unfold IsImprovable
  rw [hmov]
  by_cases hm : IsMovable S C
  · have hc : C ⊆ S := by
      obtain ⟨x, _, rfl⟩ := hm.1
      exact Finset.filter_subset _ _
    simp only [Finset.exists_mem_image, Finset.forall_mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, hnx⟩, hg⟩
      exact ⟨hm, ⟨x, hx, fun ht => hnx ((hsat x (hc hx)).2 ht)⟩,
        fun x hx => (hreach x (hc hx)).1 (hg hx)⟩
    · rintro ⟨_, ⟨x, hx, hnx⟩, hg⟩
      exact ⟨hm, ⟨x, hx, fun ht => hnx ((hsat x (hc hx)).1 ht)⟩,
        fun x hx => (hreach x (hc hx)).2 (hg x hx)⟩
  · simp [hm]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
