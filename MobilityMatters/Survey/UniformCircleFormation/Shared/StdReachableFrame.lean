module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Shared helper: a similarity frame preserves `Reachable` of the target

A support lemma for the similarity-invariance proofs of the walker and finish rules of
`Survey/UniformCircleFormation` ([Flocchini2017Uniform] (arXiv version), §4.1 pp. 29-31).
It replaces the identical proof bodies of `std_reachable_frame`
(`AsyncCircleStdEquivariant.lean`), `ffe_reachable_frame` (`AsyncFiveFinishEquivariant.lean`)
and `fiveq_reachable_frame` (`AsyncFiveWalkerEquivariant.lean`). No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform §4.1 pp. 29-31 (target reachability, similarity invariance) | `ucf_reachable_frame` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A similarity frame preserves reachability of the target of a point of a Valid set on `SEC`. -/
theorem ucf_reachable_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (hSEC : ∀ y ∈ S, OnSEC S y) {x : P} (hx : x ∈ S) :
    Reachable (S.image F.toLocal) (F.toLocal x) (target (S.image F.toLocal) (F.toLocal x)) ↔
      Reachable S x (target S x) := by
  classical
  have hr := ft_radius_pos hS
  unfold Reachable
  rw [std_target_frame F hS hx, center_frame F (ft_valid_nonempty hS),
    ← Finset.image_erase (frame_injective F)]
  exact sameSector_frame F _ _ _ _ (fc_sec_ne hr (hSEC x hx))
    (fc_sec_ne hr (std_target_onSEC hS hSEC hx))
    (fun e he => fc_sec_ne hr (hSEC e (Finset.mem_of_mem_erase he)))

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
