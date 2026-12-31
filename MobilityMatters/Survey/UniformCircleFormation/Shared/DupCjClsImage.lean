module

public import MobilityMatters.Plane.LCM

@[expose] public section

/-!
# Shared helper: a class given by a key is the image of the index class

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) a key-class on an indexed set is the image of the index class | `MobilityMatters.Survey.UniformCircleFormation.Shared.cls_image_shared` | PROVED |

Cleanup of task #7033: one copy of the helper previously proved separately as
`cj_cls_image` in `AsyncCircleCautiousJob` and as `igm_cls_image` in
`AsyncCirclePhaseInvalidGeometry`. Those names stay as thin applications.
No survey claim.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Shared

open MobilityMatters.Plane

/-- A class given by a key, on an indexed set, is the image of the index class. -/
theorem cls_image_shared {n : ℕ} {S : Finset P} {b : Fin n → P} (hS : S = Finset.univ.image b)
    (cls : P → Finset P) (κS : P → List ℝ) (κ : Fin n → List ℝ)
    (hcls : ∀ x y, y ∈ cls x ↔ y ∈ S ∧ κS y = κS x) (h : ∀ i, κS (b i) = κ i) (i : Fin n) :
    cls (b i) = (Finset.univ.filter fun j => κ j = κ i).image b := by
  ext x
  rw [hcls]
  constructor
  · rintro ⟨hx, hk⟩
    rw [hS] at hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image_of_mem b
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← h, ← h]; exact hk⟩)
  · intro hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨by rw [hS]; exact Finset.mem_image_of_mem b (Finset.mem_univ _), ?_⟩
    rw [h, h]
    exact (Finset.mem_filter.1 hj).2

end MobilityMatters.Survey.UniformCircleFormation.Shared
