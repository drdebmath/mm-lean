module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses

@[expose] public section

/-!
# Shared helper: the clockwise sequence enumerates a non-co-radial set

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform arXiv, sector bookkeeping (helper only) | `dup_fs_seq_surj` | PROVED |

One proof, shared by `AsyncCircleFinishSectors` (`fs_seq_surj`),
`AsyncCircleFinishTransport` (`fb_seq_surj`) and `AsyncCirclePhaseFinishGeom`
(`fg_fb_seq_surj`), which apply it.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- In a non-co-radial set `A` with a point `e ∈ A`, every point of `A` occurs in the clockwise sequence `cwSeq A e` (injectivity on the first `A.card` indices plus a cardinality count). -/
theorem dup_fs_seq_surj {A : Finset P} (hC : ¬ IsCoRadial A) {e : P} (he : e ∈ A) :
    ∀ x ∈ A, ∃ i, cwSeq A e i = x := by
  have hinj : Set.InjOn (cwSeq A e) (Finset.range A.card : Set ℕ) := by
    intro i hi j hj hij
    have hi' := fc_seq_rank hC he i (Finset.mem_range.1 (Finset.mem_coe.1 hi))
    have hj' := fc_seq_rank hC he j (Finset.mem_range.1 (Finset.mem_coe.1 hj))
    rw [hij] at hi'
    omega
  have hsub : (Finset.range A.card).image (cwSeq A e) ⊆ A := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact fc_seq_mem he i
  have heq := Finset.eq_of_subset_of_card_le hsub
    ((Finset.card_image_of_injOn hinj).trans (Finset.card_range _)).symm.le
  intro x hx
  rw [← heq] at hx
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
  exact ⟨i, hi⟩
