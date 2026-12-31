module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs

@[expose] public section

/-!
# Uniform circle formation in ASYNC: shared helpers of the cautious candidates

Source: [Flocchini2017Uniform] (arXiv version), §4.2.1 and §5.1 (cautious move, critical points).
Cleanup of #6627: the proofs shared by `AsyncFiveCrit` and `AsyncPreRegularCoverBi`.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.2.1 (critical points enter `pathCritical` monotonically) | `ucf_dup_pc_mono` | PROVED |
| §4.2.1 (a point at a given distance on a ray depends only on the ray) | `ucf_dup_scale_ray` | PROVED |
| §4.2.1 (the cautious protocol proposes the endpoint or a critical point) | `ucf_dup_dest_mem` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The input critical points enter `pathCritical` monotonically. -/
theorem ucf_dup_pc_mono {S C C' : Finset P} (h : C ⊆ C') (d x : P) :
    pathCritical S C d x ⊆ pathCritical S C' d x := by
  unfold pathCritical
  dsimp only
  refine Finset.union_subset_union ?_ (Finset.image₂_subset ?_ ?_) <;>
    exact Finset.filter_subset_filter _ (Finset.insert_subset_insert _
      (Finset.union_subset_union h (Finset.image_subset_image h)))

/-- A point at a given distance on the ray through `x` only depends on the ray. -/
theorem ucf_dup_scale_ray {c a x : P} {L κ : ℝ} (hκ : 0 < κ) (hx : x - c = κ • (a - c))
    (ha : a ≠ c) : c + (L / dist x c) • (x - c) = c + (L / dist a c) • (a - c) := by
  have hda : 0 < dist a c := dist_pos.2 ha
  have hdist : dist x c = κ * dist a c := by
    rw [dist_eq_norm, hx, norm_smul, Real.norm_eq_abs, abs_of_pos hκ, ← dist_eq_norm]
  rw [hdist, hx, smul_smul]
  congr 2
  field_simp

/-- The cautious protocol only proposes the endpoint or a critical point of the path. -/
theorem ucf_dup_dest_mem {S M C : Finset P} {dir : Bool} {x y : P}
    (hy : y ∈ cautiousDest S M C dir x) (hyx : y ≠ x) :
    y ∈ insert (if dir then foot S x else antiFoot S x)
      (pathCritical S C (if dir then foot S x else antiFoot S x) x) := by
  cases dir
  · simp only [cautiousDest, Bool.false_eq_true, ↓reduceIte] at hy ⊢
    split_ifs at hy with hxM hfar hne
    · obtain ⟨hyc, -⟩ := hy
      exact (Finset.mem_filter.1 hyc).1
    · rw [Set.mem_singleton_iff.1 hy]
      exact Finset.mem_insert_self _ _
    · exact absurd (Set.mem_singleton_iff.1 hy) hyx
    · exact absurd (Set.mem_singleton_iff.1 hy) hyx
  · simp only [cautiousDest, ↓reduceIte] at hy ⊢
    split_ifs at hy with hxM hfar hne
    · obtain ⟨hyc, -⟩ := hy
      exact (Finset.mem_filter.1 hyc).1
    · rw [Set.mem_singleton_iff.1 hy]
      exact Finset.mem_insert_self _ _
    · exact absurd (Set.mem_singleton_iff.1 hy) hyx
    · exact absurd (Set.mem_singleton_iff.1 hy) hyx

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
