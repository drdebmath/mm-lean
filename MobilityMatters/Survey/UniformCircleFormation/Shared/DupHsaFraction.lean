module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious

@[expose] public section

/-!
# Shared fact: stop points of a non-rigid move

Source: [Flocchini2017Uniform] Lemma 5.3.6, pp. 61–62 (fairness argument). Previously proved
separately as `hsa_fraction`/`hsa_stop` (AsyncCirclePhaseHalfShortApproach) and
`relay_fraction`/`relay_stop` (AsyncCirclePhaseHalfShortRelayProgress); both are now thin
applications of the lemmas here.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6, pp. 61–62 | `dup_hsa_fraction`, `dup_hsa_stop` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The point at fraction `s ∈ [0, 1]` from `p` towards `D` lies on the segment `[p, D]` at
distance `s * dist p D` from `p`. -/
theorem dup_hsa_fraction (p D : P) {s : ℝ} (hs : 0 ≤ s) (h₁ : s ≤ 1) :
    p + s • (D - p) ∈ segment ℝ p D ∧
      dist p (p + s • (D - p)) = s * dist p D := by
  constructor
  · refine ⟨1 - s, s, sub_nonneg.mpr h₁, hs, by ring, ?_⟩
    rw [sub_smul, one_smul, smul_sub]
    abel
  · calc
      dist p (p + s • (D - p)) = ‖s • (D - p)‖ := by
        rw [dist_comm p (p + s • (D - p)), dist_eq_norm, add_sub_cancel_left]
      _ = s * dist p D := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, dist_comm p D, dist_eq_norm]

/-- The stop point of a move from `p` towards `D` (minimum move length `1`) lies on the segment
`[p, D]` and is at distance at least `min 1 (dist p D)` from `p`. -/
theorem dup_hsa_stop (p D : P) (τ : ℝ) :
    stopPoint p D τ 1 ∈ segment ℝ p D ∧
      min 1 (dist p D) ≤ dist p (stopPoint p D τ 1) := by
  unfold stopPoint
  split
  · exact ⟨right_mem_segment ℝ p D, min_le_right _ _⟩
  · rename_i hτ
    split
    · rename_i h
      obtain ⟨hs, hd⟩ := dup_hsa_fraction p D h.1 (lt_of_not_ge hτ).le
      exact ⟨hs, hd.symm ▸ (min_le_left _ _).trans h.2⟩
    · split
      · rename_i h
        have hD : 0 < dist p D := h.1.trans_le h.2
        have hle : 1 / dist p D ≤ 1 :=
          (div_le_iff₀ hD).2 (by simpa only [one_mul] using h.2)
        obtain ⟨hs, hd⟩ := dup_hsa_fraction p D (div_nonneg zero_le_one hD.le) hle
        refine ⟨hs, ?_⟩
        rw [hd, div_mul_cancel₀ _ hD.ne']
        exact min_le_left _ _
      · exact ⟨right_mem_segment ℝ p D, min_le_right _ _⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
