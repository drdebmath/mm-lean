module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm

@[expose] public section

/-!
# Shared fact: an aligned robot at the third radius is its own finish target

Previously proved separately as `first_frozen_aligned_targets`
(`AsyncCircleFinishFrozen`) and `window_boundary_targets`
(`AsyncCircleFinishWindow`); cleanup task #6633.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform arXiv Lemma 5.3.10, pp. 65-66 (elementary fact) | `dup_first_frozen_aligned_targets` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- If the radius is positive, `x` lies at distance `radius S / 3` from the center, the finish-rule foot `Fs S x` is on the smallest enclosing circle, and `x` is on the finish line (same ray from the center as the foot), then the finish target and the anti-foot of `x` both equal `x`: a robot already on its finish line at the inner radius has nowhere to move. -/
theorem dup_first_frozen_aligned_targets {Fs : FinishRule} {S : Finset P} {x : P}
    (hr : 0 < radius S) (hx : dist x (center S) = radius S / 3)
    (hF : OnSEC S (Fs S x)) (halign : OnFinishLine Fs S x) :
    finishTarget Fs S x = x ∧ antiFoot S x = x := by
  have hf : dist (Fs S x) (center S) = radius S := hF
  have hthird : 0 < radius S / 3 := by positivity
  have hsub : finishTarget Fs S x - center S = (1 / 3 : ℝ) • (Fs S x - center S) := by
    unfold finishTarget antiFoot
    rw [add_sub_cancel_left, hf]
    congr 1
    field_simp [hr.ne']
  have hnorm : ‖finishTarget Fs S x - center S‖ = radius S / 3 := by
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 3 : ℝ)), ← dist_eq_norm, hf]
    ring
  have hne : Fs S x - center S ≠ 0 := by
    rw [← norm_ne_zero_iff, ← dist_eq_norm, hf]
    exact hr.ne'
  have hsame : SameRay ℝ (x - center S) (finishTarget Fs S x - center S) := by
    rw [hsub]
    exact halign.trans (SameRay.sameRay_pos_smul_right _ (by norm_num)) (fun h => (hne h).elim)
  constructor
  · exact (sub_left_inj.mp (hsame.eq_of_norm_eq (by rw [← dist_eq_norm, hx, hnorm]))).symm
  · unfold antiFoot
    rw [hx, div_self hthird.ne', one_smul, add_sub_cancel]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
