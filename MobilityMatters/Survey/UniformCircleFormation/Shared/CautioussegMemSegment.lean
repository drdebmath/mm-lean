module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.CautioussegDistLine
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Shared helper: a point of a parametrised line between two others lies on their segment

| Source | Lean name | Status |
| --- | --- | --- |
| Helper (no paper statement): on the line `c + k • v`, a point `c + t • v` closer to `c + k • v` than `c + v` is, and no farther from `c + v` than `c + k • v` is, lies on `segment ℝ (c + v) (c + k • v)` | `MobilityMatters.Survey.UniformCircleFormation.Shared.mem_segment_line_shared` | PROVED |

The proof was repeated in `AsyncCircleCautiousSegments` (`cautiousSeg_mem_segment`),
`AsyncCirclePhaseCautious` (`pcSeg_mem_segment`) and `AsyncPreRegularIntercept`
(`icvSeg_mem_segment`); those names stay as thin applications at the plane `P`
(cleanup task #5022). The lemma holds in any real normed space.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Shared

/-- On the line `c + k • v`, a point `c + t • v` strictly closer to `c + k • v` than `c + v` is, and no farther from `c + v` than `c + k • v` is, lies on the segment from `c + v` to `c + k • v`. -/
theorem mem_segment_line_shared {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c v : E} {t k : ℝ}
    (h1 : dist (c + t • v) (c + k • v) < dist (c + v) (c + k • v))
    (h2 : dist (c + v) (c + t • v) ≤ dist (c + v) (c + k • v)) :
    c + t • v ∈ segment ℝ (c + v) (c + k • v) := by
  have e1 : c + v = c + (1 : ℝ) • v := by rw [one_smul]
  rw [e1] at h1 h2 ⊢
  simp only [dist_line_smul_shared] at h1 h2
  have hv : 0 < ‖v‖ := by
    by_contra hv
    have : ‖v‖ = 0 := le_antisymm (not_lt.mp hv) (norm_nonneg v)
    rw [this, mul_zero, mul_zero] at h1
    exact lt_irrefl _ h1
  have h1' : |t - k| < |1 - k| := lt_of_mul_lt_mul_right h1 hv.le
  have h2' : |1 - t| ≤ |1 - k| := le_of_mul_le_mul_right h2 hv
  have hk : k ≠ 1 := by
    intro hk; rw [hk, sub_self, abs_zero] at h1'; exact absurd h1' (not_lt.mpr (abs_nonneg _))
  have hθ : 0 ≤ (t - 1) / (k - 1) ∧ (t - 1) / (k - 1) ≤ 1 := by
    rcases lt_or_gt_of_ne hk with hk | hk
    · have hk' : k - 1 < 0 := by linarith
      rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - k)] at h1' h2'
      have := abs_lt.mp h1'
      have := abs_le.mp h2'
      constructor
      · exact div_nonneg_of_nonpos (by linarith) hk'.le
      · rw [div_le_one_of_neg hk']; linarith
    · have hk' : 0 < k - 1 := by linarith
      rw [abs_of_neg (by linarith : 1 - k < (0 : ℝ))] at h1' h2'
      have := abs_lt.mp h1'
      have := abs_le.mp h2'
      constructor
      · exact div_nonneg (by linarith) hk'.le
      · rw [div_le_one hk']; linarith
  refine ⟨1 - (t - 1) / (k - 1), (t - 1) / (k - 1), by linarith [hθ.2], hθ.1, by ring, ?_⟩
  have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk
  have : (1 - (t - 1) / (k - 1)) * 1 + (t - 1) / (k - 1) * k = t := by
    field_simp; ring
  calc (1 - (t - 1) / (k - 1)) • (c + (1 : ℝ) • v) + ((t - 1) / (k - 1)) • (c + k • v)
      = (1 - (t - 1) / (k - 1) + (t - 1) / (k - 1)) • c +
          ((1 - (t - 1) / (k - 1)) * 1 + (t - 1) / (k - 1) * k) • v := by module
    _ = c + t • v := by rw [this, sub_add_cancel, one_smul]

end MobilityMatters.Survey.UniformCircleFormation.Shared
