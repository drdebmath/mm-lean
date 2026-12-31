module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers04

@[expose] public section

/-!
# Shared fact: a point of a radial segment is a positive multiple of the radius

Source: the radial transfer of Flocchini2017Uniform, procedure Half-disk p. 36 and
Lemmas 5.3.4–5.3.5, pp. 59–63: a point of the segment from `x` to `o + c • (x - o)`
(`0 < c`) lies on the ray from `o` through `x`, at a multiple at most `1` when `c ≤ 1`.
Previously proved separately in three files of `Survey/UniformCircleFormation`
(`chsf_radial_parameter`, `chsar_radial_param`, `chsbo_radial_param`; cleanup task #5003),
which are now thin applications of this lemma.

| Source | Lean name | Status |
| --- | --- | --- |
| Helper: radial segment parameter (p. 36, Lemmas 5.3.4–5.3.5) | `ucf_radial_segment_param` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

noncomputable section

/-- A point `q` of `segment ℝ x (o + c • (x - o))` with `0 < c` is a positive multiple of
`x - o`: `q - o = μ • (x - o)` with `μ > 0`; when `c ≤ 1`, also `μ ≤ 1`. -/
theorem ucf_radial_segment_param {o x q : P} {c : ℝ} (hc : 0 < c)
    (hq : q ∈ segment ℝ x (o + c • (x - o))) :
    ∃ μ : ℝ, 0 < μ ∧ (c ≤ 1 → μ ≤ 1) ∧ q - o = μ • (x - o) := by
  obtain ⟨t, ht0, ht1, ht⟩ := ch4_seg_combo (o := o) hq
  rw [add_sub_cancel_left, smul_smul, ← add_smul] at ht
  refine ⟨1 - t + t * c, ?_, fun hc1 => ?_, ht⟩
  · by_cases hc1 : c ≤ 1
    · nlinarith [mul_le_mul_of_nonneg_left hc1 (sub_nonneg.mpr ht1)]
    · nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hc1)) ht0]
  · nlinarith [mul_le_mul_of_nonneg_left hc1 ht0]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
