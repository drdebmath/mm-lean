module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.SafetyInv

@[expose] public section

/-!
# Shared fact (fat robots, [Bhagat2024Fat]): points of a vertical segment going up

Status: PROVED.  One reusable lemma replacing three identical copies
(`PhaseCertLookS1OffSecond.os_seg_up`, `PhaseCertS2LookPreSecond.sp_seg_up`,
`PhaseCertS2LookPreVdest.vd_seg_up`).  New helper, no survey claim.

| source | Lean name | status |
|---|---|---|
| plane geometry: a point of the segment from `a` up by `h ≥ 0` has the `x` of `a`, is not lower, and is `a` at the height of `a` | `seg_up` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.OsSegUp

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models

/-- A point of the vertical segment from `a` up by `h ≥ 0`: same `x`, not lower, and `a` itself
when at the height of `a`. -/
theorem seg_up {a z : P} {h : ℝ} (hh : 0 ≤ h) (hz : z ∈ segment ℝ a !₂[a 0, a 1 + h]) :
    z 0 = a 0 ∧ a 1 ≤ z 1 ∧ (z 1 = a 1 → z = a) := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz
  have h0 : (α • a + β • (!₂[a 0, a 1 + h] : P)) 0 = a 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp
    linear_combination (a 0) * hαβ
  have h1 : (α • a + β • (!₂[a 0, a 1 + h] : P)) 1 = a 1 + β * h := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp
    linear_combination (a 1) * hαβ
  refine ⟨h0, ?_, fun he => ?_⟩
  · rw [h1]; nlinarith [mul_nonneg hβ hh]
  · ext m
    fin_cases m
    · exact h0
    · exact he

end MobilityMatters.Survey.MutualVisibility.Shared.OsSegUp
