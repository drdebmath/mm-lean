module

public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedThreeDefs
public import MobilityMatters.Survey.PatternFormation.Shared.ThreeTypeCommon

@[expose] public section

/-!
# Pattern formation, three robots: a similarity through two prescribed points (cleanup of hub task 6762)

Shared by `AsyncDisorientedThreeTypeI` and `AsyncDisorientedThreeTypeII`, which each carried a
copy.  No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| plane geometry (helper) | `twoMap_common` | DEFINED |
| plane geometry (helper) | `twoSim_common` | PROVED |
-/

namespace MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule.Three

open MobilityMatters.Plane

/-- The rotation-scaling similarity sending `u ↦ p`, `v ↦ q`. -/
noncomputable def twoMap_common (u v p q : P) (z : P) : P :=
  let W := (v.ofLp 0 - u.ofLp 0) ^ 2 + (v.ofLp 1 - u.ofLp 1) ^ 2
  let α := ((q.ofLp 0 - p.ofLp 0) * (v.ofLp 0 - u.ofLp 0) +
    (q.ofLp 1 - p.ofLp 1) * (v.ofLp 1 - u.ofLp 1)) / W
  let β := ((q.ofLp 1 - p.ofLp 1) * (v.ofLp 0 - u.ofLp 0) -
    (q.ofLp 0 - p.ofLp 0) * (v.ofLp 1 - u.ofLp 1)) / W
  !₂[p.ofLp 0 + α * (z.ofLp 0 - u.ofLp 0) - β * (z.ofLp 1 - u.ofLp 1),
     p.ofLp 1 + β * (z.ofLp 0 - u.ofLp 0) + α * (z.ofLp 1 - u.ofLp 1)]

/-- Given distinct source points `u ≠ v` and distinct target points `p ≠ q`, there is a similarity `σ` (an `IsSimilarity`) sending `u ↦ p` and `v ↦ q`. -/
theorem twoSim_common {u v p q : P} (huv : u ≠ v) (hpq : p ≠ q) :
    ∃ σ : P → P, MobilityMatters.Specs.IsSimilarity σ ∧ σ u = p ∧ σ v = q := by
  have hW : 0 < (v.ofLp 0 - u.ofLp 0) ^ 2 + (v.ofLp 1 - u.ofLp 1) ^ 2 := by
    have := dsq v u
    have : 0 < dist v u := dist_pos.mpr (Ne.symm huv)
    nlinarith
  refine ⟨twoMap_common u v p q, ⟨dist p q / dist u v, div_pos (dist_pos.mpr hpq) (dist_pos.mpr huv),
    fun x y => ?_⟩, ?_, ?_⟩
  · apply dist_eq_of_sq dist_nonneg
      (mul_nonneg (div_nonneg dist_nonneg dist_nonneg) dist_nonneg)
    have hduv : dist u v ^ 2 = (v.ofLp 0 - u.ofLp 0) ^ 2 + (v.ofLp 1 - u.ofLp 1) ^ 2 := by
      rw [dist_comm, dsq]
    have hdpq : dist p q ^ 2 = (q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2 := by
      rw [dist_comm, dsq]
    rw [mul_pow, div_pow, hduv, hdpq, dsq, dsq]
    simp only [twoMap_common, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · apply pt_ext <;> simp [twoMap_common]
  · apply pt_ext <;> simp only [twoMap_common, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> field_simp <;> ring

end MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule.Three
