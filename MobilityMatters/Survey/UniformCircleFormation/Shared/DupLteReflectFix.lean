module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.TssPtExt

@[expose] public section

/-!
# Shared fact: a point on the line is fixed by the reflection in that line

Source: elementary. The statement was proved in three files of `Survey/UniformCircleFormation`
under different names (`lte_reflect_fix`, `axf_fix`, `hxt_reflect_fix`); cleanup task #6703.

| Source | Lean name | Status |
| --- | --- | --- |
| elementary | `ucf_reflect_fix` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A point `x` on the line through `c` in direction `v` is fixed by reflection in that line. `h : OnLine c v x` means `cross v (x - c) = 0`, and `hs : dot v v ≠ 0` says `v` is nonzero. -/
theorem ucf_reflect_fix {c v x : P} (hs : dot v v ≠ 0) (h : OnLine c v x) :
    reflect c v x = x := by
  have hK : 2 * dot (x - c) v / dot v v * dot v v = 2 * dot (x - c) v := div_mul_cancel₀ _ hs
  unfold OnLine at h
  apply ucf_pt_ext
  · simp only [reflect, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    generalize 2 * dot (x - c) v / dot v v = K at hK ⊢
    apply mul_left_cancel₀ hs
    simp only [dot, cross, PiLp.sub_apply] at hK h ⊢
    linear_combination v.ofLp 0 * hK + 2 * v.ofLp 1 * h
  · simp only [reflect, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    generalize 2 * dot (x - c) v / dot v v = K at hK ⊢
    apply mul_left_cancel₀ hs
    simp only [dot, cross, PiLp.sub_apply] at hK h ⊢
    linear_combination v.ofLp 1 * hK - 2 * v.ofLp 0 * h

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
