module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Shared fact: a point fixed by a reflection lies on its line

Source: elementary. The statement was previously proved in five files of
`Survey/UniformCircleFormation` under different names (`lct_reflect_fixed_on_line`, `fasf_line`,
`fslt_on_line`, `axf_line`, `lsr_fix_line`); cleanup task #6718.

| Source | Lean name | Status |
| --- | --- | --- |
| elementary | `ucf_reflect_fixed_on_line` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- If `p` is fixed by reflection in the line through `c` with direction `v`, i.e. `reflect c v p = p`, then `p` lies on that line, `OnLine c v p`. -/
theorem ucf_reflect_fixed_on_line {c v p : P} (h : reflect c v p = p) : OnLine c v p := by
  have h0 := congrArg (fun x : P => x.ofLp 0) h
  have h1 := congrArg (fun x : P => x.ofLp 1) h
  simp only [reflect, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  simp only [OnLine, cross, PiLp.sub_apply]
  linear_combination (v.ofLp 1 * h0 - v.ofLp 0 * h1) / 2

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
