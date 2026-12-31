module

public import MobilityMatters.Plane.Robots
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Mutual visibility: the height on a segment lies between its end heights

Shared helper of the `SafetyCore` and `SafetyNC` files of
`LightsAsyncOneAxis/Poudel2021FaultTolerant`.

| source | Lean name | status |
|---|---|---|
| plane geometry: heights on a segment whose end `b` is not above `a` | `sc_seg_y` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters.Plane

/-- On a segment whose end `b` is not above `a`, the height lies between. -/
theorem sc_seg_y {a b x : P} (hx : x ∈ segment ℝ a b) (h : b 1 ≤ a 1) :
    b 1 ≤ x 1 ∧ x 1 ≤ a 1 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  obtain rfl : t = 1 - s := by linarith
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 := mul_nonneg hs (sub_nonneg.2 h)
  have h2 := mul_nonneg ht (sub_nonneg.2 h)
  constructor <;> nlinarith

end MobilityMatters.Survey.MutualVisibility.Shared
