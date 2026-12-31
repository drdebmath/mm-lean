module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Shared helper: reflection of a polar point

Source: cleanup task #4820. The private lemma `lac_polar_reflect` was proved identically in eight
files of `Survey/UniformCircleFormation`; it is stated here once.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_lac_polar_reflect` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
open MobilityMatters.Plane

/-- Reflecting the polar point at angle `a - q` in the line through `c` with direction the polar
vector of angle `a` gives the polar point at angle `a + q`. -/
theorem ucf_lac_polar_reflect (c : P) {s : ℝ} (hs : 0 < s) (r a q : ℝ) :
    reflect c (lacPolar 0 s a) (lacPolar c r (a - q)) = lacPolar c r (a + q) := by
  have hv : dot (lacPolar 0 s a) (lacPolar 0 s a) = s ^ 2 := by
    simp [lacPolar, dot]
    linear_combination s ^ 2 * Real.sin_sq_add_cos_sq a
  have hd : dot (lacPolar c r (a - q) - c) (lacPolar 0 s a) = r * s * Real.cos q := by
    simp [lacPolar, dot, Real.cos_sub, Real.sin_sub]
    linear_combination (r * s * Real.cos q) * Real.sin_sq_add_cos_sq a
  rw [reflect, hv, hd]
  have ext : ∀ {u w : P}, u.ofLp 0 = w.ofLp 0 → u.ofLp 1 = w.ofLp 1 → u = w := by
    intro u w h0 h1
    apply WithLp.ofLp_injective
    funext i
    fin_cases i
    · exact h0
    · exact h1
  apply ext <;>
    simp [lacPolar, PiLp.smul_apply, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add] <;>
    field_simp [hs.ne'] <;> ring

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
