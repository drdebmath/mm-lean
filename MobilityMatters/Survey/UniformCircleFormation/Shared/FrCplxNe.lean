module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Shared helper: a nonzero offset gives a nonzero complex number

A support lemma used by the angle arguments of `Survey/UniformCircleFormation`
(`argAt`, `cw`, §4.1, p. 23 of [Flocchini2017Uniform]). No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 p. 23, engine support | `ucf_cplx_ne` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- The complex number with the coordinates of `p - c` is nonzero when `p ≠ c`. -/
theorem ucf_cplx_ne {c p : P} (hp : p ≠ c) : (⟨(p - c).ofLp 0, (p - c).ofLp 1⟩ : ℂ) ≠ 0 := by
  intro h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [Complex.zero_re, Complex.zero_im] at h0 h1
  apply hp
  rw [← sub_eq_zero]
  ext i; fin_cases i
  · simpa using h0
  · simpa using h1

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
