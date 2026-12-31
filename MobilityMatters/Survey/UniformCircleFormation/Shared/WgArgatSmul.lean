module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Shared helper: a positive radial scaling about `c` preserves the argument about `c`

Engine support lemma for the radial moves of `Survey/UniformCircleFormation`
([Flocchini2017Uniform], §4.1 pp. 22–32): the anti-footprint move `x ↦ c + (1/3) • (x - c)` and
the walker moves keep the ray from the centre. If `y - c = t • (x - c)` with `0 < t`, the complex
number attached to `y - c` is the positive real multiple `t` of the one attached to `x - c`, and
`Complex.arg_real_mul` removes a positive real factor, so `argAt c y = argAt c x`.

It replaces the three identical proof copies `wg_argAt_smul` (`AsyncCircleWalkerGeometry`),
`mlg_arg` (`AsyncManyLinkGeometry`) and `manyLink_radial_arg` (`AsyncManyLinkRadial`), which are
now thin applications of it. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 pp. 22–32, engine support | `ucf_argAt_smul` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A positive radial scaling about `c` preserves the argument about `c`: if
`y - c = t • (x - c)` with `0 < t`, then `argAt c y = argAt c x`. -/
theorem ucf_argAt_smul {c x y : P} {t : ℝ} (ht : 0 < t) (h : y - c = t • (x - c)) :
    argAt c y = argAt c x := by
  have hz : (⟨(y - c).ofLp 0, (y - c).ofLp 1⟩ : ℂ) =
      (t : ℂ) * ⟨(x - c).ofLp 0, (x - c).ofLp 1⟩ := by
    rw [h]
    apply Complex.ext <;> simp
  unfold argAt
  rw [hz, Complex.arg_real_mul _ ht]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
