module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Shared fact: a vector on the line of `u` is a multiple of `u`

Elementary plane geometry. Previously proved three times: `cbrf_parallel`
(AsyncCircleLookCentralHalfRaysFreshB.lean), `cbo_parallel`
(AsyncCircleLookCentralHalfSafeBOffLine.lean) and `hdo_parallel`
(AsyncCircleLookHalfDiskOuterPaths.lean); cleanup task #5004. The old names remain as thin
applications of `ucf_parallel`.

| Source | Lean name | Status |
| --- | --- | --- |
| elementary | `ucf_parallel` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A plane vector `X` with `cross u X = 0` (on the line of `u ≠ 0`) is `(dot u X / dot u u) • u`. -/
theorem ucf_parallel {u X : P} (hu : u ≠ 0) (h : cross u X = 0) :
    X = (dot u X / dot u u) • u := by
  have huu : 0 < dot u u := by rw [← ucf_norm_sq]; exact pow_pos (norm_pos_iff.2 hu) 2
  have h0 : X - (dot u X / dot u u) • u = 0 := by
    apply chg_zero_of hu
    · simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h ⊢
      linear_combination h
    · have e : ∀ c : ℝ, dot u (X - c • u) = dot u X - c * dot u u := fun c => by
        simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e, div_mul_cancel₀ _ huu.ne', sub_self]
  exact sub_eq_zero.1 h0

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
