module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Uniform circle formation: the unoriented angle and the clockwise angle have the same cosine

Shared proof of the lemma that was copied as `bas_cos_cw`, `eqc_cos_cw`, `p4e_cos_cw`,
`p4s_cos_cw`, `p3e_cos_cw`, `p3s_cos_cw` in the Async pre-regular cover files (cleanup #4976).
Source: [Flocchini2017Uniform] §4.1 (angles `θ` and clockwise angles of a configuration).

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 (cosine of `∠ a c b` equals cosine of the clockwise angle `cw c a b`) | `ucf_cos_cw` | PROVED |

Proof: pass through the complex arguments `argAt` (`Complex.cos_arg`, `Complex.sin_arg`) and the
coordinate form of the inner product (`ucf_inner_coords`, `ucf_cplx_norm` of Shared/Helpers01.lean).
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- For points `a`, `b` different from `c`, the cosine of the unoriented angle `∠ a c b` equals
the cosine of the clockwise angle `cw c a b` around `c`. -/
theorem ucf_cos_cw {c a b : P} (ha : a ≠ c) (hb : b ≠ c) :
    Real.cos (EuclideanGeometry.angle a c b) = Real.cos (cw c a b) := by
  have hu : a - c ≠ 0 := sub_ne_zero.2 ha
  have hv : b - c ≠ 0 := sub_ne_zero.2 hb
  have hnu : 0 < ‖a - c‖ := norm_pos_iff.2 hu
  have hnv : 0 < ‖b - c‖ := norm_pos_iff.2 hv
  have hza : (⟨(a - c).ofLp 0, (a - c).ofLp 1⟩ : ℂ) ≠ 0 := by
    intro h; apply hnu.ne'; rw [← ucf_cplx_norm, h, norm_zero]
  have hzb : (⟨(b - c).ofLp 0, (b - c).ofLp 1⟩ : ℂ) ≠ 0 := by
    intro h; apply hnv.ne'; rw [← ucf_cplx_norm, h, norm_zero]
  have h1 : Real.cos (cw c a b) = Real.cos (argAt c a - argAt c b) := by
    unfold cw
    rw [toIcoMod]
    simp only [zsmul_eq_mul]
    rw [show argAt c a - argAt c b - ↑(toIcoDiv Real.two_pi_pos 0 (argAt c a - argAt c b)) *
      (2 * Real.pi) = argAt c a - argAt c b -
        ↑(toIcoDiv Real.two_pi_pos 0 (argAt c a - argAt c b)) * (2 * Real.pi) from rfl]
    exact Real.cos_sub_int_mul_two_pi _ _
  rw [h1, Real.cos_sub]
  unfold argAt
  rw [Complex.cos_arg hza, Complex.cos_arg hzb, Complex.sin_arg, Complex.sin_arg,
    ucf_cplx_norm, ucf_cplx_norm]
  simp only [EuclideanGeometry.angle, vsub_eq_sub, InnerProductGeometry.cos_angle, ucf_inner_coords]
  field_simp

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
