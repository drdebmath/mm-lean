module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrCplxNe
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Uniform circle formation: the angular distance equals the clockwise angle below `π`

Source: elementary plane geometry (no paper statement). The lemma was proved identically as
`tss_theta_eq_cw` (`AsyncCircleSecSymmetry`), `au_theta_eq_cw` (`AsyncCircleTargetAsymUnique`),
`mlg_theta_eq_cw` (`AsyncManyLinkGeometry`) and `bas_tss_theta_eq_cw`
(`AsyncPreRegularCoverBiAllSECPairs`) (cleanup task #6565); those names are now thin applications
of `ucf_theta_eq_cw`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_cos_cw_mul`, `ucf_theta_eq_cw` | PROVED |

Proof: both angles have the same cosine (times the product of the norms), and cosine is injective
on `[0, π]`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- The cosine of the clockwise angle `cw c e p` from `e` to `p` about `c`, times the product of the complex norms of the coordinate vectors of `e - c` and `p - c`, equals `dot (e - c) (p - c)`. Requires `e ≠ c` and `p ≠ c`. -/
theorem ucf_cos_cw_mul {c e p : P} (he : e ≠ c) (hp : p ≠ c) :
    Real.cos (cw c e p) * (‖(⟨(e - c).ofLp 0, (e - c).ofLp 1⟩ : ℂ)‖ *
      ‖(⟨(p - c).ofLp 0, (p - c).ofLp 1⟩ : ℂ)‖) = dot (e - c) (p - c) := by
  set ze : ℂ := ⟨(e - c).ofLp 0, (e - c).ofLp 1⟩ with hze
  set zp : ℂ := ⟨(p - c).ofLp 0, (p - c).ofLp 1⟩ with hzp
  have hze0 : ze ≠ 0 := ucf_cplx_ne he
  have hzp0 : zp ≠ 0 := ucf_cplx_ne hp
  have hne : 0 < ‖ze‖ := norm_pos_iff.2 hze0
  have hnp : 0 < ‖zp‖ := norm_pos_iff.2 hzp0
  have hs : Real.cos (cw c e p) = Real.cos (argAt c e - argAt c p) := by
    unfold cw
    rw [toIcoMod, zsmul_eq_mul]
    exact Real.cos_sub_int_mul_two_pi _ _
  rw [hs, Real.cos_sub]
  unfold argAt
  rw [← hze, ← hzp, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg hze0, Complex.cos_arg hzp0]
  field_simp
  simp only [hze, hzp, dot]

/-- For `p` and `q` distinct from `center S`, if the clockwise angle `cw (center S) p q` is at most `Real.pi`, then the geometric angle `theta S p q` equals that clockwise angle. The proof uses `ucf_cos_cw_mul` and injectivity of cosine on `[0, Real.pi]`. -/
theorem ucf_theta_eq_cw (S : Finset P) {p q : P} (hp : p ≠ center S) (hq : q ≠ center S)
    (hle : cw (center S) p q ≤ Real.pi) : theta S p q = cw (center S) p q := by
  have h1 := ucf_cos_cw_mul hp hq
  rw [ucf_cplx_norm, ucf_cplx_norm] at h1
  have h2 : Real.cos (theta S p q) * (‖p - center S‖ * ‖q - center S‖) =
      dot (p - center S) (q - center S) := by
    unfold theta EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle_mul_norm_mul_norm, ucf_inner_coords]
    rfl
  have hN : 0 < ‖p - center S‖ * ‖q - center S‖ :=
    mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hp)) (norm_pos_iff.2 (sub_ne_zero.2 hq))
  have hcos : Real.cos (theta S p q) = Real.cos (cw (center S) p q) := by
    have := h2.trans h1.symm
    exact mul_right_cancel₀ hN.ne' this
  apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨(fc_cw_mem _ _ _).1, hle⟩ hcos

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
