module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Uniform circle formation: equal distance and equal clockwise angle give equal points

Source: elementary plane geometry (no paper statement). The lemma was proved identically as
`tss_eq_of_cw` (`AsyncCircleSecSymmetry`) and `mlg_eq_of_cw` (`AsyncManyLinkGeometry`) (cleanup task
#6642); those names are now thin applications of `ucf_eq_of_cw`. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_eq_of_cw` | PROVED |

Proof: equal clockwise angles from `p` give `cw c q q' = 0`, so `q - c` and `q' - c` have the same
argument; equal norms then give equal coordinate vectors.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- Two points `q` and `q'` at the same distance from `c` (`‖q - c‖ = ‖q' - c‖`) with the same clockwise angle from a common reference `p` (`cw c p q = cw c p q'`) are equal. -/
theorem ucf_eq_of_cw {c p q q' : P} (hd : ‖q - c‖ = ‖q' - c‖) (h : cw c p q = cw c p q') :
    q = q' := by
  have h0 : cw c q q' = 0 := by rw [fc_cw_trans c p q q', h, sub_self, fc_tm_zero]
  have ha := fc_cw_eq_zero h0
  have hn : ‖(⟨(q - c).ofLp 0, (q - c).ofLp 1⟩ : ℂ)‖ =
      ‖(⟨(q' - c).ofLp 0, (q' - c).ofLp 1⟩ : ℂ)‖ := by
    rw [ucf_cplx_norm, ucf_cplx_norm, hd]
  have hz := Complex.ext_norm_arg hn ha
  have h0' : (q - c).ofLp 0 = (q' - c).ofLp 0 := congrArg Complex.re hz
  have h1' : (q - c).ofLp 1 = (q' - c).ofLp 1 := congrArg Complex.im hz
  have : q - c = q' - c := by
    apply WithLp.ofLp_injective
    funext i
    fin_cases i
    · exact h0'
    · exact h1'
  exact sub_left_injective this

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
