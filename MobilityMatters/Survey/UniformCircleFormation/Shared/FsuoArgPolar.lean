module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Shared: the argument of a polar point

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, §4.1 and Lemma 5.3.11 (pp. 66–68), Thm 5.4.3 (pp. 73–75) (helper) | `ucf_arg_polar` | PROVED |

Replaces the identical proofs `fsuo_arg_polar` (AsyncFiveSymUnlockedOrdLanding), `acc_arg_polar`
(AsyncManyLinkConcordance), `mslc_arg_polar` (AsyncManyLinkSymLandingCorr) and `mwo_arg_polar`
(AsyncManyLinkSymWalkerOrder), which are now thin applications of `ucf_arg_polar`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The argument of a polar point around its centre. For `hr : 0 < r`, the point `c + !₂[r * Real.cos s, r * Real.sin s]` at distance `r` from `c` and polar angle `s` has `argAt c · = toIocMod Real.two_pi_pos (-Real.pi) s`: `s` reduced modulo `2 * Real.pi` into the interval `(-Real.pi, Real.pi]`. The angle `s` is unrestricted. -/
theorem ucf_arg_polar (c : P) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    argAt c (c + !₂[r * Real.cos s, r * Real.sin s]) =
      toIocMod Real.two_pi_pos (-Real.pi) s := by
  unfold argAt
  have : (⟨(c + !₂[r * Real.cos s, r * Real.sin s] - c).ofLp 0,
      (c + !₂[r * Real.cos s, r * Real.sin s] - c).ofLp 1⟩ : ℂ) =
      (r : ℂ) * Complex.exp (s * Complex.I) := by
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re]
    · simp [Complex.exp_ofReal_mul_I_im]
  rw [this, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
