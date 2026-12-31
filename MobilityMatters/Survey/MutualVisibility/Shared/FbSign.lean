module

public import MobilityMatters.Plane.Robots
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Mutual visibility: the sign of a one-axis frame

Shared helper of `Fat/Bhagat2024Fat/Bridge` (`fb_r10`, `fb_sign`),
`LightsAsyncOneAxis/Poudel2021FaultTolerant/BridgeNC` (`bn_r10`, `bn_sign`) and
`.../SafetyFrame` (`sf_r10`, `sf_sign`), which each had a copy of the proof.

| source | Lean name | status |
|---|---|---|
| orthogonality of a frame with `R 0 1 = 0`, `R 1 1 = 1` | `frame_r10`, `frame_sign` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters.Plane

/-- If a frame's rotation has `R 0 1 = 0` and `R 1 1 = 1`, then `R 1 0 = 0` (orthogonality). -/
theorem frame_r10 (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) :
    F.R 1 0 = 0 := by
  have h := congrFun (congrFun F.orthogonal 0) 1
  simpa [Matrix.mul_apply, Fin.sum_univ_two, h01, h11] using h

/-- Under the same hypotheses, `R 0 0` is a sign: `1` or `-1`. -/
theorem frame_sign (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) :
    F.R 0 0 = 1 ∨ F.R 0 0 = -1 := by
  have h := congrFun (congrFun F.orthogonal 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, frame_r10 F h01 h11] at h
  have hs : F.R 0 0 ^ 2 = 1 := by nlinarith only [h]
  have hz : (F.R 0 0 - 1) * (F.R 0 0 + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp hz with h | h
  · left; linarith
  · right; linarith

end MobilityMatters.Survey.MutualVisibility.Shared
