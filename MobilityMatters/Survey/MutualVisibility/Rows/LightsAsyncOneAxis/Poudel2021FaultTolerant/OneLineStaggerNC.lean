module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant], f = 0)

| source | Lean name | status |
|---|---|---|
| Lemma 5.3, staggered movers (coordinate argument) | `no_between_staggered` | PROVED (real-arithmetic step of the argument; slope identity plus step bounds) |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.OneLineStaggerNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models

/-- Step bounds exclude collinearity when the highest mover saw the lowest one still at its start. -/
theorem no_between_staggered {Ax Ay Bx By Cx Cy pA pB pC H θ : ℝ}
    (hAp : Ax ≤ pA) (hAB : pA < pB) (hBC : pB < pC) (hpC : pC ≤ Cx)
    (hBx : Bx - pB ≤ H - By) (hAy : 8 * (H - Ay) ≤ pB - pA)
    (hBy : 8 * (H - By) ≤ H - Cy) (hACy : Ay < Cy) (hCBy : Cy < By) (hBH : By < H)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hx : Cx = (1 - θ) * Ax + θ * Bx) (hy : Cy = (1 - θ) * Ay + θ * By) : False := by
  have hid : (Cx - Ax) * (By - Cy) = (Bx - Cx) * (Cy - Ay) := by
    rw [hx, hy]; ring
  have hu : 8 * (H - Ay) < Cx - Ax := by linarith
  have hv : 7 * (H - By) ≤ By - Cy := by linarith
  have hw : Bx - Cx < H - By := by linarith
  have hz : Cy - Ay < H - Ay := by linarith
  have hz0 : 0 < Cy - Ay := by linarith
  have hHA : 0 < H - Ay := by linarith
  have hHB : 0 < H - By := by linarith
  have hv0 : 0 < By - Cy := by linarith
  have h1 : 8 * (H - Ay) * (By - Cy) < (Cx - Ax) * (By - Cy) :=
    mul_lt_mul_of_pos_right hu hv0
  have h2 : 8 * (H - Ay) * (7 * (H - By)) ≤ 8 * (H - Ay) * (By - Cy) :=
    mul_le_mul_of_nonneg_left hv (by linarith)
  have h3 : (Bx - Cx) * (Cy - Ay) < (H - By) * (Cy - Ay) :=
    mul_lt_mul_of_pos_right hw hz0
  have h4 : (H - By) * (Cy - Ay) < (H - By) * (H - Ay) :=
    mul_lt_mul_of_pos_left hz hHB
  have h5 : 0 < (H - By) * (H - Ay) := mul_pos hHB hHA
  nlinarith

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.OneLineStaggerNC
