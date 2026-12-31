module

public import MobilityMatters.Plane.Robots
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Mutual visibility: the top point of a unit disc

Shared helper of the fat-robot files `PivotsS1UpSight` (`us_top`), `PhaseCertS2NoEntPreWin`
(`w_us_top`) and `PhaseCertS2NoEntPreEnt` (`e_us_top`), which kept three identical proofs.

| source | Lean name | status |
|---|---|---|
| plane geometry: the top point of a unit disc lies on its boundary | `eus_top` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters.Plane

/-- The top point of a unit disc lies on its boundary. -/
theorem eus_top (x : P) (Y : ℝ) (hx : x 1 = Y) : dist (!₂[x 0, Y + 1] : P) x = 1 := by
  have h : dist (!₂[x 0, Y + 1] : P) x ^ 2 =
      ((!₂[x 0, Y + 1] : P) 0 - x 0) ^ 2 + ((!₂[x 0, Y + 1] : P) 1 - x 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have h0 : (!₂[x 0, Y + 1] : P) 0 = x 0 := by simp
  have h1 : (!₂[x 0, Y + 1] : P) 1 = Y + 1 := by simp
  rw [h0, h1, hx] at h
  have h' : dist (!₂[x 0, Y + 1] : P) x ^ 2 = 1 := by rw [h]; ring
  have hd := dist_nonneg (x := (!₂[x 0, Y + 1] : P)) (y := x)
  exact le_antisymm (by nlinarith) (by nlinarith)

end MobilityMatters.Survey.MutualVisibility.Shared
