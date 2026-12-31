module

public import MobilityMatters.Plane.Robots
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Shared fact (fat robots, [Bhagat2024Fat]): vertical offset bounded by distance

Status: PROVED.  One reusable lemma replacing three identical copies
(`PhaseCertArrStep.fl_dy`, `PhaseCertLookS1Exp.ex_abs_y`, `PhaseCertLookS1Vertex.vx_abs_y`).
New helper, no survey claim.

| source | Lean name | status |
|---|---|---|
| plane geometry: `\|a 1 - b 1\| ≤ dist a b` for `a b : P` | `fl_dy` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.FlDy

open MobilityMatters.Plane

/-- The vertical coordinate difference of two points is bounded by their Euclidean distance:
`|a 1 - b 1| ≤ dist a b` for `a b : P`. -/
theorem fl_dy (a b : P) : |a 1 - b 1| ≤ dist a b := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine Real.abs_le_sqrt ?_
  simp only [Real.dist_eq, sq_abs]; nlinarith [sq_nonneg (a 0 - b 0)]

end MobilityMatters.Survey.MutualVisibility.Shared.FlDy
