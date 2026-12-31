module

public import MobilityMatters.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# The five points of the unit square and the unit equilateral triangle

Moved on 13 Nov 2026, verbatim and in the same namespace (the full names are unchanged), from
`MobilityMatters/Survey/EvacuationPolygons.lean`, so that the core of the geometric-search engine
(`Assemble/Search/Core.lean`: the start offset of an instance) and the domain files `triangle` and
`square` (the start at the centroid) do not import a hand-written model.
-/

namespace MobilityMatters.Survey.EvacuationPolygons

/-- The **centre of the unit square** `[0,1]²`, the point `(1/2, 1/2)`: the robots of
the survey's square variants start there [Chuangpishit2020Triangles, Section 4]. -/
noncomputable def squareCentroid : EuclideanSpace ℝ (Fin 2) := !₂[1/2, 1/2]

/-- The **centroid of the unit equilateral triangle** with vertices `(0,0)`, `(1,0)` and
`(1/2, √3/2)`, the point `(1/2, √3/6)`: the robots of the survey's triangle variants
start there [Chuangpishit2020Triangles, Section 3]. -/
noncomputable def triangleCentroid : EuclideanSpace ℝ (Fin 2) := !₂[1/2, Real.sqrt 3 / 6]

/-- The **first vertex** of the unit equilateral triangle, `(0,0)`. -/
def triangleA : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]

/-- The **second vertex** of the unit equilateral triangle, `(1,0)`. -/
def triangleB : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

/-- The **third vertex** of the unit equilateral triangle, `(1/2, √3/2)`. -/
noncomputable def triangleC : EuclideanSpace ℝ (Fin 2) := !₂[1/2, Real.sqrt 3 / 2]

end MobilityMatters.Survey.EvacuationPolygons
