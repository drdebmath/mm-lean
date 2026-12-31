module

public import MobilityMatters.Search.Domains
public import MobilityMatters.Search.PolygonPoints
public import MobilityMatters.Search.TriangleHalfPlanes
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# The boundary of the unit triangle is its three sides

Moved verbatim from `EvacuationRows/Polygons.lean` (hub task #4644); namespace unchanged.
-/

namespace MobilityMatters.Survey.EvacuationRows.Polygons

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationPolygons

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The unit triangle (convex hull of the three vertices `triangleA`, `triangleB` and `triangleC`) is closed.

Hypotheses: none.

Downstream use: a proof of `TriangleExit` (`e ∈ frontier unitTriangle`) is used to conclude that the
exit point lies inside the triangle (`isClosed_unitTriangle.frontier_subset`), the starting point for
any exit-location argument about the unit triangle. -/
theorem isClosed_unitTriangle : IsClosed unitTriangle := by
  unfold unitTriangle
  exact ((Set.toFinite _).isCompact_convexHull ℝ).isClosed

/-- Any point `p : E` (a `Fin 2` coordinate pair, i.e. a plane point) is literally `!₂[p 0, p 1]`.

Hypotheses: none (only `p : E`).

Downstream use: rewrite rule turning a point into the literal `!₂[p 0, p 1]`, used in the
`segment` membership goals of `triangle_frontier_edges` so that `ext i; fin_cases i` can close them. -/
theorem pt_eta (p : E) : p = !₂[p 0, p 1] := by
  ext i; fin_cases i <;> rfl

/-- The frontier (boundary) of the unit triangle is contained in the union of its three sides.

Hypotheses: `hx : x ∈ frontier unitTriangle` (the point lies on the boundary).

Conclusion: `x` lies on at least one of the three sides `segment ℝ triangleA triangleB`,
`segment ℝ triangleB triangleC` or `segment ℝ triangleC triangleA`.

Downstream use: case split for exit points — given `TriangleExit` for a point, this says the
boundary point must lie on one of the three edges, which is what makes the exit-side argument
possible. The proof uses `isClosed_unitTriangle`, the half-plane bounds (`unitTriangle_subset_above`,
`unitTriangle_subset_left`, `unitTriangle_subset_right`) and an interior/frontier contradiction. -/
theorem triangle_frontier_edges {x : E} (hx : x ∈ frontier unitTriangle) :
    x ∈ segment ℝ triangleA triangleB ∨ x ∈ segment ℝ triangleB triangleC ∨
      x ∈ segment ℝ triangleC triangleA := by
  have hmem : x ∈ unitTriangle := isClosed_unitTriangle.frontier_subset hx
  have ha := unitTriangle_subset_above x hmem
  have hb := unitTriangle_subset_left x hmem
  have hc := unitTriangle_subset_right x hmem
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hnot : ¬ (0 < x 1 ∧ x 1 < Real.sqrt 3 * x 0 ∧ x 1 < Real.sqrt 3 * (1 - x 0)) := by
    rintro ⟨h1, h2, h4⟩
    let U : Set E := {p | 0 < p 1 ∧ p 1 < Real.sqrt 3 * p 0 ∧ p 1 < Real.sqrt 3 * (1 - p 0)}
    have hU : IsOpen U := by
      have c0 : Continuous fun p : E => p 0 := by fun_prop
      have c1 : Continuous fun p : E => p 1 := by fun_prop
      refine (isOpen_lt continuous_const c1).inter ((isOpen_lt c1 (continuous_const.mul c0)).inter
        (isOpen_lt c1 (continuous_const.mul (continuous_const.sub c0))))
    have hsub : U ⊆ unitTriangle := fun p hp =>
      mem_unitTriangle_of_halfplanes hp.1.le hp.2.1.le hp.2.2.le
    have hint : x ∈ interior unitTriangle :=
      interior_maximal hsub hU ⟨h1, h2, h4⟩
    exact hx.2 hint
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap, segment_eq_image_lineMap]
  by_cases h1 : x 1 = 0
  · left
    refine ⟨x 0, ⟨?_, ?_⟩, ?_⟩
    · nlinarith
    · nlinarith
    · rw [pt_eta x]; ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module, triangleA, triangleB, h1]
  by_cases h2 : x 1 = Real.sqrt 3 * x 0
  · right; right
    refine ⟨1 - 2 * x 0, ⟨?_, ?_⟩, ?_⟩
    · nlinarith
    · nlinarith
    · rw [pt_eta x]; ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module, triangleA, triangleC, h2] <;> ring
  have h4 : x 1 = Real.sqrt 3 * (1 - x 0) := by
    by_contra h4
    exact hnot ⟨lt_of_le_of_ne ha (Ne.symm h1), lt_of_le_of_ne hb h2, lt_of_le_of_ne hc h4⟩
  right; left
  refine ⟨2 * (1 - x 0), ⟨?_, ?_⟩, ?_⟩
  · nlinarith
  · nlinarith
  · rw [pt_eta x]; ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module, triangleB, triangleC, h4] <;> ring

end MobilityMatters.Survey.EvacuationRows.Polygons
