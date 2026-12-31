module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.TriangleBoundary
public import MobilityMatters.Search.TriangleSides

@[expose] public section

/-!
# Domain `triangle-boundary`, every non-obtuse triangle (hub task 389)

The boundary of a non-obtuse triangle with sides `a ≥ b ≥ c`, the robots at a point of it
[Georgiou2026Triangle] (arXiv 2209.08544, Theorem 1, p. 4).  `Domain/TriangleBoundary.lean` is the
same value of the axis on the unit equilateral triangle only [Czyzowicz2015Wireless]; it is the
instance `a = b = c = 1` of this one (`ok_iff_of_unit`).

The triangle is in the canonical placement of `Search/TriangleSides.lean` (the shortest side on the
first axis, from the origin), which fixes the names of the vertices and nothing else.  The sides
are part of the shape of the instance (its `domain`), so the robots know them.

**Warning.**  The time over this domain must be a function of the triangle and the start
(`shapeStart := true`, `SearchStrategy.shapeBound`), not of the start alone (`startBound`): the
triangles with sides `1, 1, 1` and `10, 10, 1` have the same perimeter-splitting point `(1/2, 0)`
and different optimal times `3/2` and `21/2`, so with `startBound` the upper row of
[Georgiou2026Triangle] is false.  Do not use this domain with `shapeStart := false`.

| source | Lean name | status |
|---|---|---|
| the domain of [Georgiou2026Triangle] Theorem 1, p. 4 | `meaning` | DEFINED |
| the sides of an instance | `sides_spec` | PROVED |
| the unit equilateral triangle of [Czyzowicz2015Wireless] is an instance | `ok_of_triangleBoundary`, `ok_iff_of_unit` | PROVED |
| the best start of [Georgiou2026Triangle] is admitted for all sides | `ok_split_start` | PROVED |
| [Georgiou2026Triangle] Theorem 1 | - | NOT STATED here (a row of the model) |
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Domain.TriangleBoundaryGeneral

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **The boundary of a non-obtuse triangle** with sides `a ≥ b ≥ c`. -/
def meaning : Meaning where
  ok := fun w => TriangleBoundaryExit w.domain w.start w.hidden ∧ w.hidden ∈ w.exits ∧
      ∃ a b c, NonObtuseSides a b c ∧ w.domain = canonTriangle a b c
  exitOn := fun w x => x ∈ w.domain
  speedRange := fun _ _ => True
  boundaryStart := true
  shapeStart := true

/-- A triangle in the canonical placement is a non-degenerate triangle. -/
theorem canonTriangle_nondegenerate {a b c : ℝ} (h : NonObtuseSides a b c) :
    ∃ p q r, NondegenerateTriangle p q r ∧ canonTriangle a b c = convexHull ℝ {p, q, r} := by
  refine ⟨!₂[0, 0], !₂[c, 0], apex a b c, ?_, rfl⟩
  show (c - 0) * (apexY a b c - 0) - (0 - 0) * (apexX a b c - 0) ≠ 0
  rw [sub_zero, sub_zero, sub_zero, zero_mul, sub_zero]
  exact (mul_pos h.c_pos (apexY_pos h)).ne'

/-- **The robots start in the domain.** -/
theorem startIn : meaning.StartIn := fun _ h => h.1.start_mem

/-- **The unit speeds are in the range.** -/
theorem unitInRange : meaning.UnitInRange := fun _ => trivial

/-- **The sides of an admitted instance**: `triSides` reads the sides of a non-obtuse triangle, and
the domain is the triangle with those sides. -/
theorem sides_spec {w : SearchInstance} (h : meaning.ok w) :
    NonObtuseSides (triSides w.domain).1 (triSides w.domain).2.1 (triSides w.domain).2.2 ∧
      w.domain = canonTriangle (triSides w.domain).1 (triSides w.domain).2.1
        (triSides w.domain).2.2 := by
  obtain ⟨-, -, a, b, c, hs, hD⟩ := h
  rw [hD, triSides_canonTriangle hs]
  exact ⟨hs, rfl⟩

/-- **An instance on the unit equilateral triangle is an instance.** -/
theorem ok_of_triangleBoundary {w : SearchInstance} (h : TriangleBoundary.meaning.ok w) :
    meaning.ok w :=
  ⟨h.1, h.2.1, 1, 1, 1, nonObtuseSides_one, h.2.2.trans canonTriangle_one.symm⟩

/-- **The instances with the sides `1, 1, 1` are those of the unit equilateral triangle.** -/
theorem ok_iff_of_unit (w : SearchInstance) :
    TriangleBoundary.meaning.ok w ↔ meaning.ok w ∧ triSides w.domain = (1, 1, 1) := by
  constructor
  · exact fun h => ⟨ok_of_triangleBoundary h, by rw [h.2.2, triSides_unitTriangle]⟩
  · rintro ⟨h, hs⟩
    have hD := (sides_spec h).2
    rw [hs] at hD
    exact ⟨h.1, h.2.1, hD.trans canonTriangle_one⟩

/-- **The start of the optimal algorithm is admitted for all sides**, with the exit at any point of
the boundary: moving an instance to the triangle with the sides `a`, `b`, `c`. -/
theorem ok_split_start {a b c : ℝ} (h : NonObtuseSides a b c) {e : EuclideanSpace ℝ (Fin 2)}
    (he : e ∈ frontier (canonTriangle a b c)) (w : SearchInstance) :
    meaning.ok { w with
      domain := canonTriangle a b c
      start := perimeterSplitPoint a b c
      hidden := e
      exits := {e} } :=
  ⟨⟨canonTriangle_nondegenerate h, perimeterSplitPoint_mem_frontier h, he⟩,
    Finset.mem_singleton_self e, a, b, c, h, rfl⟩

#print axioms ok_iff_of_unit
#print axioms ok_split_start

end MobilityMatters.Assemble.Search.Assumptions.Family.Domain.TriangleBoundaryGeneral
