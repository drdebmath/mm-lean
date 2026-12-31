module

public import MobilityMatters.Survey.Evacuation.Models.TriangleTwoF2f
public import MobilityMatters.Formalization.Framework.Real
public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.Evacuation.Lemmas.F2fPlan

@[expose] public section

/-!
# Two face-to-face robots in the equilateral triangle: pursuit and return

Hub task #439 (row `obligation_Chuangpishit2020Triangles_triangle_two_f2f_0`), subtask #633: the
generic protocol. [Chuangpishit2020Triangles] §3.2.2, PDF pp. 12-15 (Equal-Travel with Detours:
the finder intercepts the other robot, then both go to the exit).

Since hub task #650 the protocol itself is the generic one of `Lemmas/F2fPlan.lean` (it serves the
triangle and the square, and the disk instance #579): `TrianglePlan` is its `Plan` at the unit
triangle, its exit predicate and the centroid, and `upper_of_triangle_plan` is its
pursuit-and-return theorem `F2fPlan.pursuit_and_return` at `Models.parts_triangle_two_f2f`,
assembled into the row's `RClaim`. The only triangle-specific data are the convexity of the
triangle, `TriangleExit p → p ∈ unitTriangle`, the domain condition of the parts and the witness
instance.

| Source | Lean name | Status |
|---|---|---|
| [Chuangpishit2020Triangles] §3.2.2, Equal-Travel with Detours | `F2fPlan.pursuit_and_return` at the triangle (`upper_of_triangle_plan`) | PROVED (lemma module: states no row) |
-/

namespace MobilityMatters.Survey.Evacuation.TriangleTwoF2f

open MobilityMatters.Formalization MobilityMatters.Search
open MobilityMatters.Survey.Evacuation.Lemmas.F2fPlan

/-- A point of the Euclidean plane `ℝ²`, the ambient space of the unit equilateral triangle. -/
abbrev TriPoint := EuclideanSpace ℝ (Fin 2)

/-- A **meeting plan** for two face-to-face robots in the unit equilateral triangle, from its
centroid, with the absolute deadline `T` (the triangle instance of `F2fPlan.Plan`):
exit-independent unit-speed baselines inside the triangle, and for every exit `p` of the boundary
a robot `i` at `p` at the time `s` and a time `m` at which the other robot `j`, still on its
baseline, can be reached from `p` (`dist ≤ m - s`) early enough that both walk back to `p` by
`T`. -/
abbrev TrianglePlan (T : ℝ) :=
  Plan unitTriangle TriangleExit MobilityMatters.Survey.EvacuationPolygons.triangleCentroid T

/-- The unit triangle is closed, so its boundary is inside it. -/
theorem unitTriangle_closed : IsClosed unitTriangle := by
  unfold unitTriangle
  exact ((Set.toFinite _).isCompact_convexHull ℝ).isClosed

/-- The instance with the exit at the vertex `A`. -/
noncomputable def planInstance : Assemble.Search.SearchInstance :=
  { Assemble.Search.Compose.instanceOf .triangle .one 2 with
    start := EvacuationPolygons.triangleCentroid, hidden := EvacuationPolygons.triangleA,
    exits := {EvacuationPolygons.triangleA} }

/-- The witness world of `model_triangle_two_f2f`: `planInstance` (start at the centroid, hidden point and single exit at the vertex `A`) packaged with the proof that it satisfies the model's world conditions (two robots, the exit is on the triangle's frontier, exactly one exit, and no faulty robots). It shows the claim of `upper_of_triangle_plan` is not vacuous. -/
noncomputable def planWorld : Models.model_triangle_two_f2f.World :=
  ⟨planInstance, by
    refine ⟨rfl, ?_, ⟨EvacuationPolygons.triangleVertex_mem_frontier.1, rfl,
      Finset.mem_singleton_self _, rfl⟩, by decide, by decide, ?_, trivial, fun h => nomatch h⟩
    · show ({EvacuationPolygons.triangleA} : Finset TriPoint).card = 1; simp
    · show (∅ : Finset ℕ).card ≤ _; simp⟩

/-- **The pursuit protocol.** The robots follow their baselines; the robot `i` of `pickup p`, at
`p` at the time `s`, walks to the point `base j m`, waits there until `m` (face-to-face meeting),
and both walk back to `p`. The strategy is admissible in `model_triangle_two_f2f` and meets the
deadline `T` on every instance (the generic theorem `F2fPlan.pursuit_and_return`). -/
theorem upper_of_triangle_plan {T : ℝ} (plan : TrianglePlan T) :
    RClaim Models.model_triangle_two_f2f Bound.finite Bound.finite Bound.finite (RBound.atMost T) := by
  obtain ⟨hadm, hgoal⟩ := pursuit_and_return (D := unitTriangle) (Exit := TriangleExit)
    (s₀ := EvacuationPolygons.triangleCentroid) EvacuationPolygons.convex_unitTriangle
    (fun hp => unitTriangle_closed.frontier_subset hp) plan
    (P := Models.parts_triangle_two_f2f) (fun w hw => hw.2.2.1)
    rfl rfl rfl (show 2 = 2 from rfl) rfl
    Assemble.Search.Assumptions.Model.Algorithm.Deterministic.admitsCoinFree
  let A : Models.model_triangle_two_f2f.Algo := ⟨planStrategy plan, hadm⟩
  refine ⟨A, trivial, trivial, trivial, fun w => ?_, ⟨planWorld, rfl⟩, fun w _ => ?_⟩
  · change (planStrategy plan).dist.expect (fun _ => T) ≤ T
    rw [Assemble.Search.SearchDistribution.expect_const]
  · exact hgoal w.1 w.2

end MobilityMatters.Survey.Evacuation.TriangleTwoF2f
