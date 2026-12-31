module

public import MobilityMatters.Survey.EvacuationPolygons
public import MobilityMatters.Formalization.Claims.Evacuation.TriangleManyF2f

@[expose] public section

/-!
# The models of `EvacuationPolygons` for the variant `TriangleManyF2f`

Moved on 13 Nov 2026 from `MobilityMatters/Survey/EvacuationPolygons.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `EvacuationPolygons.lean` (`scripts/split_claims_readers.py`).
-/

namespace MobilityMatters.Survey.EvacuationPolygons

open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Problems
open MobilityMatters.Formalization
variable {k : ℕ}

/-- **Triangle, any number of face-to-face robots** [Chuangpishit2020Triangles].  `k`
robots start at the centroid of the unit equilateral triangle and all have to reach an
unknown exit on its boundary; they exchange information only when they meet.  The
survey records the bounds `√3 ≤ T ≤ √3 + 3/k`.  The variant is the family over the
number of robots `k ≥ 1` (the axis value `robots = any`), so the model is indexed by
`k`, and the team of an instance is `k`. -/
noncomputable def model_triangle_many_f2f (k : ℕ) : Model where
  assumptions := Claims.evacuation.assumptions_triangle_many_f2f
  World := PolyExit unitTriangle
  Algo := F2FStrategy k (PolyExit unitTriangle) unitTriangle PolyExit.exits
  goal alg w := alg.start = triangleCentroid ∧ TaskAll alg.γ PolyExit.exits w
  Solves alg w := alg.start = triangleCentroid ∧ GoalAll alg.γ PolyExit.exits alg.T w
  team _ := k
  size _ := 1
  edges _ := 0
  degree _ := 0
  agents _ := k
  colours _ := 0
  bits _ _ := 0
  time alg _ := Nat.ceil alg.T
  -- the real measure of the family is the evacuation time itself, and not its
  -- ceiling: the survey's bounds are times, and not numbers of rounds
  cost alg _ := alg.T

/-- The model of the variant "Triangle, any number of face-to-face robots" carries the
assumptions the survey records for that variant. -/
theorem model_triangle_many_f2f_assumptions (k : ℕ) :
    (model_triangle_many_f2f k : Model).assumptions =
      Claims.evacuation.assumptions_triangle_many_f2f := rfl

/-- The model of the variant "Triangle, any number of face-to-face robots" is **not
vacuous**: the strategy that waits at the centroid of the triangle is one of its
strategies, for every number of robots. -/
theorem model_triangle_many_f2f_nonvacuous (k : ℕ) :
    Nonempty ((model_triangle_many_f2f k : Model).Algo) := by
  exact ⟨waitF2FStrategy PolyExit.exits triangleCentroid triangleCentroid_mem_unitTriangle k⟩

/-- **The survey's lower bound for the variant "Triangle, any number of face-to-face
robots"**: the sharp bound `√3` of [Chuangpishit2020Triangles, Theorem 3.1].

**Not proved here**: the generated obligation is now stated on the model's real measure
`cost` -- the evacuation time is a real number -- and it reads `RNeeds
(model_triangle_many_f2f k) (Real.sqrt 3)`: no face-to-face strategy whose evacuation time
is below `√3` evacuates the unit equilateral triangle.  The sharp bound is the adversary
argument of the paper, stated in `stmt_triangle_many_f2f_lower`.

What *is* proved here is the trivial lower bound: the robots have to cross the triangle,
so the evacuation time of every strategy that evacuates it is at least the distance from
the centroid to the boundary (`triangle_many_f2f_time_ge_dist`). -/
def stmt_obligation_lb_Chuangpishit2020Triangles_triangle_many_f2f_0 (k : ℕ) : Prop :=
  Claims.evacuation.obligation_lb_Chuangpishit2020Triangles_triangle_many_f2f_0
    (model_triangle_many_f2f k) rfl

/-- **The trivial lower bound for the variant "Triangle, any number of face-to-face
robots"**: the robots have to cross the triangle, so the evacuation time of every strategy
that evacuates it is at least the distance from the centroid to the vertex `(0,0)`.

This is the bound the generated obligation used to ask for, in the model's *natural*
measure, where the survey's `√3` was read as `Nat.sqrt 3 = 1`.  The generated obligation
is now stated on the real measure `cost`, where the survey's own bound `√3` is the sharp
one, and is not proved here. -/
theorem triangle_many_f2f_time_ge_dist (k : ℕ) (hk : 0 < k) :
    ∀ alg : (model_triangle_many_f2f k).Algo,
      (∀ w : (model_triangle_many_f2f k).World, (model_triangle_many_f2f k).Solves alg w) →
      ∃ w : (model_triangle_many_f2f k).World,
        dist triangleCentroid triangleA ≤ (model_triangle_many_f2f k).cost alg w := by
  intro alg hsol
  -- the instance whose exit is the vertex `(0,0)`
  set w : PolyExit unitTriangle := ⟨triangleA, triangleVertex_mem_frontier.1⟩ with hw
  have hsol' := hsol w
  have hstart : alg.start = triangleCentroid := hsol'.1
  -- some robot reaches the exit at some time `t ≤ alg.T`
  have i : Fin k := ⟨0, hk⟩
  obtain ⟨t, ht0, ht1, e, he, hreach⟩ := hsol'.2 i
  have heq : e = w := by simpa [PolyExit.exits] using he
  rw [heq] at hreach
  have hdist := reaches_exit_ge_dist (fun b j => alg.physical.1 b j)
    (fun b j => alg.physical.2.1 b j) i ht0 hreach
  -- the centroid is at a positive distance from the vertex, so the robots need time
  have hpos : 0 < dist triangleCentroid triangleA := dist_triangleCentroid_vertexA
  refine ⟨w, ?_⟩
  show dist triangleCentroid triangleA ≤ (model_triangle_many_f2f k).cost alg w
  have hcost : (model_triangle_many_f2f k).cost alg w = alg.T := rfl
  rw [hcost]
  rw [hstart] at hdist
  linarith

end MobilityMatters.Survey.EvacuationPolygons
