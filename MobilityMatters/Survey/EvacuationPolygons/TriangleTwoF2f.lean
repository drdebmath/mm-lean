module

public import MobilityMatters.Survey.EvacuationPolygons
public import MobilityMatters.Formalization.Claims.Evacuation.TriangleTwoF2f

@[expose] public section

/-!
# The models of `EvacuationPolygons` for the variant `TriangleTwoF2f`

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

/-- **Two face-to-face robots, equilateral triangle** [Chuangpishit2020Triangles].  Two
robots start at the centroid of the unit equilateral triangle and both have to reach an
unknown exit on its boundary; they exchange information only when they meet.  The
survey records the bounds `1 + 2/√3 ≤ T ≤ 2.3367`. -/
noncomputable def model_triangle_two_f2f : Model where
  assumptions := Claims.evacuation.assumptions_triangle_two_f2f
  World := PolyExit unitTriangle
  Algo := F2FStrategy 2 (PolyExit unitTriangle) unitTriangle PolyExit.exits
  goal alg w := alg.start = triangleCentroid ∧ TaskAll alg.γ PolyExit.exits w
  Solves alg w := alg.start = triangleCentroid ∧ GoalAll alg.γ PolyExit.exits alg.T w
  team _ := 2
  size _ := 1
  edges _ := 0
  degree _ := 0
  agents _ := 2
  colours _ := 0
  bits _ _ := 0
  time alg _ := Nat.ceil alg.T
  -- the real measure of the family is the evacuation time itself, and not its
  -- ceiling: the survey's bounds are times, and not numbers of rounds
  cost alg _ := alg.T

/-- The model of the variant "Two face-to-face robots, equilateral triangle" carries
the assumptions the survey records for that variant. -/
theorem model_triangle_two_f2f_assumptions :
    (model_triangle_two_f2f : Model).assumptions =
      Claims.evacuation.assumptions_triangle_two_f2f := rfl

/-- The model of the variant "Two face-to-face robots, equilateral triangle" is **not
vacuous**: it has strategies, and every one of them satisfies the physical constraints
of the model (the robots start at the given point, move at unit speed, stay in the
triangle, and do not react to the exit before it has been found).  The strategy that
waits at the starting point is one of them. -/
theorem model_triangle_two_f2f_nonvacuous :
    Nonempty ((model_triangle_two_f2f : Model).Algo) := by
  exact ⟨waitF2FStrategy PolyExit.exits triangleCentroid triangleCentroid_mem_unitTriangle 2⟩

/-- **The survey's claim for the variant "Two face-to-face robots, equilateral
triangle"** is exactly the statement `stmt_triangle_two_f2f_upper`: the four measures
the survey records for this variant are the "finite" ones, and the bound on the time is
stated on the model's **real** measure `cost` -- the evacuation time is a real number, and
not a number of rounds -- so the claim says that some face-to-face strategy evacuates the
unit equilateral triangle from its centroid in time at most `2.3367`. -/
theorem obligation_Chuangpishit2020Triangles_triangle_two_f2f_0_iff :
    Claims.evacuation.obligation_Chuangpishit2020Triangles_triangle_two_f2f_0
        (model_triangle_two_f2f) rfl ↔
      ∃ (A : F2FStrategy 2 (PolyExit unitTriangle) unitTriangle PolyExit.exits),
        A.start = triangleCentroid ∧ A.T ≤ 23367 / 10000 ∧
        ∀ w : PolyExit unitTriangle, GoalAll A.γ PolyExit.exits A.T w := by
  constructor
  · rintro ⟨A, _, _, _, hcost, -, hsol⟩
    have hT : A.T ≤ 23367 / 10000 := by
      have h : model_triangle_two_f2f.cost A ⟨triangleA, triangleVertex_mem_frontier.1⟩
          ≤ 23367 / 10000 := hcost _
      have h' : model_triangle_two_f2f.cost A ⟨triangleA, triangleVertex_mem_frontier.1⟩
          = A.T := rfl
      rw [h'] at h
      exact h
    refine ⟨A, (hsol ⟨triangleA, triangleVertex_mem_frontier.1⟩ trivial).1, hT,
      fun w => (hsol w trivial).2⟩
  · rintro ⟨A, hstart, hT, hgoal⟩
    refine ⟨A, ?_, ?_, ?_, ?_⟩
    · trivial
    · trivial
    · trivial
    · constructor
      · intro w
        show model_triangle_two_f2f.cost A w ≤ 23367 / 10000
        have h' : model_triangle_two_f2f.cost A w = A.T := rfl
        rw [h']
        exact hT
      · exact ⟨⟨⟨triangleA, triangleVertex_mem_frontier.1⟩, trivial⟩, fun w _ => ⟨hstart, hgoal w⟩⟩

/-- **The survey's lower bound for the variant "Two face-to-face robots, equilateral
triangle"**: every face-to-face strategy that evacuates the unit equilateral triangle
from its centroid needs time at least `1 + 2/√3` [Chuangpishit2020Triangles, Theorem
3.2].

The generated obligation is stated on the model's **real** measure `cost` -- the evacuation
time is a real number, and not a number of rounds -- and reads `RNeeds model_triangle_two_f2f
(1 + 2/√3)`: no face-to-face strategy whose evacuation time is below `1 + 2/√3` evacuates
the unit equilateral triangle.  The reading of `RNeeds` is the **supremum** one: for every
`ε > 0` there is an instance whose evacuation time is at least `1 + 2/√3 - ε`.  The
evacuation time of a strategy does not depend on the instance -- it is the time the
strategy claims -- so the two readings agree here
(`MobilityMatters.Formalization.RNeeds.of_const_cost`).  The characterisation below is in
the vocabulary of the model: the evacuation time of the strategy is at least
`1 + 2/√3`.

**Not proved here**: the converse -- that a strategy which evacuates the triangle in that
time exists -- is the adversary argument of [Chuangpishit2020Triangles, Theorem 3.2],
stated in `stmt_triangle_two_f2f_lower`. -/
theorem obligation_lb_Chuangpishit2020Triangles_triangle_two_f2f_0_iff :
    Claims.evacuation.obligation_lb_Chuangpishit2020Triangles_triangle_two_f2f_0
        (model_triangle_two_f2f) rfl ↔
      ∀ (A : F2FStrategy 2 (PolyExit unitTriangle) unitTriangle PolyExit.exits),
        A.start = triangleCentroid →
        (∀ w : PolyExit unitTriangle, GoalAll A.γ PolyExit.exits A.T w) →
        1 + 2 / Real.sqrt 3 ≤ A.T := by
  constructor
  · intro h A hstart hgoal
    have hsol : ∀ w : PolyExit unitTriangle, model_triangle_two_f2f.Solves A w :=
      fun w => ⟨hstart, hgoal w⟩
    have hε : ∀ ε > 0, 1 + 2 / Real.sqrt 3 - ε ≤ A.T := by
      intro ε hε
      obtain ⟨w, hw⟩ := h A (fun w _ => hsol w) ε hε
      have hcost : model_triangle_two_f2f.cost A w = A.T := rfl
      rw [hcost] at hw
      exact hw
    by_contra hcon
    have hlt : 1 + 2 / Real.sqrt 3 > A.T := lt_of_not_ge hcon
    have hεpos : 0 < (1 + 2 / Real.sqrt 3 - A.T) / 2 := by linarith
    have hbad := hε _ hεpos
    linarith
  · intro h alg hsol
    have hstart : alg.start = triangleCentroid :=
      (hsol ⟨triangleA, triangleVertex_mem_frontier.1⟩ trivial).1
    have hgoal : ∀ w : PolyExit unitTriangle, GoalAll alg.γ PolyExit.exits alg.T w :=
      fun w => (hsol w trivial).2
    have hT : 1 + 2 / Real.sqrt 3 ≤ alg.T := h alg hstart hgoal
    intro ε hε
    refine ⟨⟨triangleA, triangleVertex_mem_frontier.1⟩, ?_⟩
    have hcost : model_triangle_two_f2f.cost alg ⟨triangleA, triangleVertex_mem_frontier.1⟩
        = alg.T := rfl
    rw [hcost]
    linarith

end MobilityMatters.Survey.EvacuationPolygons
