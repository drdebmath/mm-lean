module

public import MobilityMatters.Survey.EvacuationPolygons
public import MobilityMatters.Formalization.Claims.Evacuation.SquareTwoF2f

@[expose] public section

/-!
# The models of `EvacuationPolygons` for the variant `SquareTwoF2f`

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

/-- **Two face-to-face robots, square** [Chuangpishit2020Triangles].  Two robots start
at the centre of the unit square and both have to reach an unknown exit on its
boundary; they exchange information only when they meet.  The survey records the bounds
`3.118 ≤ T ≤ 3.4645`. -/
noncomputable def model_square_two_f2f : Model where
  assumptions := Claims.evacuation.assumptions_square_two_f2f
  World := PolyExit unitSquare
  Algo := F2FStrategy 2 (PolyExit unitSquare) unitSquare PolyExit.exits
  goal alg w := alg.start = squareCentroid ∧ TaskAll alg.γ PolyExit.exits w
  Solves alg w := alg.start = squareCentroid ∧ GoalAll alg.γ PolyExit.exits alg.T w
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

/-- The model of the variant "Two face-to-face robots, square" carries the assumptions
the survey records for that variant. -/
theorem model_square_two_f2f_assumptions :
    (model_square_two_f2f : Model).assumptions =
      Claims.evacuation.assumptions_square_two_f2f := rfl

/-- The model of the variant "Two face-to-face robots, square" is **not vacuous**:
the strategy that waits at the centre of the square is one of its strategies. -/
theorem model_square_two_f2f_nonvacuous :
    Nonempty ((model_square_two_f2f : Model).Algo) := by
  exact ⟨waitF2FStrategy PolyExit.exits squareCentroid squareCentroid_mem_unitSquare 2⟩

/-- **The survey's claim for the variant "Two face-to-face robots, square"** is exactly
the statement `stmt_square_two_f2f_upper`. -/
theorem obligation_Chuangpishit2020Triangles_square_two_f2f_0_iff :
    Claims.evacuation.obligation_Chuangpishit2020Triangles_square_two_f2f_0
        (model_square_two_f2f) rfl ↔
      ∃ (A : F2FStrategy 2 (PolyExit unitSquare) unitSquare PolyExit.exits),
        A.start = squareCentroid ∧ A.T ≤ 34645 / 10000 ∧
        ∀ w : PolyExit unitSquare, GoalAll A.γ PolyExit.exits A.T w := by
  constructor
  · rintro ⟨A, _, _, _, hcost, -, hsol⟩
    have hT : A.T ≤ 34645 / 10000 := by
      have h : model_square_two_f2f.cost A ⟨!₂[0, 0], squareExit_mem_frontier squareCorner_exit⟩
          ≤ 34645 / 10000 := hcost _
      have h' : model_square_two_f2f.cost A ⟨!₂[0, 0], squareExit_mem_frontier squareCorner_exit⟩
          = A.T := rfl
      rw [h'] at h
      exact h
    refine ⟨A, (hsol ⟨!₂[0, 0], squareExit_mem_frontier squareCorner_exit⟩ trivial).1, hT,
      fun w => (hsol w trivial).2⟩
  · rintro ⟨A, hstart, hT, hgoal⟩
    refine ⟨A, ?_, ?_, ?_, ?_⟩
    · trivial
    · trivial
    · trivial
    · constructor
      · intro w
        show model_square_two_f2f.cost A w ≤ 34645 / 10000
        have h' : model_square_two_f2f.cost A w = A.T := rfl
        rw [h']
        exact hT
      · exact ⟨⟨⟨!₂[0, 0], squareExit_mem_frontier squareCorner_exit⟩, trivial⟩, fun w _ => ⟨hstart, hgoal w⟩⟩

end MobilityMatters.Survey.EvacuationPolygons
