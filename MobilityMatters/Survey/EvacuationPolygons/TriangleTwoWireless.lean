module

public import MobilityMatters.Survey.EvacuationPolygons
public import MobilityMatters.Formalization.Claims.Evacuation.TriangleTwoWireless

@[expose] public section

/-!
# The models of `EvacuationPolygons` for the variant `TriangleTwoWireless`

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

/-- **Triangle, two wireless robots starting on the boundary**
[Czyzowicz2015Wireless, Georgiou2026Triangle].  Two robots start at a point of the
boundary of the unit equilateral triangle, which the algorithm chooses, and both have
to reach an unknown exit on the boundary; the news of the exit travels instantly.  The
survey records the time `(a+b+c)/2`, which is `3/2` for the unit equilateral triangle,
and that it is tight when the algorithm chooses the start. -/
noncomputable def model_triangle_two_wireless : Model where
  assumptions := Claims.evacuation.assumptions_triangle_two_wireless
  World := PolyExit unitTriangle
  Algo := UnitStrategy 2 (PolyExit unitTriangle) unitTriangle PolyExit.exits
  goal alg w := alg.start ∈ frontier unitTriangle ∧ TaskAll alg.γ PolyExit.exits w
  Solves alg w := alg.start ∈ frontier unitTriangle ∧ GoalAll alg.γ PolyExit.exits alg.T w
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

/-- The model of the variant "Triangle, two wireless robots starting on the boundary"
carries the assumptions the survey records for that variant. -/
theorem model_triangle_two_wireless_assumptions :
    (model_triangle_two_wireless : Model).assumptions =
      Claims.evacuation.assumptions_triangle_two_wireless := rfl

/-- **The survey's claim for the variant "Triangle, two wireless robots starting on the
boundary"** [Czyzowicz2015Wireless], as generated before 11 Nov 2026 (the time unconstrained;
the generated row now reads `y + 3/2`), is exactly the statement
`stmt_triangle_two_wireless_upper`: the four measures the survey records for this
variant are all "finite". -/
theorem obligation_Czyzowicz2015Wireless_triangle_two_wireless_0_iff :
    MobilityMatters.Formalization.Claim (model_triangle_two_wireless) Bound.finite Bound.finite
        Bound.finite Bound.finite ↔
      ∃ (A : UnitStrategy 2 (PolyExit unitTriangle) unitTriangle PolyExit.exits),
        A.start ∈ frontier unitTriangle ∧
        ∀ w : PolyExit unitTriangle, GoalAll A.γ PolyExit.exits A.T w := by
  constructor
  · rintro ⟨A, _, _, _, _, -, hsol⟩
    refine ⟨A, (hsol ⟨triangleA, triangleVertex_mem_frontier.1⟩ trivial).1, fun w => (hsol w trivial).2⟩
  · rintro ⟨A, hstart, hgoal⟩
    refine ⟨A, ?_, ?_, ?_, ?_⟩
    · trivial
    · trivial
    · trivial
    · constructor
      · trivial
      · exact ⟨⟨⟨triangleA, triangleVertex_mem_frontier.1⟩, trivial⟩, fun w _ => ⟨hstart, hgoal w⟩⟩

/-- **The survey's best claim for the variant "Triangle, two wireless robots starting on
the boundary"** [Georgiou2026Triangle], as generated before 11 Nov 2026, is the same statement as the introductory one:
the measures the survey records for it are all "finite". -/
theorem obligation_Georgiou2026Triangle_triangle_two_wireless_1_iff :
    MobilityMatters.Formalization.Claim (model_triangle_two_wireless) Bound.finite Bound.finite
        Bound.finite Bound.finite ↔
      ∃ (A : UnitStrategy 2 (PolyExit unitTriangle) unitTriangle PolyExit.exits),
        A.start ∈ frontier unitTriangle ∧
        ∀ w : PolyExit unitTriangle, GoalAll A.γ PolyExit.exits A.T w := by
  constructor
  · rintro ⟨A, _, _, _, _, -, hsol⟩
    refine ⟨A, (hsol ⟨triangleA, triangleVertex_mem_frontier.1⟩ trivial).1, fun w => (hsol w trivial).2⟩
  · rintro ⟨A, hstart, hgoal⟩
    refine ⟨A, ?_, ?_, ?_, ?_⟩
    · trivial
    · trivial
    · trivial
    · constructor
      · trivial
      · exact ⟨⟨⟨triangleA, triangleVertex_mem_frontier.1⟩, trivial⟩, fun w _ => ⟨hstart, hgoal w⟩⟩

end MobilityMatters.Survey.EvacuationPolygons
