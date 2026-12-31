module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `triangle_two_f2f` of the family `evacuation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Evacuation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace evacuation
-- The survey's problem `evacuation`: Evacuation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section triangle_two_f2f
-- Variant "Two face-to-face robots, equilateral triangle".

/-- The variant's assumptions, as the survey records them: domain = triangle, faults = none, robots = two, speeds = equal. -/
def assumptions_triangle_two_f2f : Assumptions :=
  [("domain", "triangle"), ("faults", "none"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Chuangpishit2020Triangles]** (role "best"), on the variant "Two face-to-face robots, equilateral triangle", under the assumptions domain = triangle, faults = none, robots = two, speeds = equal: - agents, memory -, time 2.3367.  For $k$ robots: $\\sqrt3+3/k$ against $\\sqrt3$. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((23367 : ℝ) / 10000).
def obligation_Chuangpishit2020Triangles_triangle_two_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangle_two_f2f) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((23367 : ℝ) / 10000))

/-- **Survey lower bound [Chuangpishit2020Triangles]** on the measure `time`: at least 1+2/\\sqrt3.  Bottleneck: unknown exit.   -/
-- The precondition: two robots, face-to-face, start at the centroid.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below (1 + (2 / Real.sqrt (3))).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, (1 + (2 / Real.sqrt (3))) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Chuangpishit2020Triangles_triangle_two_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangle_two_f2f) : Prop :=
  RNeeds M (1 + (2 / Real.sqrt (3)))

-- **Survey optimality**: the measure `time` of the variant "Two face-to-face robots, equilateral triangle" is gap.  Constant gap.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

end triangle_two_f2f

end evacuation

end Claims
