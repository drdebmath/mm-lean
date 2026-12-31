module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `triangle_many_f2f` of the family `evacuation`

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

section triangle_many_f2f
-- Variant "Triangle, any number of face-to-face robots".

/-- The variant's assumptions, as the survey records them: domain = triangle, faults = none, speeds = equal. -/
def assumptions_triangle_many_f2f : Assumptions :=
  [("domain", "triangle"), ("faults", "none"), ("speeds", "equal")]

/-- **Survey result [Chuangpishit2020Triangles]** (role "best"), on the variant "Triangle, any number of face-to-face robots", under the assumptions domain = triangle, faults = none, speeds = equal: - agents, memory -, time \\sqrt3+3/k.  Introductory and current best (Observation 3.2); for $k = 3, 4, 5, 6$ about $2.089$, $1.982$, $1.876$, $1.826$. -/
-- Reviewed A4 parameter: for every prescribed team k in the stated range, choose one exact-k
-- algorithm before quantifying over admitted worlds. The bound is on real cost,
-- not the natural time ceiling or a bound depending on the world's team.
-- The variant's lower bound is a separate obligation, not part of this upper one.
def obligation_Chuangpishit2020Triangles_triangle_many_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangle_many_f2f) : Prop :=
  ∀ k : ℕ, 2 ≤ k → RClaim M (Bound.exact k) Bound.finite Bound.finite (RBound.atMost (Real.sqrt 3 + 3 / (k : ℝ)))

/-- **Survey lower bound [Chuangpishit2020Triangles]** on the measure `time`: at least \\sqrt3.  Bottleneck: unknown exit.   -/
-- The precondition: Theorem 3.1.
-- The precondition: every $k$.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below Real.sqrt (3).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, Real.sqrt (3) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Chuangpishit2020Triangles_triangle_many_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangle_many_f2f) : Prop :=
  RNeeds M (Real.sqrt (3))

-- **Survey optimality**: the measure `time` of the variant "Triangle, any number of face-to-face robots" is near.  The gap $3/k$ vanishes as $k$ grows.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

end triangle_many_f2f

end evacuation

end Claims
