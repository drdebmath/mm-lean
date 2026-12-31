module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `square_many_wireless` of the family `evacuation`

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

section square_many_wireless
-- Variant "Square, any number of wireless robots at the centre".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = square, faults = none, speeds = equal. -/
def assumptions_square_many_wireless : Assumptions :=
  [("communication", "wireless"), ("domain", "square"), ("faults", "none"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2015Wireless]** (role "best"), on the variant "Square, any number of wireless robots at the centre", under the assumptions communication = wireless, domain = square, faults = none, speeds = equal: - agents, memory -, time 3\\sqrt2/2+4/k.  Introductory and current best (Theorem 9): the robots split the boundary into $k$ pieces of length $4/k$ and the finder calls the others. -/
-- Reviewed A4 parameter: for every prescribed team k in the stated range, choose one exact-k
-- algorithm before quantifying over admitted worlds. The bound is on real cost,
-- not the natural time ceiling or a bound depending on the world's team.
-- The variant's lower bound is a separate obligation, not part of this upper one.
def obligation_Czyzowicz2015Wireless_square_many_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_square_many_wireless) : Prop :=
  ∀ k : ℕ, 2 ≤ k → RClaim M (Bound.exact k) Bound.finite Bound.finite (RBound.atMost (3 * Real.sqrt 2 / 2 + 4 / (k : ℝ)))

/-- **Survey lower bound [Czyzowicz2015Wireless]** on the measure `time`: at least 3\\sqrt2/2.  Bottleneck: unknown exit.   -/
-- The precondition: Theorem 9.
-- The precondition: every $k$.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below ((3 * Real.sqrt (2)) / 2).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, ((3 * Real.sqrt (2)) / 2) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Czyzowicz2015Wireless_square_many_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_square_many_wireless) : Prop :=
  RNeeds M ((3 * Real.sqrt (2)) / 2)

-- **Survey optimality**: the measure `time` of the variant "Square, any number of wireless robots at the centre" is near.  The gap $4/k$ vanishes as $k$ grows.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: The optimal evacuation time of $k$ wireless robots from the centre of the square for fixed $k$.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end square_many_wireless

end evacuation

end Claims
