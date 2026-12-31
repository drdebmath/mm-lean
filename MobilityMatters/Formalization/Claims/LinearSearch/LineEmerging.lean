module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_emerging` of the family `linear-search`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/LinearSearch.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace linear_search
-- The survey's problem `linear-search`: Linear search (cow path)
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section line_emerging
-- Variant "One robot on a line, target emerging at an unknown time".

/-- The variant's assumptions, as the survey records them: domain = line, emergence = emerges, faults = none, goal = search, robots = one, speeds = equal. -/
def assumptions_line_emerging : Assumptions :=
  [("domain", "line"), ("emergence", "emerges"), ("faults", "none"), ("goal", "search"), ("robots", "one"), ("speeds", "equal")]

/-- **Survey result [Georgiou2026Emerging]** (role "best"), on the variant "One robot on a line, target emerging at an unknown time", under the assumptions domain = line, emergence = emerges, faults = none, goal = search, robots = one, speeds = equal: - agents, memory -, time 9.  Introductory and current best (Theorem 1, Lemma 3 with $b = 2$): the robot turns at $(-1)^i b^i$, $i \\in \\mathbb{Z}$; fully-informed ratio at most $1 + 2b^2/(b-1)$, which is 9 at $b = 2$; the emergence-aware ratio is never larger. The robot need not revisit points on purpose: its zig-zag passes every point again on later trips. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most 9.
def obligation_Georgiou2026Emerging_line_emerging_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_emerging) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost (9))

/-- **Survey lower bound [Georgiou2026Emerging]** on the measure `time`: at least 9.  Bottleneck: unknown distance.   -/
-- The precondition: Theorem 1.
-- The precondition: the adversary takes $\\tau = 0$: the bound of the setting with the target present [BaezaYates1993Searching].
-- The precondition: holds for both ratios.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below 9.
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, 9 - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Georgiou2026Emerging_line_emerging_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_emerging) : Prop :=
  RNeeds M (9)

/-- **Survey optimality**: the measure `time` of the variant "One robot on a line, target emerging at an unknown time" is tight.  Exactly 9 under both ratios, as when the target is present. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`.
def obligation_optimal_time_line_emerging (M : Model) (hassumptions : M.assumptions = assumptions_line_emerging) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.exact (9)) ∧ RNeeds M (9)

end line_emerging

end linear_search

end Claims
