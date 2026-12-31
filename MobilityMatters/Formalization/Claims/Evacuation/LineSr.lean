module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_sr` of the family `evacuation`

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

section line_sr
-- Variant "Line, a sender and a receiver".

/-- The variant's assumptions, as the survey records them: communication = sr, domain = line, faults = none, robots = two, speeds = equal. -/
def assumptions_line_sr : Assumptions :=
  [("communication", "sr"), ("domain", "line"), ("faults", "none"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2021GroupEvacuation]** (role "best"), on the variant "Line, a sender and a receiver", under the assumptions communication = sr, domain = line, faults = none, robots = two, speeds = equal: - agents, memory -, time 3+2\\sqrt2.  Introductory and current best (Theorem 1). -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most (3 + (2 * Real.sqrt (2))).
def obligation_Czyzowicz2021GroupEvacuation_line_sr_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_sr) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost (3 + (2 * Real.sqrt (2))))

/-- **Survey lower bound [Czyzowicz2021GroupEvacuation]** on the measure `time`: at least 3+2\\sqrt2.  Bottleneck: one-way communication.   -/
-- The precondition: Theorem 10.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below (3 + (2 * Real.sqrt (2))).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, (3 + (2 * Real.sqrt (2))) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Czyzowicz2021GroupEvacuation_line_sr_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_sr) : Prop :=
  RNeeds M (3 + (2 * Real.sqrt (2)))

/-- **Survey optimality**: the measure `time` of the variant "Line, a sender and a receiver" is tight.  Exactly $3+2\\sqrt2$. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`.
def obligation_optimal_time_line_sr (M : Model) (hassumptions : M.assumptions = assumptions_line_sr) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.exact (3 + (2 * Real.sqrt (2)))) ∧ RNeeds M (3 + (2 * Real.sqrt (2)))

-- **Open question of the survey**: Close the gaps for one sender and many receivers ($2+\\sqrt5$ against $5$) and for many senders and one receiver ($3$ against about $5.681$) [Czyzowicz2021GroupEvacuation].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end line_sr

end evacuation

end Claims
