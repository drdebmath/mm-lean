module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_two_f2f_toward_distance` of the family `moving-target-search`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/MovingTargetSearch.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace moving_target_search
-- The survey's problem `moving-target-search`: Search for a moving target
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section line_two_f2f_toward_distance
-- Variant "Line, two face-to-face robots, toward, $d$ known".

/-- The variant's assumptions, as the survey records them: communication = f2f, direction = toward, domain = line, faults = none, knowledge = distance, robots = two, speeds = equal. -/
def assumptions_line_two_f2f_toward_distance : Assumptions :=
  [("communication", "f2f"), ("direction", "toward"), ("domain", "line"), ("faults", "none"), ("knowledge", "distance"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Jawhar2026Linear]** (role "best"), on the variant "Line, two face-to-face robots, toward, $d$ known", under the assumptions communication = f2f, direction = toward, domain = line, faults = none, knowledge = distance, robots = two, speeds = equal: - agents, memory -, time 3.  Introductory and best (Algorithm 9, Theorem 4.3): both walk distance $d$ to one side, then turn. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most 3.
def obligation_Jawhar2026Linear_line_two_f2f_toward_distance_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_f2f_toward_distance) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost (3))

/-- **Survey lower bound [Jawhar2026Linear]** on the measure `time`: at least 3.  Bottleneck: unknown side.   -/
-- The precondition: Theorem 4.4.
-- The precondition: a slow target placed at $-d$ after a robot visits $d$.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below 3.
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, 3 - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Jawhar2026Linear_line_two_f2f_toward_distance_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_f2f_toward_distance) : Prop :=
  RNeeds M (3)

/-- **Survey optimality**: the measure `time` of the variant "Line, two face-to-face robots, toward, $d$ known" is tight.  Exactly 3. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`.
def obligation_optimal_time_line_two_f2f_toward_distance (M : Model) (hassumptions : M.assumptions = assumptions_line_two_f2f_toward_distance) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.exact (3)) ∧ RNeeds M (3)

end line_two_f2f_toward_distance

end moving_target_search

end Claims
