module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `two_exits_wireless` of the family `evacuation`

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

section two_exits_wireless
-- Variant "Two robots, two exits, wireless".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = disk, exits = two, faults = none, robots = two, speeds = equal. -/
def assumptions_two_exits_wireless : Assumptions :=
  [("communication", "wireless"), ("domain", "disk"), ("exits", "two"), ("faults", "none"), ("robots", "two"), ("speeds", "equal")]

-- **Survey result [Pattanayak2018TwoExits]** (role "best"), on the variant "Two robots, two exits, wireless", under the assumptions communication = wireless, domain = disk, exits = two, faults = none, robots = two, speeds = equal: - agents, memory -, time 1+\\pi/3.  Introductory and current best.
-- Not stated (hub task 231): no wireless upper-bound theorem in [Pattanayak2018TwoExits] (Alg. 1,
-- §3 pp. 2-5, is a case analysis with simulated times, Fig. 32 p. 9); 1 + π/3 < 1 + π/2, the lower
-- bound proved in the model, so the value is refuted (remark
-- EvacuationRows/TwoExits.lean `two_exits_wireless_upper_false`).

/-- **Survey lower bound [Pattanayak2018TwoExits]** on the measure `time`: at least 2.  Bottleneck: unknown exits.   -/
-- The precondition: two robots start at the centre.
-- The precondition: radius $R=1$.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below 2.
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, 2 - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Pattanayak2018TwoExits_two_exits_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_exits_wireless) : Prop :=
  RNeeds M (2)

-- **Survey optimality**: the measure `time` of the variant "Two robots, two exits, wireless" is gap.  $(1+\\pi/3)R$ versus $2R$: a constant gap.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the gap between $2R$ and $(1+\\pi/3)R$ for two wireless robots and two exits [Pattanayak2018TwoExits].
-- The question names a measure, but asks for a bound and not for the
-- existence of an algorithm, so it is recorded as text only.

end two_exits_wireless

end evacuation

end Claims
