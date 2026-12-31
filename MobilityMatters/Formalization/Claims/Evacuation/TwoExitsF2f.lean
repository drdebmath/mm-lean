module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `two_exits_f2f` of the family `evacuation`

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

section two_exits_f2f
-- Variant "Two robots, two exits, face-to-face".

/-- The variant's assumptions, as the survey records them: domain = disk, exits = two, faults = none, robots = two, speeds = equal. -/
def assumptions_two_exits_f2f : Assumptions :=
  [("domain", "disk"), ("exits", "two"), ("faults", "none"), ("robots", "two"), ("speeds", "equal")]

-- **Survey result [Pattanayak2018TwoExits]** (role "best"), on the variant "Two robots, two exits, face-to-face", under the assumptions domain = disk, exits = two, faults = none, robots = two, speeds = equal: - agents, memory -, time 1+\\pi/2.  Introductory and current best; optimal.
-- Not stated (hub task 231, ruling of 19 Nov 2026): no face-to-face upper bound in the source.
-- [Pattanayak2018TwoExits] (arXiv 1708.03792v1) Thms 2-3 (pp. 6-7) assert only that an agreement
-- for evacuation is achieved; the times are simulated (§5.2, Fig. 35 p. 10), and §6 p. 10 says
-- "The evacuation time for our algorithms in face-to-face communication model are not close to the
-- optimal value". The value 1 + π/2 is the proved lower bound of the model
-- (EvacuationRows/TwoExits.lean, Pattanayak2018TwoExits_two_exits_f2f_lower), not an upper bound.

/-- **Survey lower bound [Pattanayak2018TwoExits]** on the measure `time`: at least 1+\\pi/2.  Bottleneck: unknown exits.   -/
-- The precondition: two robots start at the centre.
-- The precondition: radius $R=1$; oblivious robots.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below (1 + (Real.pi / 2)).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, (1 + (Real.pi / 2)) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Pattanayak2018TwoExits_two_exits_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_exits_f2f) : Prop :=
  RNeeds M (1 + (Real.pi / 2))

-- **Survey optimality**: the measure `time` of the variant "Two robots, two exits, face-to-face" is tight.  Optimal: $(1+\\pi/2)R$.
-- Not stated (hub task 231): the source claims no optimality (§6 p. 10); the upper half is the
-- withdrawn result 0; the lower half is obligation_lb_Pattanayak2018TwoExits_two_exits_f2f_0 (stated, PROVED).

end two_exits_f2f

end evacuation

end Claims
