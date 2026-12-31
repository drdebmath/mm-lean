module

public import MobilityMatters.Formalization.Framework.RealStrict

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_two_sr` of the family `evacuation`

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

section disk_two_sr
-- Variant "Two robots with asymmetric communication, disk".

/-- The variant's assumptions, as the survey records them: communication = sr, domain = disk, faults = none, robots = two, speeds = equal. -/
def assumptions_disk_two_sr : Assumptions :=
  [("communication", "sr"), ("domain", "disk"), ("faults", "none"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Georgiou2022Asymmetric]** (role "best"), on the variant "Two robots with asymmetric communication, disk", under the assumptions communication = sr, domain = disk, faults = none, robots = two, speeds = equal: - agents, memory -, time \\pi+2.  Introductory and current best. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most (Real.pi + 2).
def obligation_Georgiou2022Asymmetric_disk_two_sr_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_sr) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost (Real.pi + 2))

/-- **Survey lower bound [Georgiou2022Asymmetric]** on the measure `time`: at least > 1+2\\pi/3+\\sqrt3.  Bottleneck: one-way communication.   -/
-- The precondition: strictly above the wireless optimum; no explicit value.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below ((1 + ((2 * Real.pi) / 3)) + Real.sqrt (3)).
-- The bound is **strict per algorithm** (`RNeeds.strict`, reviewed table
-- `STRICT_LOWER`, [Georgiou2022Asymmetric] Theorem 12, p. 12: strictly bigger than 1 + 2π/3 + √3): every such algorithm has an
-- admitted instance whose measure is strictly above ((1 + ((2 * Real.pi) / 3)) + Real.sqrt (3)).
def obligation_lb_Georgiou2022Asymmetric_disk_two_sr_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_sr) : Prop :=
  RNeeds.strict M ((1 + ((2 * Real.pi) / 3)) + Real.sqrt (3))

-- **Survey optimality**: the measure `time` of the variant "Two robots with asymmetric communication, disk" is gap.  No explicit lower bound.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Give an explicit lower bound above $\\approx 4.826$ for sender/receiver evacuation.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end disk_two_sr

end evacuation

end Claims
