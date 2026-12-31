module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_two_f2f` of the family `evacuation`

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

section disk_two_f2f
-- Variant "Two face-to-face robots, disk".

/-- The variant's assumptions, as the survey records them: domain = disk, faults = none, robots = two, speeds = equal. -/
def assumptions_disk_two_f2f : Assumptions :=
  [("domain", "disk"), ("faults", "none"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2014Evacuating]** (role "introductory"), on the variant "Two face-to-face robots, disk", under the assumptions domain = disk, faults = none, robots = two, speeds = equal: - agents, memory -, time \\approx 5.74. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((575 : ℝ) / 100).
-- The survey writes the bound as an approximation (`\\approx 5.74`), so the value is
-- rounded **up** at the last digit -- the direction that keeps the claim
-- true of the paper's own value; the survey's value is in the text above.
def obligation_Czyzowicz2014Evacuating_disk_two_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_f2f) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((575 : ℝ) / 100))

/-- **Survey result [Czyzowicz2020FaceToFace]** (role "other"), on the variant "Two face-to-face robots, disk", under the assumptions domain = disk, faults = none, robots = two, speeds = equal: - agents, memory -, time \\approx 5.628. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((5629 : ℝ) / 1000).
-- The survey writes the bound as an approximation (`\\approx 5.628`), so the value is
-- rounded **up** at the last digit -- the direction that keeps the claim
-- true of the paper's own value; the survey's value is in the text above.
def obligation_Czyzowicz2020FaceToFace_disk_two_f2f_1 (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_f2f) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((5629 : ℝ) / 1000))

/-- **Survey result [Brandt2017Collaboration]** (role "other"), on the variant "Two face-to-face robots, disk", under the assumptions domain = disk, faults = none, robots = two, speeds = equal: - agents, memory -, time \\approx 5.625.  Forced meetings exchange no useful information; simpler algorithm. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((5626 : ℝ) / 1000).
-- The survey writes the bound as an approximation (`\\approx 5.625`), so the value is
-- rounded **up** at the last digit -- the direction that keeps the claim
-- true of the paper's own value; the survey's value is in the text above.
def obligation_Brandt2017Collaboration_disk_two_f2f_2 (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_f2f) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((5626 : ℝ) / 1000))

/-- **Survey result [Disser2019Second]** (role "best"), on the variant "Two face-to-face robots, disk", under the assumptions domain = disk, faults = none, robots = two, speeds = equal: - agents, memory -, time \\approx 5.6234.  A second detour through the interior. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((56235 : ℝ) / 10000).
-- The survey writes the bound as an approximation (`\\approx 5.6234`), so the value is
-- rounded **up** at the last digit -- the direction that keeps the claim
-- true of the paper's own value; the survey's value is in the text above.
def obligation_Disser2019Second_disk_two_f2f_3 (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_f2f) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((56235 : ℝ) / 10000))

/-- **Survey lower bound [Czyzowicz2020FaceToFace]** on the measure `time`: at least 3+\\pi/6+\\sqrt{3}.  Bottleneck: unknown exit.   -/
-- The precondition: face-to-face.
-- The precondition: improves $3+\\pi/4+\\sqrt2$ of [Czyzowicz2014Evacuating].
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below ((3 + (Real.pi / 6)) + Real.sqrt (3)).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, ((3 + (Real.pi / 6)) + Real.sqrt (3)) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Czyzowicz2020FaceToFace_disk_two_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_f2f) : Prop :=
  RNeeds M ((3 + (Real.pi / 6)) + Real.sqrt (3))

-- **Survey optimality**: the measure `time` of the variant "Two face-to-face robots, disk" is gap.  $\\approx 5.6234$ versus $\\approx 5.255$: a constant gap of about 0.37.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the gap between $3+\\pi/6+\\sqrt3 \\approx 5.255$ and $5.6234$ for two face-to-face robots.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end disk_two_f2f

end evacuation

end Claims
