module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `square_boundary_two_wireless` of the family `evacuation`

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

section square_boundary_two_wireless
-- Variant "Square, two wireless robots starting on the boundary".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = square-boundary, faults = none, robots = two, speeds = equal. -/
def assumptions_square_boundary_two_wireless : Assumptions :=
  [("communication", "wireless"), ("domain", "square-boundary"), ("faults", "none"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2015Wireless]** (role "best"), on the variant "Square, two wireless robots starting on the boundary", under the assumptions communication = wireless, domain = square-boundary, faults = none, robots = two, speeds = equal: - agents, memory -, time 1+x+\\sqrt{1+(1-2x)^2}.  Introductory and current best (Theorem 6): the robots walk the boundary in opposite directions and the finder calls the other. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): x.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Czyzowicz2015Wireless_square_boundary_two_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_square_boundary_two_wireless) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (1 : ℝ) + (M.realParam .startOffset w) + Real.sqrt (((1 : ℝ) + (((1 : ℝ) - ((2 : ℝ) * (M.realParam .startOffset w))) ^ 2))))

/-- **Survey lower bound [Czyzowicz2015Wireless]** on the measure `time`: at least 1+x+\\sqrt{1+(1-2x)^2}.  Bottleneck: unknown exit.   -/
-- The precondition: Theorem 6.
-- The precondition: given start on the boundary, $x \\le 1/2$.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): x.
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Czyzowicz2015Wireless_square_boundary_two_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_square_boundary_two_wireless) : Prop :=
  RNeedsAt M (fun w => (M.realParam .startOffset w)) (fun _ => True) (fun w => (1 : ℝ) + (M.realParam .startOffset w) + Real.sqrt (((1 : ℝ) + (((1 : ℝ) - ((2 : ℝ) * (M.realParam .startOffset w))) ^ 2))))

/-- **Survey optimality**: the measure `time` of the variant "Square, two wireless robots starting on the boundary" is tight.  Exact for every start. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_square_boundary_two_wireless (M : Model) (hassumptions : M.assumptions = assumptions_square_boundary_two_wireless) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (1 : ℝ) + (M.realParam .startOffset w) + Real.sqrt (((1 : ℝ) + (((1 : ℝ) - ((2 : ℝ) * (M.realParam .startOffset w))) ^ 2)))) ∧ RNeedsAt M (fun w => (M.realParam .startOffset w)) (fun _ => True) (fun w => (1 : ℝ) + (M.realParam .startOffset w) + Real.sqrt (((1 : ℝ) + (((1 : ℝ) - ((2 : ℝ) * (M.realParam .startOffset w))) ^ 2))))

-- **Open question of the survey**: Optimal evacuation of the square by $k \\ge 3$ wireless robots from a point of the boundary other than a corner.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end square_boundary_two_wireless

end evacuation

end Claims
