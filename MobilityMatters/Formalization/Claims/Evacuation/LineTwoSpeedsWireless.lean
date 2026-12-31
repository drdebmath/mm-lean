module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_two_speeds_wireless` of the family `evacuation`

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

section line_two_speeds_wireless
-- Variant "Line, two wireless robots of different speeds".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = line, faults = none, robots = two. -/
def assumptions_line_two_speeds_wireless : Assumptions :=
  [("communication", "wireless"), ("domain", "line"), ("faults", "none"), ("robots", "two")]

/-- **Survey result [Bampas2019Speeds]** (role "best"), on the variant "Line, two wireless robots of different speeds", under the assumptions communication = wireless, domain = line, faults = none, robots = two: - agents, memory -, time \\tfrac{1+3v}{1-v}\\ (v \\le \\sqrt{17}-4),\\ \\tfrac{2+v+\\sqrt{v^2+8v}}{2}\\ \\text{above}.  Introductory and current best (Theorem 4.8). -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the speed `v` of robot `1` (`M.realParam (.speedOf 1) w`).
-- Reviewed rewriting of the survey's value: the survey's \"above\" is the range `√17 - 4 ≤ v ≤ 1` of [Bampas2019Speeds] Theorem 4.8.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Bampas2019Speeds_line_two_speeds_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_speeds_wireless) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => (M.realParam (.speedOf 1) w) > (0 : ℝ) ∧ (M.realParam (.speedOf 1) w) ≤ (1 : ℝ) ∧ ((M.realParam (.speedOf 1) w) ≤ (Real.sqrt ((17 : ℝ)) - (4 : ℝ)) ∨ (M.realParam (.speedOf 1) w) ≥ (Real.sqrt ((17 : ℝ)) - (4 : ℝ)))) (fun w => if (M.realParam (.speedOf 1) w) ≤ (Real.sqrt ((17 : ℝ)) - (4 : ℝ)) then (((1 : ℝ) + ((3 : ℝ) * (M.realParam (.speedOf 1) w))) / ((1 : ℝ) - (M.realParam (.speedOf 1) w))) else ((((2 : ℝ) + (M.realParam (.speedOf 1) w)) + Real.sqrt ((((M.realParam (.speedOf 1) w) ^ 2) + ((8 : ℝ) * (M.realParam (.speedOf 1) w))))) / (2 : ℝ)))

/-- **Survey lower bound [Bampas2019Speeds]** on the measure `time`: at least \\text{matching}.  Bottleneck: unknown distance.   -/
-- The precondition: Theorem 4.8.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the speed `v` of robot `1` (`M.realParam (.speedOf 1) w`).
-- Reviewed rewriting of the survey's value: the survey's \"matching\" is [Bampas2019Speeds] Theorem 4.8: for each `0 < v ≤ 1` every wireless algorithm has at least the smaller of the ratios of `A*` and `B*`.
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Bampas2019Speeds_line_two_speeds_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_speeds_wireless) : Prop :=
  RNeedsAt M (fun w => (M.realParam (.speedOf 1) w)) (fun w => (M.realParam (.speedOf 1) w) > (0 : ℝ) ∧ (M.realParam (.speedOf 1) w) ≤ (1 : ℝ) ∧ ((M.realParam (.speedOf 1) w) ≤ (Real.sqrt ((17 : ℝ)) - (4 : ℝ)) ∨ (M.realParam (.speedOf 1) w) ≥ (Real.sqrt ((17 : ℝ)) - (4 : ℝ)))) (fun w => if (M.realParam (.speedOf 1) w) ≤ (Real.sqrt ((17 : ℝ)) - (4 : ℝ)) then (((1 : ℝ) + ((3 : ℝ) * (M.realParam (.speedOf 1) w))) / ((1 : ℝ) - (M.realParam (.speedOf 1) w))) else ((((2 : ℝ) + (M.realParam (.speedOf 1) w)) + Real.sqrt ((((M.realParam (.speedOf 1) w) ^ 2) + ((8 : ℝ) * (M.realParam (.speedOf 1) w))))) / (2 : ℝ)))

/-- **Survey optimality**: the measure `time` of the variant "Line, two wireless robots of different speeds" is tight.  Exact for every $v$. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_line_two_speeds_wireless (M : Model) (hassumptions : M.assumptions = assumptions_line_two_speeds_wireless) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => (M.realParam (.speedOf 1) w) > (0 : ℝ) ∧ (M.realParam (.speedOf 1) w) ≤ (1 : ℝ) ∧ ((M.realParam (.speedOf 1) w) ≤ (Real.sqrt ((17 : ℝ)) - (4 : ℝ)) ∨ (M.realParam (.speedOf 1) w) ≥ (Real.sqrt ((17 : ℝ)) - (4 : ℝ)))) (fun w => if (M.realParam (.speedOf 1) w) ≤ (Real.sqrt ((17 : ℝ)) - (4 : ℝ)) then (((1 : ℝ) + ((3 : ℝ) * (M.realParam (.speedOf 1) w))) / ((1 : ℝ) - (M.realParam (.speedOf 1) w))) else ((((2 : ℝ) + (M.realParam (.speedOf 1) w)) + Real.sqrt ((((M.realParam (.speedOf 1) w) ^ 2) + ((8 : ℝ) * (M.realParam (.speedOf 1) w))))) / (2 : ℝ))) ∧ RNeedsAt M (fun w => (M.realParam (.speedOf 1) w)) (fun w => (M.realParam (.speedOf 1) w) > (0 : ℝ) ∧ (M.realParam (.speedOf 1) w) ≤ (1 : ℝ) ∧ ((M.realParam (.speedOf 1) w) ≤ (Real.sqrt ((17 : ℝ)) - (4 : ℝ)) ∨ (M.realParam (.speedOf 1) w) ≥ (Real.sqrt ((17 : ℝ)) - (4 : ℝ)))) (fun w => if (M.realParam (.speedOf 1) w) ≤ (Real.sqrt ((17 : ℝ)) - (4 : ℝ)) then (((1 : ℝ) + ((3 : ℝ) * (M.realParam (.speedOf 1) w))) / ((1 : ℝ) - (M.realParam (.speedOf 1) w))) else ((((2 : ℝ) + (M.realParam (.speedOf 1) w)) + Real.sqrt ((((M.realParam (.speedOf 1) w) ^ 2) + ((8 : ℝ) * (M.realParam (.speedOf 1) w))))) / (2 : ℝ)))

end line_two_speeds_wireless

end evacuation

end Claims
