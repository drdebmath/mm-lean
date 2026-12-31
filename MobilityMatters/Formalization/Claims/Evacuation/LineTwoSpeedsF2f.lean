module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_two_speeds_f2f` of the family `evacuation`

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

section line_two_speeds_f2f
-- Variant "Line, two face-to-face robots of different speeds".

/-- The variant's assumptions, as the survey records them: domain = line, faults = none, robots = two. -/
def assumptions_line_two_speeds_f2f : Assumptions :=
  [("domain", "line"), ("faults", "none"), ("robots", "two")]

/-- **Survey result [Bampas2019Speeds]** (role "best"), on the variant "Line, two face-to-face robots of different speeds", under the assumptions domain = line, faults = none, robots = two: - agents, memory -, time \\tfrac{1+3v}{1-v}\\ (v \\le \\tfrac13),\\ 9v\\ (v \\ge \\tfrac13).  Introductory and current best (Theorem 3.11); both robots must reach the exit. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the speed `v` of robot `1` (`M.realParam (.speedOf 1) w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Bampas2019Speeds_line_two_speeds_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_speeds_f2f) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => (M.realParam (.speedOf 1) w) > (0 : ℝ) ∧ (M.realParam (.speedOf 1) w) ≤ (1 : ℝ) ∧ ((M.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) ∨ (M.realParam (.speedOf 1) w) ≥ ((1 : ℝ) / (3 : ℝ)))) (fun w => if (M.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) then (((1 : ℝ) + ((3 : ℝ) * (M.realParam (.speedOf 1) w))) / ((1 : ℝ) - (M.realParam (.speedOf 1) w))) else ((9 : ℝ) * (M.realParam (.speedOf 1) w)))

/-- **Survey lower bound [Bampas2019Speeds]** on the measure `time`: at least \\text{matching}.  Bottleneck: unknown distance.   -/
-- The precondition: Theorem 3.11.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the speed `v` of robot `1` (`M.realParam (.speedOf 1) w`).
-- Reviewed rewriting of the survey's value: the survey's \"matching\" is [Bampas2019Speeds] Proposition 3.10 and Theorem 3.11: for each `0 < v ≤ 1` every algorithm with communication by meeting has at least the ratio of `A*`.
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Bampas2019Speeds_line_two_speeds_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_speeds_f2f) : Prop :=
  RNeedsAt M (fun w => (M.realParam (.speedOf 1) w)) (fun w => (M.realParam (.speedOf 1) w) > (0 : ℝ) ∧ (M.realParam (.speedOf 1) w) ≤ (1 : ℝ) ∧ ((M.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) ∨ (M.realParam (.speedOf 1) w) ≥ ((1 : ℝ) / (3 : ℝ)))) (fun w => if (M.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) then (((1 : ℝ) + ((3 : ℝ) * (M.realParam (.speedOf 1) w))) / ((1 : ℝ) - (M.realParam (.speedOf 1) w))) else ((9 : ℝ) * (M.realParam (.speedOf 1) w)))

/-- **Survey optimality**: the measure `time` of the variant "Line, two face-to-face robots of different speeds" is tight.  Exact for every $v$. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_line_two_speeds_f2f (M : Model) (hassumptions : M.assumptions = assumptions_line_two_speeds_f2f) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => (M.realParam (.speedOf 1) w) > (0 : ℝ) ∧ (M.realParam (.speedOf 1) w) ≤ (1 : ℝ) ∧ ((M.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) ∨ (M.realParam (.speedOf 1) w) ≥ ((1 : ℝ) / (3 : ℝ)))) (fun w => if (M.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) then (((1 : ℝ) + ((3 : ℝ) * (M.realParam (.speedOf 1) w))) / ((1 : ℝ) - (M.realParam (.speedOf 1) w))) else ((9 : ℝ) * (M.realParam (.speedOf 1) w))) ∧ RNeedsAt M (fun w => (M.realParam (.speedOf 1) w)) (fun w => (M.realParam (.speedOf 1) w) > (0 : ℝ) ∧ (M.realParam (.speedOf 1) w) ≤ (1 : ℝ) ∧ ((M.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) ∨ (M.realParam (.speedOf 1) w) ≥ ((1 : ℝ) / (3 : ℝ)))) (fun w => if (M.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) then (((1 : ℝ) + ((3 : ℝ) * (M.realParam (.speedOf 1) w))) / ((1 : ℝ) - (M.realParam (.speedOf 1) w))) else ((9 : ℝ) * (M.realParam (.speedOf 1) w)))

end line_two_speeds_f2f

end evacuation

end Claims
