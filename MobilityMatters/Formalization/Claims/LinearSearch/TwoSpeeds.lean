module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `two_speeds` of the family `linear-search`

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

section two_speeds
-- Variant "Two robots of different speeds, both must reach the target".

/-- The variant's assumptions, as the survey records them: domain = line, emergence = present, faults = none, robots = two. -/
def assumptions_two_speeds : Assumptions :=
  [("domain", "line"), ("emergence", "present"), ("faults", "none"), ("robots", "two")]

/-- **Survey result [Chrobak2015GroupSearch]** (role "introductory"), on the variant "Two robots of different speeds, both must reach the target", under the assumptions domain = line, emergence = present, faults = none, robots = two: - agents, memory -, time 9\\ (v \\ge 1/3).  Face-to-face, speeds $1$ and $v \\ge 1/3$: the slower robot follows its own doubling path at speed $1/3$ and is fetched by the faster one (Theorem 4). -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the speed `v` of robot `1` (`M.realParam (.speedOf 1) w`).
-- Reviewed rewriting of the survey's value: [Chrobak2015GroupSearch] Theorem 4 bounds the time by `9d` for `s ≥ 1/3`; the model's ratio is the time over `d/v` ([Bampas2019Speeds] p. 5), so the time `9d` is the ratio `9v` (hub task 279).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Chrobak2015GroupSearch_two_speeds_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_speeds) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => (M.realParam (.speedOf 1) w) ≥ ((1 : ℝ) / (3 : ℝ))) (fun w => ((9 : ℝ) * (M.realParam (.speedOf 1) w)))

/-- **Survey result [Bampas2019Speeds]** (role "best"), on the variant "Two robots of different speeds, both must reach the target", under the assumptions domain = line, emergence = present, faults = none, robots = two: - agents, memory -, time \\text{optimal for every speed ratio}.  Wireless communication helps only while the faster robot is at most $\\sqrt{17}+4 \\approx 8.12$ times faster. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the speed `v` of robot `1` (`M.realParam (.speedOf 1) w`).
-- Reviewed rewriting of the survey's value: the survey names the optimality; the value is [Bampas2019Speeds] Theorem 3.11, communication by meeting (the model's `f2f`), speeds `1` and `v`.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Bampas2019Speeds_two_speeds_1 (M : Model) (hassumptions : M.assumptions = assumptions_two_speeds) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => (M.realParam (.speedOf 1) w) > (0 : ℝ) ∧ (M.realParam (.speedOf 1) w) ≤ (1 : ℝ) ∧ ((M.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) ∨ (M.realParam (.speedOf 1) w) ≥ ((1 : ℝ) / (3 : ℝ)))) (fun w => if (M.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) then (((1 : ℝ) + ((3 : ℝ) * (M.realParam (.speedOf 1) w))) / ((1 : ℝ) - (M.realParam (.speedOf 1) w))) else ((9 : ℝ) * (M.realParam (.speedOf 1) w)))

/-- **Survey lower bound [Bampas2019Speeds]** on the measure `time`: at least \\text{matching}.  Bottleneck: unknown distance.   -/
-- The precondition: face-to-face communication.
-- The precondition: all speed ratios.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the speed `v` of robot `1` (`M.realParam (.speedOf 1) w`).
-- Reviewed rewriting of the survey's value: the survey's \"matching\" is [Bampas2019Speeds] Proposition 3.10 and Theorem 3.11: for each `0 < v ≤ 1` every algorithm with communication by meeting has at least the ratio of `A*`.
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Bampas2019Speeds_two_speeds_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_speeds) : Prop :=
  RNeedsAt M (fun w => (M.realParam (.speedOf 1) w)) (fun w => (M.realParam (.speedOf 1) w) > (0 : ℝ) ∧ (M.realParam (.speedOf 1) w) ≤ (1 : ℝ) ∧ ((M.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) ∨ (M.realParam (.speedOf 1) w) ≥ ((1 : ℝ) / (3 : ℝ)))) (fun w => if (M.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) then (((1 : ℝ) + ((3 : ℝ) * (M.realParam (.speedOf 1) w))) / ((1 : ℝ) - (M.realParam (.speedOf 1) w))) else ((9 : ℝ) * (M.realParam (.speedOf 1) w)))

/-- **Survey optimality**: the measure `time` of the variant "Two robots of different speeds, both must reach the target" is tight.  Optimal (face-to-face); the wireless case is optimal within the stated speed range. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_two_speeds (M : Model) (hassumptions : M.assumptions = assumptions_two_speeds) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => (M.realParam (.speedOf 1) w) > (0 : ℝ) ∧ (M.realParam (.speedOf 1) w) ≤ (1 : ℝ) ∧ ((M.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) ∨ (M.realParam (.speedOf 1) w) ≥ ((1 : ℝ) / (3 : ℝ)))) (fun w => if (M.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) then (((1 : ℝ) + ((3 : ℝ) * (M.realParam (.speedOf 1) w))) / ((1 : ℝ) - (M.realParam (.speedOf 1) w))) else ((9 : ℝ) * (M.realParam (.speedOf 1) w))) ∧ RNeedsAt M (fun w => (M.realParam (.speedOf 1) w)) (fun w => (M.realParam (.speedOf 1) w) > (0 : ℝ) ∧ (M.realParam (.speedOf 1) w) ≤ (1 : ℝ) ∧ ((M.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) ∨ (M.realParam (.speedOf 1) w) ≥ ((1 : ℝ) / (3 : ℝ)))) (fun w => if (M.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) then (((1 : ℝ) + ((3 : ℝ) * (M.realParam (.speedOf 1) w))) / ((1 : ℝ) - (M.realParam (.speedOf 1) w))) else ((9 : ℝ) * (M.realParam (.speedOf 1) w)))

end two_speeds

end linear_search

end Claims
