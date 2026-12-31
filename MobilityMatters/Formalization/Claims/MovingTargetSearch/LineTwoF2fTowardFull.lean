module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_two_f2f_toward_full` of the family `moving-target-search`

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

section line_two_f2f_toward_full
-- Variant "Line, two face-to-face robots, toward, $d$ and $u$ known".

/-- The variant's assumptions, as the survey records them: communication = f2f, direction = toward, domain = line, faults = none, knowledge = full, robots = two, speeds = equal. -/
def assumptions_line_two_f2f_toward_full : Assumptions :=
  [("communication", "f2f"), ("direction", "toward"), ("domain", "line"), ("faults", "none"), ("knowledge", "full"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Jawhar2026Linear]** (role "best"), on the variant "Line, two face-to-face robots, toward, $d$ and $u$ known", under the assumptions communication = f2f, direction = toward, domain = line, faults = none, knowledge = full, robots = two, speeds = equal: - agents, memory -, time \\frac{3+u}{1+u}\\ (u \\le 1),\\ 1+\\frac{1}{u}\\ (u \\ge 1).  Introductory and best: go to distance $d/(1+u)$ and turn if needed (Theorem 2.3), or wait at the origin when $u \\ge 1$ (Theorem 2.4). -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Jawhar2026Linear_line_two_f2f_toward_full_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_f2f_toward_full) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => ((M.realParam .targetSpeed w) ≤ (1 : ℝ) ∨ (M.realParam .targetSpeed w) ≥ (1 : ℝ))) (fun w => if (M.realParam .targetSpeed w) ≤ (1 : ℝ) then (((3 : ℝ) + (M.realParam .targetSpeed w)) / ((1 : ℝ) + (M.realParam .targetSpeed w))) else (1 : ℝ) + ((1 : ℝ) / (M.realParam .targetSpeed w)))

/-- **Survey lower bound [Jawhar2026Linear]** on the measure `time`: at least \\frac{3+u}{1+u}\\ (u \\le 1),\\ 1+\\frac{1}{u}\\ (u \\ge 1).  Bottleneck: unknown side.   -/
-- The precondition: Theorem 2.5.
-- The precondition: any communication model.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Jawhar2026Linear_line_two_f2f_toward_full_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_f2f_toward_full) : Prop :=
  RNeedsAt M (fun w => (M.realParam .targetSpeed w)) (fun w => ((M.realParam .targetSpeed w) ≤ (1 : ℝ) ∨ (M.realParam .targetSpeed w) ≥ (1 : ℝ))) (fun w => if (M.realParam .targetSpeed w) ≤ (1 : ℝ) then (((3 : ℝ) + (M.realParam .targetSpeed w)) / ((1 : ℝ) + (M.realParam .targetSpeed w))) else (1 : ℝ) + ((1 : ℝ) / (M.realParam .targetSpeed w)))

/-- **Survey optimality**: the measure `time` of the variant "Line, two face-to-face robots, toward, $d$ and $u$ known" is tight.  Exact. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_line_two_f2f_toward_full (M : Model) (hassumptions : M.assumptions = assumptions_line_two_f2f_toward_full) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => ((M.realParam .targetSpeed w) ≤ (1 : ℝ) ∨ (M.realParam .targetSpeed w) ≥ (1 : ℝ))) (fun w => if (M.realParam .targetSpeed w) ≤ (1 : ℝ) then (((3 : ℝ) + (M.realParam .targetSpeed w)) / ((1 : ℝ) + (M.realParam .targetSpeed w))) else (1 : ℝ) + ((1 : ℝ) / (M.realParam .targetSpeed w))) ∧ RNeedsAt M (fun w => (M.realParam .targetSpeed w)) (fun w => ((M.realParam .targetSpeed w) ≤ (1 : ℝ) ∨ (M.realParam .targetSpeed w) ≥ (1 : ℝ))) (fun w => if (M.realParam .targetSpeed w) ≤ (1 : ℝ) then (((3 : ℝ) + (M.realParam .targetSpeed w)) / ((1 : ℝ) + (M.realParam .targetSpeed w))) else (1 : ℝ) + ((1 : ℝ) / (M.realParam .targetSpeed w)))

end line_two_f2f_toward_full

end moving_target_search

end Claims
