module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `triangle_two_wireless` of the family `evacuation`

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

section triangle_two_wireless
-- Variant "Triangle, two wireless robots starting on the boundary".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = triangle-boundary, faults = none, robots = two, speeds = equal. -/
def assumptions_triangle_two_wireless : Assumptions :=
  [("communication", "wireless"), ("domain", "triangle-boundary"), ("faults", "none"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2015Wireless]** (role "introductory"), on the variant "Triangle, two wireless robots starting on the boundary", under the assumptions communication = wireless, domain = triangle-boundary, faults = none, robots = two, speeds = equal: - agents, memory -, time 3/2+y.  Equilateral unit triangle, start on the boundary at distance $y$ from the nearest midpoint of a side; tight (Theorem 1), and $k \\ge 3$ robots starting there do no better (Theorem 3). -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the distance `y` of the start from the nearest midpoint of an edge (`M.realParam .startOffset w`).
-- Reviewed rewriting of the survey's value: [Czyzowicz2015Wireless] Theorem 1 is about the unit equilateral triangle, the instance `a = b = c = 1` of the model's domain.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Czyzowicz2015Wireless_triangle_two_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangle_two_wireless) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => ((M.realParam .sideA w) = 1 ∧ (M.realParam .sideB w) = 1 ∧ (M.realParam .sideC w) = 1)) (fun w => ((3 : ℝ) / (2 : ℝ)) + (M.realParam .startOffset w))

/-- **Survey result [Georgiou2026Triangle]** (role "best"), on the variant "Triangle, two wireless robots starting on the boundary", under the assumptions communication = wireless, domain = triangle-boundary, faults = none, robots = two, speeds = equal: - agents, memory -, time (a+b+c)/2.  Non-obtuse triangles (Theorem 1); separate tight or near-tight bounds when the adversary chooses the edge or the point. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the longest side `a` of the triangle (`M.realParam .sideA w`); the middle side `b` (`M.realParam .sideB w`); the shortest side `c` (`M.realParam .sideC w`).
-- Reviewed rewriting of the survey's value: [Georgiou2026Triangle] Theorem 1 is for the best start, the point of the shortest side that halves the perimeter with the opposite vertex (Lemmas 15 and 18): its distance `M.realParam .startSplitOffset w` from the start is `0`.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Georgiou2026Triangle_triangle_two_wireless_1 (M : Model) (hassumptions : M.assumptions = assumptions_triangle_two_wireless) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => ((M.realParam .startSplitOffset w) = 0)) (fun w => ((((M.realParam .sideA w) + (M.realParam .sideB w)) + (M.realParam .sideC w)) / (2 : ℝ)))

/-- **Survey lower bound [Georgiou2026Triangle]** on the measure `time`: at least (a+b+c)/2.  Bottleneck: unknown exit.   -/
-- The precondition: Theorem 1.
-- The precondition: non-obtuse triangle with sides $a \\ge b \\ge c$.
-- The precondition: the algorithm chooses the starting edge and point.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the longest side `a` of the triangle (`M.realParam .sideA w`); the middle side `b` (`M.realParam .sideB w`); the shortest side `c` (`M.realParam .sideC w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Georgiou2026Triangle_triangle_two_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangle_two_wireless) : Prop :=
  RNeedsAt M (fun w => (M.realParam .sideA w, M.realParam .sideB w, M.realParam .sideC w, M.realParam .startSplitOffset w)) (fun _ => True) (fun w => ((((M.realParam .sideA w) + (M.realParam .sideB w)) + (M.realParam .sideC w)) / (2 : ℝ)))

/-- **Survey optimality**: the measure `time` of the variant "Triangle, two wireless robots starting on the boundary" is tight.  When the algorithm chooses the start. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_triangle_two_wireless (M : Model) (hassumptions : M.assumptions = assumptions_triangle_two_wireless) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => ((M.realParam .startSplitOffset w) = 0)) (fun w => ((((M.realParam .sideA w) + (M.realParam .sideB w)) + (M.realParam .sideC w)) / (2 : ℝ))) ∧ RNeedsAt M (fun w => (M.realParam .sideA w, M.realParam .sideB w, M.realParam .sideC w, M.realParam .startSplitOffset w)) (fun _ => True) (fun w => ((((M.realParam .sideA w) + (M.realParam .sideB w)) + (M.realParam .sideC w)) / (2 : ℝ)))

-- **Open question of the survey**: Face-to-face evacuation of general triangles, and wireless evacuation of obtuse triangles [Georgiou2026Triangle].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end triangle_two_wireless

end evacuation

end Claims
