module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_weighted_wireless` of the family `evacuation`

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

section disk_weighted_wireless
-- Variant "Disk, weighted evacuation of two wireless robots".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = disk, faults = none, goal = weighted, robots = two, speeds = equal. -/
def assumptions_disk_weighted_wireless : Assumptions :=
  [("communication", "wireless"), ("domain", "disk"), ("faults", "none"), ("goal", "weighted"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Georgiou2025WeightedDisk]** (role "best"), on the variant "Disk, weighted evacuation of two wireless robots", under the assumptions communication = wireless, domain = disk, faults = none, goal = weighted, robots = two, speeds = equal: - agents, memory -, time 1+d+\\tfrac{2w}{w+1}\\sin d.  Introductory and current best (Lemmas 5, 6, arXiv numbering): the robots split the boundary in halves, $d = \\arccos(-(w+1)/(2w))$, while $w \\le 21.8861$; for larger $w$ the heavy robot leaves the boundary early (a detour, with $d$ the solution of a non-linear system), which as $w \\to \\infty$ is the priority algorithm of cost $\\approx 4.81854$. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the weight `w` of the heavy robot (`M.realParam .weight w`).
-- The claim is read **one value of `W` at a time** (reviewed `per_value`):
-- for every value in the source's range, one algorithm meets the bound on the
-- admitted instances of that value; the algorithm may read the value, as the
-- source's does.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Georgiou2025WeightedDisk_disk_weighted_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_weighted_wireless) : Prop :=
  ∀ W : ℝ, 1 ≤ W → RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => (M.realParam .weight w) = W) (fun w => (1 : ℝ) + Real.arccos (((-((M.realParam .weight w) + (1 : ℝ))) / ((2 : ℝ) * (M.realParam .weight w)))) + ((((2 : ℝ) * (M.realParam .weight w)) / ((M.realParam .weight w) + (1 : ℝ))) * Real.sin (Real.arccos (((-((M.realParam .weight w) + (1 : ℝ))) / ((2 : ℝ) * (M.realParam .weight w)))))))

/-- **Survey lower bound [Georgiou2025WeightedDisk]** on the measure `time`: at least 1+\\pi.  Bottleneck: unknown exit.   -/
-- The precondition: Lemma 7 (arXiv numbering).
-- The precondition: the two robots together need time $1+\\pi$ to search the whole boundary.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below (1 + Real.pi).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, (1 + Real.pi) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_weighted_wireless) : Prop :=
  RNeeds M (1 + Real.pi)

/-- **Survey lower bound [Georgiou2025WeightedDisk]** on the measure `time`: at least 1+\\pi/7+5\\sin(\\pi/7)+\\tfrac{w}{w+1}\\cos(3\\pi/14).  Bottleneck: unknown exit.   -/
-- The precondition: Theorem 2 (arXiv numbering), about $3.618+0.782\\,w/(w+1)$; above $1+\\pi$ for large $w$.
-- The precondition: linear-programming relaxation over exits at the vertices of a regular 7-gon, computer-assisted (Lemmas 4, 8).
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the weight `w` of the heavy robot (`M.realParam .weight w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_1 (M : Model) (hassumptions : M.assumptions = assumptions_disk_weighted_wireless) : Prop :=
  RNeedsAt M (fun w => (M.realParam .weight w)) (fun _ => True) (fun w => (1 : ℝ) + (Real.pi / (7 : ℝ)) + ((5 : ℝ) * Real.sin ((Real.pi / (7 : ℝ)))) + (((M.realParam .weight w) / ((M.realParam .weight w) + (1 : ℝ))) * Real.cos ((((3 : ℝ) * Real.pi) / (14 : ℝ)))))

-- **Survey optimality**: the measure `time` of the variant "Disk, weighted evacuation of two wireless robots" is gap.  Tight ($1+\\pi$) at $w=1$; a constant gap otherwise, up to $4.568$ against $4.819$ in the limit of priority evacuation.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the gap for weighted evacuation of two wireless robots in the disk when $w > 1$ [Georgiou2025WeightedDisk].
-- The question names a measure, but asks for a bound and not for the
-- existence of an algorithm, so it is recorded as text only.

end disk_weighted_wireless

end evacuation

end Claims
