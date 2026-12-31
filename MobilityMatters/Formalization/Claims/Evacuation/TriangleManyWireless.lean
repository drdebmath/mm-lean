module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `triangle_many_wireless` of the family `evacuation`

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

section triangle_many_wireless
-- Variant "Triangle, any number of wireless robots at the centroid".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = triangle, faults = none, speeds = equal. -/
def assumptions_triangle_many_wireless : Assumptions :=
  [("communication", "wireless"), ("domain", "triangle"), ("faults", "none"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2015Wireless]** (role "introductory"), on the variant "Triangle, any number of wireless robots at the centroid", under the assumptions communication = wireless, domain = triangle, faults = none, speeds = equal: - agents, memory -, time 1+\\sqrt3/3+3/k.  Theorem 5. -/
-- Reviewed A4 parameter: for every prescribed team k in the stated range, choose one exact-k
-- algorithm before quantifying over admitted worlds. The bound is on real cost,
-- not the natural time ceiling or a bound depending on the world's team.
-- The variant's lower bound is a separate obligation, not part of this upper one.
def obligation_Czyzowicz2015Wireless_triangle_many_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangle_many_wireless) : Prop :=
  ∀ k : ℕ, 2 ≤ k → RClaim M (Bound.exact k) Bound.finite Bound.finite (RBound.atMost (1 + Real.sqrt 3 / 3 + 3 / (k : ℝ)))

/-- **Survey result [Bagheri2019Triangles]** (role "best"), on the variant "Triangle, any number of wireless robots at the centroid", under the assumptions communication = wireless, domain = triangle, faults = none, speeds = equal: - agents, memory -, time 1+\\sqrt3/3\\ (k \\ge 8).  Theorem 5.2: $6+2\\lceil 1/r-1\\rceil$ robots of communication range $r < 1$ suffice, hence 8 wireless robots; they report that 6 suffice with range 1, citing an extended version of [Czyzowicz2015Wireless]. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): .
-- The team `k` is the algorithm's prescribed team, quantified before the algorithm
-- over the source's range (8 ≤ k), as in the reviewed rows of
-- `SECTOR_TEAM_UPPER_TABLE`.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Bagheri2019Triangles_triangle_many_wireless_1 (M : Model) (hassumptions : M.assumptions = assumptions_triangle_many_wireless) : Prop :=
  ∀ k : ℕ, 8 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (1 : ℝ) + (Real.sqrt ((3 : ℝ)) / (3 : ℝ)))

/-- **Survey lower bound [Czyzowicz2015Wireless]** on the measure `time`: at least 1+\\sqrt3/3.  Bottleneck: unknown exit.   -/
-- The precondition: Theorem 5.
-- The precondition: every $k$.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below (1 + (Real.sqrt (3) / 3)).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, (1 + (Real.sqrt (3) / 3)) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Czyzowicz2015Wireless_triangle_many_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangle_many_wireless) : Prop :=
  RNeeds M (1 + (Real.sqrt (3) / 3))

/-- **Survey optimality**: the measure `time` of the variant "Triangle, any number of wireless robots at the centroid" is tight.  Exact for $k \\ge 8$; for $3 \\le k \\le 7$ the optimum is not proved. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_triangle_many_wireless (M : Model) (hassumptions : M.assumptions = assumptions_triangle_many_wireless) : Prop :=
  (∀ k : ℕ, 8 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (1 : ℝ) + (Real.sqrt ((3 : ℝ)) / (3 : ℝ)))) ∧ RNeeds M ((1 : ℝ) + (Real.sqrt ((3 : ℝ)) / (3 : ℝ)))

-- **Open question of the survey**: The optimal evacuation time of $k = 3, \\dots, 7$ wireless robots from the centroid of the triangle.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end triangle_many_wireless

end evacuation

end Claims
