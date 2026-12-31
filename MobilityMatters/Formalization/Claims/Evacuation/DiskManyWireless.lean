module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_many_wireless` of the family `evacuation`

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

section disk_many_wireless
-- Variant "Many wireless robots, disk".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = disk, faults = none, speeds = equal. -/
def assumptions_disk_many_wireless : Assumptions :=
  [("communication", "wireless"), ("domain", "disk"), ("faults", "none"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2014Evacuating]** (role "best"), on the variant "Many wireless robots, disk", under the assumptions communication = wireless, domain = disk, faults = none, speeds = equal: - agents, memory -, time 3+\\pi/k+O(k^{-4/3}).  Introductory and current best. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): .
-- The team `k` is the algorithm's prescribed team, quantified before the algorithm
-- over the source's range (1 ≤ k), as in the reviewed rows of
-- `SECTOR_TEAM_UPPER_TABLE`.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
-- An O-term `O(G)` is `C * max 1 G` for one constant `C` (the `max 1` keeps the
-- reading an upper bound where `G` is small or negative).
def obligation_Czyzowicz2014Evacuating_disk_many_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_many_wireless) : Prop :=
  ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (3 : ℝ) + (Real.pi / (k : ℝ)) + C * ((k : ℝ) ^ (((-(4 : ℝ)) / (3 : ℝ)) : ℝ)))

/-- **Survey lower bound [Czyzowicz2014Evacuating]** on the measure `time`: at least 3+\\pi/k.  Bottleneck: unknown exit.   -/
-- The precondition: $k$ robots, wireless.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the team `k` (`M.team w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Czyzowicz2014Evacuating_disk_many_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_many_wireless) : Prop :=
  RNeedsAt M (fun w => ((M.team w : ℕ) : ℝ)) (fun _ => True) (fun w => (3 : ℝ) + (Real.pi / ((M.team w : ℕ) : ℝ)))

-- **Survey optimality**: the measure `time` of the variant "Many wireless robots, disk" is near.  Matching up to $O(k^{-4/3})$.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

end disk_many_wireless

end evacuation

end Claims
