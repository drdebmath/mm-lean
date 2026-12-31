module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_many_f2f` of the family `evacuation`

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

section disk_many_f2f
-- Variant "Many face-to-face robots, disk".

/-- The variant's assumptions, as the survey records them: domain = disk, faults = none, speeds = equal. -/
def assumptions_disk_many_f2f : Assumptions :=
  [("domain", "disk"), ("faults", "none"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2014Evacuating]** (role "best"), on the variant "Many face-to-face robots, disk", under the assumptions domain = disk, faults = none, speeds = equal: - agents, memory -, time 3+2\\pi/k.  Introductory and current best. -/
-- Reviewed A4 parameter: for every prescribed team k in the stated range, choose one exact-k
-- algorithm before quantifying over admitted worlds. The bound is on real cost,
-- not the natural time ceiling or a bound depending on the world's team.
-- The variant's lower bound is a separate obligation, not part of this upper one.
def obligation_Czyzowicz2014Evacuating_disk_many_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_many_f2f) : Prop :=
  ∀ k : ℕ, 0 < k → RClaim M (Bound.exact k) Bound.finite Bound.finite (RBound.atMost (3 + 2 * Real.pi / (k : ℝ)))

/-- **Survey lower bound [Czyzowicz2014Evacuating]** on the measure `time`: at least 3+2\\pi/k-O(k^{-2}).  Bottleneck: unknown exit.   -/
-- The precondition: $k$ robots, face-to-face.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the team `k` (`M.team w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Czyzowicz2014Evacuating_disk_many_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_many_f2f) : Prop :=
  ∃ C : ℝ, RNeedsAt M (fun w => ((M.team w : ℕ) : ℝ)) (fun _ => True) (fun w => (3 : ℝ) + (((2 : ℝ) * Real.pi) / ((M.team w : ℕ) : ℝ)) - C * (((M.team w : ℕ) : ℝ) ^ ((-(2 : ℝ)) : ℝ)))

-- **Survey optimality**: the measure `time` of the variant "Many face-to-face robots, disk" is near.  Matching up to $O(k^{-2})$.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

end disk_many_f2f

end evacuation

end Claims
