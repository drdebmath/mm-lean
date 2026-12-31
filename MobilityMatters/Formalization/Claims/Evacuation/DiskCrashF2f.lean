module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_crash_f2f` of the family `evacuation`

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

section disk_crash_f2f
-- Variant "Disk, $k$ face-to-face robots, $f$ crash faults".

/-- The variant's assumptions, as the survey records them: communication = f2f, domain = disk, faults = crash, speeds = equal. -/
def assumptions_disk_crash_f2f : Assumptions :=
  [("communication", "f2f"), ("domain", "disk"), ("faults", "crash"), ("speeds", "equal")]

/-- **Survey result [Leonardos2023Symmetric]** (role "best"), on the variant "Disk, $k$ face-to-face robots, $f$ crash faults", under the assumptions communication = f2f, domain = disk, faults = crash, speeds = equal: - agents, memory -, time 3+2\\pi(f+1)/k.  Introductory and current best (Theorem 5). -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): .
-- The team `k` is the algorithm's prescribed team, quantified before the algorithm
-- over the source's range (2 ≤ k), as in the reviewed rows of
-- `SECTOR_TEAM_UPPER_TABLE`.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Leonardos2023Symmetric_disk_crash_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_crash_f2f) : Prop :=
  ∀ k : ℕ, 2 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (3 : ℝ) + ((((2 : ℝ) * Real.pi) * ((1 : ℝ) + (1 : ℝ))) / (k : ℝ)))

/-- **Survey lower bound [Georgiou2023OptimalCircle]** on the measure `time`: at least 1+2\\pi(f+1)/k.  Bottleneck: faulty reports.   -/
-- The precondition: Theorem 1: search bound with $f$ crash-faulty robots, hence with Byzantine ones.
-- The precondition: every point of the boundary must be visited by $f+1$ robots.
-- The precondition: wireless search bound; it holds face-to-face and for evacuation.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the team `k` (`M.team w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Georgiou2023OptimalCircle_disk_crash_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_crash_f2f) : Prop :=
  RNeedsAt M (fun w => ((M.team w : ℕ) : ℝ)) (fun w => ((M.team w : ℕ) : ℝ) ≥ (2 : ℝ)) (fun w => (1 : ℝ) + ((((2 : ℝ) * Real.pi) * ((1 : ℝ) + (1 : ℝ))) / ((M.team w : ℕ) : ℝ)))

/-- **Survey lower bound [Czyzowicz2014Evacuating]** on the measure `time`: at least 3+2\\pi/k-O(k^{-2}).  Bottleneck: unknown exit.   -/
-- The precondition: fault-free bound of $k$ face-to-face robots (setting with many face-to-face robots in the disk).
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the team `k` (`M.team w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Czyzowicz2014Evacuating_disk_crash_f2f_1 (M : Model) (hassumptions : M.assumptions = assumptions_disk_crash_f2f) : Prop :=
  ∃ C : ℝ, RNeedsAt M (fun w => ((M.team w : ℕ) : ℝ)) (fun _ => True) (fun w => (3 : ℝ) + (((2 : ℝ) * Real.pi) / ((M.team w : ℕ) : ℝ)) - C * (((M.team w : ℕ) : ℝ) ^ ((-(2 : ℝ)) : ℝ)))

-- **Survey optimality**: the measure `time` of the variant "Disk, $k$ face-to-face robots, $f$ crash faults" is gap.  Additive gap at most $2$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Tight bounds for face-to-face evacuation of the disk with crash faults.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end disk_crash_f2f

end evacuation

end Claims
