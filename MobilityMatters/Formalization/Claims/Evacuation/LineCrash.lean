module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_crash` of the family `evacuation`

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

section line_crash
-- Variant "Line, $2f+1$ wireless robots, $f$ crash faults".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = line, faults = crash, speeds = equal. -/
def assumptions_line_crash : Assumptions :=
  [("communication", "wireless"), ("domain", "line"), ("faults", "crash"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2021NearMajority]** (role "best"), on the variant "Line, $2f+1$ wireless robots, $f$ crash faults", under the assumptions communication = wireless, domain = line, faults = crash, speeds = equal: - agents, memory -, time \\approx 7.437.  Introductory and current best for $(3,1)$; $7.254$ for $(5,2)$ and $(7,3)$, $7.147$ for $(9,4)$, tending to $4+2\\sqrt2$ (Theorems 2.2, 3.1, 3.2). -/
-- Reviewed A4 parameter: for every prescribed team k in the stated range, choose one exact-k
-- algorithm before quantifying over admitted worlds. The bound is on real cost,
-- not the natural time ceiling or a bound depending on the world's team.
-- The variant's lower bound is a separate obligation, not part of this upper one.
-- Reviewed: [Czyzowicz2021NearMajority, Theorem 3.2]: `2f+1 = 3` robots at the model's
-- crash budget `f = 1` have competitive ratio at most `7.437011`; the survey's `≈ 7.437`
-- is rounded up at its last digit.  The note's `4 + 2√2` is the asymptotic ratio as `f`
-- grows (Theorem 2.2), not a bound for three robots, and is not stated
def obligation_Czyzowicz2021NearMajority_line_crash_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_crash) : Prop :=
  ∀ k : ℕ, k = 3 → RClaim M (Bound.exact k) Bound.finite Bound.finite (RBound.atMost ((7438 : ℝ) / 1000))

/-- **Survey lower bound [Kupavskii2018Lower]** on the measure `time`: at least \\approx 5.233.  Bottleneck: faulty reports.   -/
-- The precondition: $(k,f) = (3,1)$.
-- The precondition: inherited from search with crash faults.
-- The measure of this family is a **real** number, and the source proves the
-- bound for one team: it is stated for the algorithms of 3 robots (reviewed
-- table `LOWER_TEAM_TABLE`), as `RNeedsAt` on the instances of that team.
-- Reviewed: [Kupavskii2018Lower], inherited from search with crash faults: the bound is
-- for `(k, f) = (3, 1)` (the record's precondition), the variant's `k = 2f+1` at the
-- model's crash budget `f = 1`; the model's team is the algorithm's, so the bound is
-- stated for the algorithms of three robots (a larger team does better)
-- The survey writes the bound as an approximation (`\\approx 5.233`), so the value
-- is rounded **down** at the last digit.
def obligation_lb_Kupavskii2018Lower_line_crash_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_crash) : Prop :=
  RNeedsAt M (fun w => M.team w) (fun w => M.team w = 3) (fun _ => ((5232 : ℝ) / 1000))

-- **Survey optimality**: the measure `time` of the variant "Line, $2f+1$ wireless robots, $f$ crash faults" is gap.  Constant gap against the search lower bounds.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Tight bounds for evacuation with $k = 2f+1$ crash or Byzantine robots [Czyzowicz2021NearMajority].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end line_crash

end evacuation

end Claims
