module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fetch_two_f2f` of the family `evacuation`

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

section fetch_two_f2f
-- Variant "Disk, search-and-fetch, two face-to-face robots".

/-- The variant's assumptions, as the survey records them: domain = disk, faults = none, goal = fetch, robots = two. -/
def assumptions_fetch_two_f2f : Assumptions :=
  [("domain", "disk"), ("faults", "none"), ("goal", "fetch"), ("robots", "two")]

/-- **Survey result [Georgiou2019SearchFetch]** (role "best"), on the variant "Disk, search-and-fetch, two face-to-face robots", under the assumptions domain = disk, faults = none, goal = fetch, robots = two: - agents, memory -, time 1+\\pi-\\alpha/2+3\\sin(\\alpha/2).  Introductory and current best (Theorem 3.1). -/
-- Restated by review (hub task 7301, ruling of 26 Dec 2026): [Georgiou2019SearchFetch] Theorem 3.1,
-- for every known arc distance `α ∈ [0, π]` between the treasure and the exit.  `arc` is that
-- distance; it is pinned at the source's model with two hidden points (`ROW_BINDINGS`), not at the
-- generated model, in which the treasure is the exit.
def obligation_Georgiou2019SearchFetch_fetch_two_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_fetch_two_f2f) (arc : M.World → ℝ) : Prop :=
  ∀ α : ℝ, 0 ≤ α → α ≤ Real.pi →
      RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite)
        (fun w => arc w = α) (fun _ => 1 + Real.pi - α / 2 + 3 * Real.sin (α / 2))

-- **Survey lower bound [Georgiou2019SearchFetch]** on the measure `time`: at least 1+\\pi/3+4\\sin(\\alpha/2).  Bottleneck: unknown exit.  
-- The precondition: Theorem 4.1.
-- The precondition: $\\alpha \\le 2\\pi/3$; $1+\\pi/3+2\\sin\\alpha+2\\sin(\\alpha/2)$ for larger $\\alpha$.
-- Not stated in the real parameters (reviewed table `REAL_PARAM_VARIANTS`):
-- the value is written with `α`, an angle of the source's analysis
-- [Georgiou2019SearchFetch]; it is not a parameter that the model's instance carries
-- The bound 1+\\pi/3+4\\sin(\\alpha/2) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `time` of the variant "Disk, search-and-fetch, two face-to-face robots" is gap.  Constant gap.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

end fetch_two_f2f

end evacuation

end Claims
