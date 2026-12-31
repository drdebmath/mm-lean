module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fetch_two_wireless` of the family `evacuation`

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

section fetch_two_wireless
-- Variant "Disk, search-and-fetch, two wireless robots".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = disk, faults = none, goal = fetch, robots = two. -/
def assumptions_fetch_two_wireless : Assumptions :=
  [("communication", "wireless"), ("domain", "disk"), ("faults", "none"), ("goal", "fetch"), ("robots", "two")]

/-- **Survey result [Georgiou2019SearchFetch]** (role "best"), on the variant "Disk, search-and-fetch, two wireless robots", under the assumptions communication = wireless, domain = disk, faults = none, goal = fetch, robots = two: - agents, memory -, time 1+\\pi-\\alpha+4\\sin(\\alpha/2).  Introductory and current best (Theorem 2.1). -/
-- Restated by review (hub task 7301, ruling of 26 Dec 2026): [Georgiou2019SearchFetch] Theorem 2.1,
-- for every known arc distance `α ∈ [0, π]` between the treasure and the exit.  `arc` is that
-- distance; it is pinned at the source's model with two hidden points (`ROW_BINDINGS`), not at the
-- generated model, in which the treasure is the exit.
-- FALSE as stated, at `α = π` (`EvacuationRows.Fetch.not_wirelessRow`); true for `α ≤ 2π/3`.
def obligation_Georgiou2019SearchFetch_fetch_two_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_fetch_two_wireless) (arc : M.World → ℝ) : Prop :=
  ∀ α : ℝ, 0 ≤ α → α ≤ Real.pi →
      RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite)
        (fun w => arc w = α) (fun _ => 1 + Real.pi - α + 4 * Real.sin (α / 2))

-- **Survey optimality**: the measure `time` of the variant "Disk, search-and-fetch, two wireless robots" is unknown.  No lower bound is given.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Lower bounds that separate wireless from face-to-face search-and-fetch [Georgiou2019SearchFetch].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end fetch_two_wireless

end evacuation

end Claims
