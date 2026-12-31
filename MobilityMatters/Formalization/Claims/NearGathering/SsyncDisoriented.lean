module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ssync_disoriented` of the family `near-gathering`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/NearGathering.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace near_gathering
-- The survey's problem `near-gathering`: Near-gathering
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section ssync_disoriented
-- Variant "SSYNC, limited visibility, disoriented".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, opacity = transparent, scheduler = ssync. -/
def assumptions_ssync_disoriented : Assumptions :=
  [("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("scheduler", "ssync")]

/-- **Survey result [Castenow2022Unifying]** (role "best"), on the variant "SSYNC, limited visibility, disoriented", under the assumptions body = point, faults = none, opacity = transparent, scheduler = ssync: - agents, 0 colours, memory -, time O(\\Delta_0^2).  Theorem 18; first near-gathering protocols for disoriented robots. -/
-- Restated by review (coordinator, 27 Dec 2026): the time is `O(Δ₀²)` epochs ([Castenow2022Unifying] Theorem 18, p. 23:13).
-- `delta0` is the diameter of the start in units of the connectivity range `1`, rounded up, pinned at the
-- model (`ROW_BINDINGS`).  The row asks for one protocol; Theorem 18 speaks of every λ-contracting one.
def obligation_Castenow2022Unifying_ssync_disoriented_0 (M : Model) (hassumptions : M.assumptions = assumptions_ssync_disoriented) (delta0 : M.World → ℕ) : Prop :=
  Claim M (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.bigO (fun w => delta0 w ^ 2))

-- **Survey lower bound [Castenow2022Unifying]** on the measure `time`: at least \\Omega(\\Delta_0^2).  Bottleneck: locality.  
-- The precondition: only for $\\lambda$-contracting protocols.
-- The bound \\Omega(\\Delta_0^2) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

/-- **Survey optimality**: the measure `colours` of the variant "SSYNC, limited visibility, disoriented" is tight.  No colours. -/
def obligation_optimal_colours_ssync_disoriented (M : Model) (hassumptions : M.assumptions = assumptions_ssync_disoriented) : Prop :=
  ColourComplexityIs M 0

-- **Survey optimality**: the measure `time` of the variant "SSYNC, limited visibility, disoriented" is tight.  Within contracting protocols.
-- The survey does not record a value for this measure that the model can
-- state, so no proposition is stated for it; the survey's own words are in
-- the text above.

-- **Open question of the survey**: Near-gathering in $O(\\Delta_0)$ epochs?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end ssync_disoriented

end near_gathering

end Claims
