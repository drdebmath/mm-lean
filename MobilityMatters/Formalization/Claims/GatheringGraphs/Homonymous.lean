module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `homonymous` of the family `gathering-graphs`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/GatheringGraphs.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering_graphs
-- The survey's problem `gathering-graphs`: Gathering in graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section homonymous
-- Variant "Homonymous agents".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, ids = homonymous, timing = sync. -/
def assumptions_homonymous : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("ids", "homonymous"), ("timing", "sync")]

-- **Survey result [Devismes2026Homonymous]** (role "best"), on the variant "Homonymous agents", under the assumptions direction = undirected, dynamics = static, faults = none, ids = homonymous, timing = sync: - agents, memory -, time \\text{poly}(n,\\log\\lambda).  Conditions the survey records for this result: $O(\\log\\log\\log L)$ bits of common knowledge.  Introductory and current best; $\\lambda$ is the smallest label, $L$ the largest.
-- Not stated (hub task 265, coordinator ruling of 23 Nov 2026).  The generated model
-- (`Survey/GatheringGraphs/Models/<Variant>.lean`) reads termination `.return`, which selects
-- `Gathers`: a one-round meeting, with no detection, no halting and no declaration; and the
-- start `.delay` supplies no dormant agent and no wake-on-visit (FSYNC, every agent active from
-- round 0).  The model has no message exchange at meetings (`communication := .none`) and no
-- knowledge or advice input.
-- [Devismes2026Homonymous] Thm 3.1 (p.10): a team is gatherable iff the gcd of the label
-- multiplicities is 1; Thm 4.1 (p.37): with the common advice "binary representation of
-- ceil(log log(mu + 1))" (mu the largest multiplicity), gathering with simultaneous
-- declaration in time polynomial in n and the bit length of the smallest label lambda.
-- The model has no advice, no gcd = 1 class, and `labelSpace` default `.team`
-- (GraphAgents/Core.lean) gives identifiers < k, not arbitrary positive labels, so the
-- smallest label is not measurable (GA-labelspace-default); the generic row also drops the
-- polynomial for `Bound.finite`.  Survey correction (coordinator batch): the advice
-- parameter is ceil(log log(mu + 1)), not L.

-- **Survey optimality**: the measure `team` of the variant "Homonymous agents" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Homonymous agents" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end homonymous

end gathering_graphs

end Claims
