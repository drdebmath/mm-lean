module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `byzantine` of the family `black-hole-search`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/BlackHoleSearch.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace black_hole_search
-- The survey's problem `black-hole-search`: Black hole search
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section byzantine
-- Variant "Byzantine companions, with a map".

/-- The variant's assumptions, as the survey records them: appearance = initial, direction = undirected, dynamics = static, faults = weak-byzantine, knowledge = map, timing = sync. -/
def assumptions_byzantine : Assumptions :=
  [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "weak-byzantine"), ("knowledge", "map"), ("timing", "sync")]

-- **Survey result [DiLuna2025Byzantine]** (role "best"), on the variant "Byzantine companions, with a map", under the assumptions appearance = initial, direction = undirected, dynamics = static, faults = weak-byzantine, knowledge = map, timing = sync: 2f+2 agents, memory -, time O(n+f).  Introductory and current best; also with face-to-face communication. The agent counts are asymptotically optimal.
-- Not stated (reviewed result, hub task 170, coordinator ruling of 18 Nov 2026): no model.
-- [DiLuna2025Byzantine] Thm 2 (p.357): "Algorithm WhiteboardMap correctly identifies the black
-- hole in O(n + f) rounds using 2f + 2 agents"; Thm 4 (p.359, ProbeMap): the same bounds with
-- face-to-face communication, the variant's reading (no marking recorded).  Agents have a map.
-- The black-hole engine has no Byzantine agents: the assembler's axis `faults` has the value
-- `none` only (`BLACKHOLE_AXES`, `scripts/generate_models.py`), so the variant has no model
-- (`Survey/BlackHoleSearch/Models.lean`, list of variants with no model), and the generated
-- `Claim M .finite .finite .finite .finite` over an abstract `M` dropped both of the survey's
-- bounds: no weaker proposition is stated in its place.
-- Source model ([DiLuna2025Byzantine] sect. II, pp. 354-355), for a future engine: an anonymous
-- port-labelled graph with G - {BH} connected (not 2-connected); k co-located agents with
-- unforgeable identifiers in synchronous rounds, up to f of them weakly Byzantine (controlled by
-- the adversary, unable to fake identifiers, immune to the black hole); goal: some good agent
-- survives and every surviving good agent knows each link leading to the black hole; time =
-- rounds.  Needs an engine extension with weak-Byzantine agents and f as a parameter of the
-- class (follow-up of hub task 170).

-- **Survey optimality**: the measure `agents` of the variant "Byzantine companions, with a map" is near.  Asymptotically optimal.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Byzantine companions, with a map" is unknown.  No time lower bound recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end byzantine

end black_hole_search

end Claims
