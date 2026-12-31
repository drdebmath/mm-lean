module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `byzantine_whiteboards` of the family `black-hole-search`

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

section byzantine_whiteboards
-- Variant "Byzantine companions, whiteboards, no map".

/-- The variant's assumptions, as the survey records them: appearance = initial, direction = undirected, dynamics = static, faults = weak-byzantine, marking = whiteboards, timing = sync. -/
def assumptions_byzantine_whiteboards : Assumptions :=
  [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "weak-byzantine"), ("marking", "whiteboards"), ("timing", "sync")]

-- **Survey result [DiLuna2025Byzantine]** (role "best"), on the variant "Byzantine companions, whiteboards, no map", under the assumptions appearance = initial, direction = undirected, dynamics = static, faults = weak-byzantine, marking = whiteboards, timing = sync: (f+1)(\\Delta+1) agents, memory -, time O(m+f).  With face-to-face communication instead: $(f+1)(\\Delta+1)+3f+1$ agents, $O(mn+f)$ rounds.
-- Not stated (reviewed result, hub task 170, coordinator ruling of 18 Nov 2026): no model.
-- [DiLuna2025Byzantine] Thm 3 (p.358): "Algorithm WhiteboardWithoutMap correctly identifies the
-- black hole in O(m+f) rounds using (f+1)(Δ+1) agents" (p.353 writes O(m+n+f), equal since
-- m >= n-1); the note's face-to-face variant is Thm 5 (p.360): O(mn + f) rounds with
-- (f+1)(Δ+1)+3f+1 agents.  Agents have no map.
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

-- **Survey optimality**: the measure `agents` of the variant "Byzantine companions, whiteboards, no map" is near.  Asymptotically optimal.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Byzantine companions, whiteboards, no map" is unknown.  No time lower bound recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end byzantine_whiteboards

end black_hole_search

end Claims
