module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `marker` of the family `map-construction`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/MapConstruction.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace map_construction
-- The survey's problem `map-construction`: Map construction
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section marker
-- Variant "One agent with a marker".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, markers = pebbles. -/
def assumptions_marker : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("markers", "pebbles")]

/-- **Survey result [Dudek1991Robotic]** (role "best"), on the variant "One agent with a marker", under the assumptions direction = undirected, dynamics = static, markers = pebbles: - agents, memory -, time O(mn).  Conditions the survey records for this result: $k\\ge1$ distinct markers; the agent sees the edges at a node in a cyclic order relative to the edge it entered by.  Introductory and current best recorded here: at most $(5+2/k)mn-3n^2$ plus lower-order moves (equation (4)); a variant that marks both ends of an unexplored edge makes $(3+4/k)mn-n^2$ plus lower-order moves. The bound counts only physical moves; the agent's computation is $O(n^2m+m^2\\log m)$. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Dudek1991Robotic_marker_0 (M : Model) (hassumptions : M.assumptions = assumptions_marker) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.edges w * M.size w)))

-- **Survey optimality**: the measure `time` of the variant "One agent with a marker" is unknown.  No lower bound recorded; [Dudek1991Robotic] reports that experiments needed 25–65% of the bound.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end marker

end map_construction

end Claims
