module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `space` of the family `hybrid-shape-formation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/HybridShapeFormation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace hybrid_shape_formation
-- The survey's problem `hybrid-shape-formation`: Shape formation by hybrid programmable matter
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section space
-- Variant "Three-dimensional".

/-- The variant's assumptions, as the survey records them: space = 3d. -/
def assumptions_space : Assumptions :=
  [("space", "3d")]

-- **Survey result [Hinnenthal2024Shape3D]** (role "best"), on the variant "Three-dimensional", under the assumptions space = 3d: - agents, memory -, time O(n^3).  Conditions the survey records for this result: the agent starts carrying a tile; a consistent compass; the agent may pass through tiles.  Introductory and current best (Theorem 14); matches the prior runtime of 3D line formation.
-- Not stated (reviewed result, hub task 133): there is no engine for the face-centred cubic lattice.
-- [Hinnenthal2024Shape3D] sect. 1.3 (p.4): a single active agent on passive rhombic dodecahedral
-- tiles of the fcc lattice (12 neighbours); sect. 1.4 (p.5): the agent initially carries a tile
-- and forms some icicle, terminating; Theorem 14: O(n^3) steps.  `model_space` is the planar
-- amoebot engine whose goal input is `Space.ThreeD.meaning.planar := False`, so it admits no
-- instance and the row is refutable (scratch `space_claimT_false`, ownscratch/t133/Sanity.lean).
-- Needs a hybrid engine on the fcc lattice and an icicle goal (follow-up of task 133).

-- **Survey optimality**: the measure `time` of the variant "Three-dimensional" is unknown.  No lower bound recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end space

end hybrid_shape_formation

end Claims
