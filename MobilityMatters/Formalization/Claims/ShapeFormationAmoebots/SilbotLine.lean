module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `silbot_line` of the family `shape-formation-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ShapeFormationAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace shape_formation_amoebots
-- The survey's problem `shape-formation-amoebots`: Shape formation in programmable matter
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section silbot_line
-- Variant "SILBOT, full orientation".

/-- The variant's assumptions, as the survey records them: connectivity = may-disconnect, memory = oblivious, orientation = full, scheduler = weak. -/
def assumptions_silbot_line : Assumptions :=
  [("connectivity", "may-disconnect"), ("memory", "oblivious"), ("orientation", "full"), ("scheduler", "weak")]

/-- **Survey result [Navarra2023Line]** (role "best"), on the variant "SILBOT, full orientation", under the assumptions connectivity = may-disconnect, memory = oblivious, orientation = full, scheduler = weak: - agents, memory -, moves O(n^2).  Conditions the survey records for this result: 2-hop view.  Introductory and current best. -/
-- The measure is the moves (`Model.onMoves`: the model read on its move
-- measure, the expansions and contractions of all particles), not the
-- rounds.
def obligation_Navarra2023Line_silbot_line_0 (M : Model) (hassumptions : M.assumptions = assumptions_silbot_line) : Prop :=
  ClaimT M.onMoves Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w ^ 2)))

/-- **Survey result [Navarra2025Scattering]** (role "other"), on the variant "SILBOT, full orientation", under the assumptions connectivity = may-disconnect, memory = oblivious, orientation = full, scheduler = weak: - agents, memory -, moves \\text{finite}.  Journal version; adds configurations with immovable obstacles, and scattering. -/
-- The measure is the moves (`Model.onMoves`: the model read on its move
-- measure, the expansions and contractions of all particles), not the
-- rounds.
def obligation_Navarra2025Scattering_silbot_line_1 (M : Model) (hassumptions : M.assumptions = assumptions_silbot_line) : Prop :=
  ClaimT M.onMoves Bound.finite (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Derakhshandeh2015Leader]** on the measure `moves`: at least \\Omega(n^2).  Bottleneck: distance.   -/
-- The precondition: Lemma 7: a compact start of diameter at most $2\\sqrt n+2$ must become a line.
-- The precondition: holds for any algorithm.
-- The measure is the moves (`Model.onMoves`: the model read on its move
-- measure, the expansions and contractions of all particles), not the
-- rounds.
def obligation_lb_Derakhshandeh2015Leader_silbot_line_0 (M : Model) (hassumptions : M.assumptions = assumptions_silbot_line) : Prop :=
  NeedsOmegaTimeT M.onMoves (fun w => (M.size w ^ 2))

-- **Survey optimality**: the measure `moves` of the variant "SILBOT, full orientation" is tight.  $\\Theta(n^2)$ moves.
-- Not stated (reviewed optimality; hub task 316, coordinator ruling of 25 Nov 2026; kept gated by
-- the hub task 145 2b of 29 Nov 2026): the Theta(n^2) moves of [Navarra2023Line] Thm 3 (p.9)
-- combine Lemma 1 (the upper bound, O(n^2) node-to-node movements) with [Derakhshandeh2015Leader]
-- Lemma 7.  Since the 2b the model is the SILBOT engine's (2-hop view and SILBOT body, L2 and L3
-- resolved), but its move measure `work` counts expansions and contractions, while the sources count
-- movements: `Silbot.movements_le_work` carries the lower half, and the upper half over `work` needs
-- `work <= 2 * movements + n`, which is not proved (hub task 145 addendum of 29 Nov 2026).  The lower
-- half is stated and proved separately (`obligation_lb_Derakhshandeh2015Leader_silbot_line_0`, over the
-- variant's own goal: `LineWorkLower`).

-- **Survey optimality**: the measure `time` of the variant "SILBOT, full orientation" is unknown.  No round bound recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Does 1-hop visibility suffice for line formation in SILBOT [Navarra2023Line]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Which other shapes can SILBOT particles form [Navarra2023Line]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end silbot_line

end shape_formation_amoebots

end Claims
