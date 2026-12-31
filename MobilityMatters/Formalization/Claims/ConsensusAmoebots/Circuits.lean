module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `circuits` of the family `consensus-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ConsensusAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace consensus_amoebots
-- The survey's problem `consensus-amoebots`: Consensus by particles
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section circuits
-- Variant "Reconfigurable circuits".

/-- The variant's assumptions, as the survey records them: communication = circuits, goal = binary, memory = constant, scheduler = synchronous. -/
def assumptions_circuits : Assumptions :=
  [("communication", "circuits"), ("goal", "binary"), ("memory", "constant"), ("scheduler", "synchronous")]

/-- **Survey result [Feldmann2022Coordinating]** (role "best"), on the variant "Reconfigurable circuits", under the assumptions communication = circuits, goal = binary, memory = constant, scheduler = synchronous: - agents, memory -, time O(1).  Conditions the survey records for this result: a stationary connected structure; input values from a constant set; one pin per edge suffices; no chirality.  Introductory and current best (Theorem 3.1 of the arXiv version): with input values $1, \\dots, m$, an amoebot holding value $i$ beeps on the global circuit in round $i$, and all adopt the value of the first round with a beep. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Feldmann2022Coordinating_circuits_0 (M : Model) (hassumptions : M.assumptions = assumptions_circuits) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => 1))

-- **Survey optimality**: the measure `colours` of the variant "Reconfigurable circuits" is unknown.  Not a measure in this model: amoebots have constant memory and communicate by beeps.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `time` of the variant "Reconfigurable circuits" is tight.  $O(1)$ rounds. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
-- **One half only** (repair 6, `TightnessLedger.json`): the upper half of the
-- tightness is stated, under the name `obligation_optimal_time_circuits_upper`; the lower half is NOT STATED: the survey records no lower bound on the measure `time` that the model can state.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_time_circuits_upper (M : Model) (hassumptions : M.assumptions = assumptions_circuits) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => 1))

end circuits

end consensus_amoebots

end Claims
