module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `silbot_chirality` of the family `shape-formation-amoebots`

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

section silbot_chirality
-- Variant "SILBOT, chirality".

/-- The variant's assumptions, as the survey records them: connectivity = may-disconnect, memory = oblivious, orientation = chirality, scheduler = weak. -/
def assumptions_silbot_chirality : Assumptions :=
  [("connectivity", "may-disconnect"), ("memory", "oblivious"), ("orientation", "chirality"), ("scheduler", "weak")]

-- **Survey lower bound [Navarra2023Line]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry breaking.  
-- The precondition: a symmetric initial configuration.
-- The precondition: a synchronous adversary.
-- The precondition: holds even with common chirality.
-- The survey records this bound as *impossible*, under preconditions
-- the model cannot state (they restrict the claim to a sub-family or
-- a sub-case), so no proposition is stated for it; the survey's own
-- words are in the text above.

/-- **Survey optimality**: the measure `moves` of the variant "SILBOT, chirality" is impossible.  — -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_moves_silbot_chirality (M : Model) (hassumptions : M.assumptions = assumptions_silbot_chirality) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `time` of the variant "SILBOT, chirality" is impossible.  Unsolvable with chirality alone [Navarra2023Line]. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_time_silbot_chirality (M : Model) (hassumptions : M.assumptions = assumptions_silbot_chirality) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

-- **Open question of the survey**: Is line formation solvable in SILBOT when particles share just one direction instead of the full orientation [Navarra2023Line]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end silbot_chirality

end shape_formation_amoebots

end Claims
