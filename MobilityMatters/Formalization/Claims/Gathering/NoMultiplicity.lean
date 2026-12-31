module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `no_multiplicity` of the family `gathering`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Gathering.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering
-- The survey's problem `gathering`: Gathering
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section no_multiplicity
-- Variant "No multiplicity detection, SSYNC".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, opacity = transparent, scheduler = ssync, team = three-plus, visibility = unlimited. -/
def assumptions_no_multiplicity : Assumptions :=
  [("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("scheduler", "ssync"), ("team", "three-plus"), ("visibility", "unlimited")]

/-- **Survey lower bound [Prencipe2007Impossibility]** on the measure `time`: at least \\text{impossible}.  Bottleneck: indistinguishable multiplicities.   -/
-- The precondition: Theorem 2: deterministic oblivious robots, no multiplicity detection.
-- The precondition: $n \\ge 2$: Prencipe proves $n \\ge 3$ (Lemmas 5 and 6) and takes $n = 2$ from Suzuki and Yamashita.
-- The precondition: SSYNC (Atom) and ASYNC (Corda).
-- The precondition: non-rigid moves, unlimited visibility, no common coordinate system.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
def obligation_lb_Prencipe2007Impossibility_no_multiplicity_0 (M : Model) (hassumptions : M.assumptions = assumptions_no_multiplicity) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "No multiplicity detection, SSYNC" is impossible.  Impossible for oblivious robots. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_colours_no_multiplicity (M : Model) (hassumptions : M.assumptions = assumptions_no_multiplicity) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `time` of the variant "No multiplicity detection, SSYNC" is impossible.  Impossible in general. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_time_no_multiplicity (M : Model) (hassumptions : M.assumptions = assumptions_no_multiplicity) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

end no_multiplicity

end gathering

end Claims
