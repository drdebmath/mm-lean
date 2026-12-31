module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `two_ssync` of the family `gathering`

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

section two_ssync
-- Variant "Two robots, SSYNC".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, opacity = transparent, scheduler = ssync, team = two, visibility = unlimited. -/
def assumptions_two_ssync : Assumptions :=
  [("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("scheduler", "ssync"), ("team", "two"), ("visibility", "unlimited")]

/-- **Survey lower bound [Flocchini2016Constant]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry.   -/
-- The precondition: $n = 2$, oblivious.
-- The precondition: without additional assumptions, already in SSYNC.
-- The precondition: first shown by [Suzuki1999Formation] (Theorem 3.1), in a model with common handedness and moves that reach their computed destination, so it holds without these.
-- Audit of 24 Oct (`PER_INSTANCE_OK` of `scripts/formalize.py`): the statement
-- is per instance -- every algorithm within the bound fails in every admitted
-- instance of the class -- and that is the survey's claim here: the survey's impossibility is per instance: two oblivious robots at two distinct points never gather under SSYNC, whatever the start ([Suzuki1999Formation], Theorem 3.1; the variant fixes the team at two, so `M.size w = 2` -- two distinct points -- is the class of the starts that are not gathered); proved per instance (`Gathering.Proofs`).
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
def obligation_lb_Flocchini2016Constant_two_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_ssync) : Prop :=
  ∀ alg : M.Algo, ∀ w : M.World, (M.size w = 2) → ¬ M.Solves alg w

/-- **Survey optimality**: the measure `colours` of the variant "Two robots, SSYNC" is impossible.  Oblivious robots cannot do it; see the luminous variant. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_colours_two_ssync (M : Model) (hassumptions : M.assumptions = assumptions_two_ssync) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `time` of the variant "Two robots, SSYNC" is impossible.  Impossible. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_time_two_ssync (M : Model) (hassumptions : M.assumptions = assumptions_two_ssync) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

end two_ssync

end gathering

end Claims
