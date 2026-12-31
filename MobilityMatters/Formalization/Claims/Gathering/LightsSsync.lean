module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `lights_ssync` of the family `gathering`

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

section lights_ssync
-- Variant "Gathering, full lights, SSYNC, no multiplicity detection".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = chirality, memory = lights, opacity = transparent, scheduler = ssync, team = three-plus, visibility = unlimited. -/
def assumptions_lights_ssync : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "chirality"), ("memory", "lights"), ("opacity", "transparent"), ("scheduler", "ssync"), ("team", "three-plus"), ("visibility", "unlimited")]

/-- **Survey result [Terai2023Gathering]** (role "best"), on the variant "Gathering, full lights, SSYNC, no multiplicity detection", under the assumptions body = point, faults = none, frames = chirality, memory = lights, opacity = transparent, scheduler = ssync, team = three-plus, visibility = unlimited: - agents, 2 colours, memory -, time \\text{finite}.  Introductory and current best (Theorem 5); non-rigid moves; a robot sees the set of colours at a point, not the number of robots. -/
def obligation_Terai2023Gathering_lights_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_lights_ssync) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Prencipe2007Impossibility]** on the measure `colours`: at least 2.  Bottleneck: indistinguishable multiplicities.   -/
-- The precondition: oblivious robots without multiplicity detection cannot gather in SSYNC (one colour).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the per-instance reading is false: robots that start at one point are gathered at once; the survey's bound is that no algorithm with fewer colours gathers from every start of the variant.
-- The survey's record: bound "2"; preconditions "oblivious robots without multiplicity detection cannot gather in SSYNC (one colour)".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Prencipe2007Impossibility_lights_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_lights_ssync) : Prop :=
  QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Gathering, full lights, SSYNC, no multiplicity detection" is tight.  Exactly 2 colours. -/
def obligation_optimal_colours_lights_ssync (M : Model) (hassumptions : M.assumptions = assumptions_lights_ssync) : Prop :=
  ColourComplexityIsT M 2 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Gathering, full lights, SSYNC, no multiplicity detection" is unknown.  Time is not analysed; only solvability.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Gathering with lights without chirality [Terai2023Gathering].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end lights_ssync

end gathering

end Claims
