module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fcom_sequential` of the family `gathering`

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

section fcom_sequential
-- Variant "Gathering, external light, sequential scheduler".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, memory = fcom, opacity = transparent, scheduler = sequential, team = three-plus, visibility = unlimited. -/
def assumptions_fcom_sequential : Assumptions :=
  [("body", "point"), ("faults", "none"), ("memory", "fcom"), ("opacity", "transparent"), ("scheduler", "sequential"), ("team", "three-plus"), ("visibility", "unlimited")]

/-- **Survey result [Terai2023Gathering]** (role "best"), on the variant "Gathering, external light, sequential scheduler", under the assumptions body = point, faults = none, memory = fcom, opacity = transparent, scheduler = sequential, team = three-plus, visibility = unlimited: - agents, 2 colours, memory -, time \\text{finite}.  Introductory and current best (Theorem 9); non-rigid moves. With internal lights and a round-robin scheduler, 2 colours suffice with rigid moves (Theorem 10). -/
def obligation_Terai2023Gathering_fcom_sequential_0 (M : Model) (hassumptions : M.assumptions = assumptions_fcom_sequential) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Terai2023Gathering]** on the measure `colours`: at least 2.  Bottleneck: memory.   -/
-- The precondition: oblivious robots cannot gather under this scheduler.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the per-instance reading is false: robots that start at one point are gathered at once; the survey's bound is that no algorithm with fewer colours gathers from every start of the variant.
-- The survey's record: bound "2"; preconditions "oblivious robots cannot gather under this scheduler".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Terai2023Gathering_fcom_sequential_0 (M : Model) (hassumptions : M.assumptions = assumptions_fcom_sequential) : Prop :=
  QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Gathering, external light, sequential scheduler" is tight.  Exactly 2 colours. -/
def obligation_optimal_colours_fcom_sequential (M : Model) (hassumptions : M.assumptions = assumptions_fcom_sequential) : Prop :=
  ColourComplexityIsT M 2 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Gathering, external light, sequential scheduler" is unknown.  Time is not analysed; only solvability.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end fcom_sequential

end gathering

end Claims
