module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fcom_ssync` of the family `gathering`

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

section fcom_ssync
-- Variant "Gathering, external light (FCOM), SSYNC, rigid".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = chirality, memory = fcom, movement = rigid, opacity = transparent, scheduler = ssync, team = three-plus, visibility = unlimited. -/
def assumptions_fcom_ssync : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "chirality"), ("memory", "fcom"), ("movement", "rigid"), ("opacity", "transparent"), ("scheduler", "ssync"), ("team", "three-plus"), ("visibility", "unlimited")]

/-- **Survey result [Terai2023Gathering]** (role "best"), on the variant "Gathering, external light (FCOM), SSYNC, rigid", under the assumptions body = point, faults = none, frames = chirality, memory = fcom, movement = rigid, opacity = transparent, scheduler = ssync, team = three-plus, visibility = unlimited: - agents, 3 colours, memory -, time \\text{finite}.  Introductory and current best (Theorem 6). With local awareness 2 colours suffice (Theorem 7), and local awareness cannot be dropped (Theorem 2(2) of [Otaka2026TwoState]). -/
def obligation_Terai2023Gathering_fcom_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_fcom_ssync) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Otaka2026TwoState]** on the measure `colours`: at least 3.  Bottleneck: memory.   -/
-- The precondition: Theorem 2(1).
-- The precondition: without seeing the robots at its own point.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the per-instance reading is false: robots that start at one point are gathered at once; the survey's bound is that no algorithm with fewer colours gathers from every start of the variant; the precondition "without seeing the robots at its own point" is a precondition on the view, which the model must carry ("With local awareness 2 colours suffice").
-- The survey's record: bound "3"; preconditions "Theorem 2(1)"; "without seeing the robots at its own point".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Otaka2026TwoState_fcom_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_fcom_ssync) : Prop :=
  QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Gathering, external light (FCOM), SSYNC, rigid" is tight.  Exactly 3 colours. -/
def obligation_optimal_colours_fcom_ssync (M : Model) (hassumptions : M.assumptions = assumptions_fcom_ssync) : Prop :=
  ColourComplexityIsT M 3 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Gathering, external light (FCOM), SSYNC, rigid" is unknown.  Time is not analysed; only solvability.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Gathering with external lights in ASYNC [Otaka2026TwoState].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end fcom_ssync

end gathering

end Claims
