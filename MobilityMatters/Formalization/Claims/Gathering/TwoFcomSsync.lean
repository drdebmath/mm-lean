module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Programs

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `two_fcom_ssync` of the family `gathering`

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

section two_fcom_ssync
-- Variant "Rendezvous, external light (FCOM), SSYNC".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, memory = fcom, opacity = transparent, scheduler = ssync, team = two, visibility = unlimited. -/
def assumptions_two_fcom_ssync : Assumptions :=
  [("body", "point"), ("faults", "none"), ("memory", "fcom"), ("opacity", "transparent"), ("scheduler", "ssync"), ("team", "two"), ("visibility", "unlimited")]

/-- **Survey result [Flocchini2016Constant]** (role "best"), on the variant "Rendezvous, external light (FCOM), SSYNC", under the assumptions body = point, faults = none, memory = fcom, opacity = transparent, scheduler = ssync, team = two, visibility = unlimited: - agents, 3 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: class L: the destination is a point on the segment to the other robot and depends only on the colours.  Introductory and current best (Theorem 16): self-stabilizing, non-rigid moves, no common unit. -/
def obligation_Flocchini2016Constant_two_fcom_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_fcom_ssync) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Otaka2026TwoState]** on the measure `colours`: at least 3.  Bottleneck: memory.   -/
-- The precondition: Theorem 1: 2 colours are impossible for external lights, for every $n \\ge 2$.
-- The precondition: holds even with rigid moves, chirality and a common unit.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the per-instance reading is false: robots that start at one point are gathered at once; the survey's bound is that no algorithm with fewer colours gathers from every start of the variant.
-- The survey's record: bound "3"; preconditions "Theorem 1: 2 colours are impossible for external lights, for every $n \\ge 2$"; "holds even with rigid moves, chirality and a common unit".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Otaka2026TwoState_two_fcom_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_fcom_ssync) : Prop :=
  QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite

/-- **Survey lower bound [Okumura2023External]** on the measure `colours`: at least 3.  Bottleneck: memory.   -/
-- The precondition: Theorem 8: for colour-only (class L) algorithms, rigid SSYNC.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the per-instance reading is false: robots that start at one point are gathered at once; the survey's bound is that no algorithm with fewer colours gathers from every start of the variant; the precondition "colour-only (class L) algorithms" is a precondition on the algorithm, which the model must carry.
-- The survey's record: bound "3"; preconditions "Theorem 8: for colour-only (class L) algorithms, rigid SSYNC".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
-- The precondition on the **programs** (reviewed table `PROGRAM_CLASS`):
-- the obligation is stated over `M.onPrograms programs`, the programs of the class only.
-- The class: the colour-only class `L` of [Okumura2023External] (`TwoRobotNormalised.ClassL`: the destination is `own + λ(c) • (other − own)`, `λ` a function of the other robot's colour only); the booked proof holds for every class (`QuestionOnT.onPrograms`), and the class has a solver (`TwoRobotNormalised.classL_met`, Algorithm 3 of [Flocchini2016Constant]).
-- A restricted lower bound counts only with a solver in the class
-- (`Model.ProgramsMet`).
def obligation_lb_Okumura2023External_two_fcom_ssync_1 (M : Model) (hassumptions : M.assumptions = assumptions_two_fcom_ssync) (programs : M.Algo → Prop) : Prop :=
  QuestionOnT (M.onPrograms programs) (fun _ => True) Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Rendezvous, external light (FCOM), SSYNC" is tight.  Exactly 3 colours. -/
def obligation_optimal_colours_two_fcom_ssync (M : Model) (hassumptions : M.assumptions = assumptions_two_fcom_ssync) : Prop :=
  ColourComplexityIsT M 3 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Rendezvous, external light (FCOM), SSYNC" is unknown.  Time is not analysed; only solvability.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end two_fcom_ssync

end gathering

end Claims
