module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `byzantine_ssync` of the family `gathering`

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

section byzantine_ssync
-- Variant "Byzantine faults, SSYNC".

/-- The variant's assumptions, as the survey records them: body = point, opacity = transparent, scheduler = ssync, team = three-plus, visibility = unlimited. -/
def assumptions_byzantine_ssync : Assumptions :=
  [("body", "point"), ("opacity", "transparent"), ("scheduler", "ssync"), ("team", "three-plus"), ("visibility", "unlimited")]

/-- **Survey lower bound [Agmon2006Fault]** on the measure `time`: at least \\text{impossible}.  Bottleneck: indistinguishable Byzantine agents.   -/
-- The precondition: $n = 3$, $f = 1$ (Theorem 4.4); proved for SSYNC, hence also for ASYNC, which is what the abstract states.
-- The precondition: impossible for convergence too.
-- The precondition: holds even with common chirality and multiplicity detection (the paper's model).
-- The precondition: the adversary moves the Byzantine robot to make the configurations seen by two correct robots equivalent, and stops correct robots early (non-rigid moves).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, ∀ w : M.World, (M.size w = 3) → ¬ M.Solves alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: `M.size` counts the distinct points of the start (`Assemble/Plane.lean`), while the survey's `n = 3` is three robots (the team axis is `three-plus`); and the per-instance reading is false, since three robots that start at one point are gathered; the impossibility of [Agmon2006Fault] (Theorem 4.4) is the adversary's (Byzantine moves, schedule), stated for the team of three -- the class of `optimal_colours` (`QUESTION_ON`).
-- The survey's record: bound "\\text{impossible}"; preconditions "$n = 3$, $f = 1$ (Theorem 4.4); proved for SSYNC, hence also for ASYNC, which is what the abstract states"; "impossible for convergence too".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
-- Reviewed result-specific claim scope: only admitted instances with team = 3 are in scope;
-- the scope is fixed by `SCOPED_QUESTION` in `scripts/formalize.py`, not supplied by the program.
-- This is a scoped form of the same survey impossibility, not a new independent result.
-- The team class is the exact team of the source, in the agent slot.
def obligation_lb_Agmon2006Fault_byzantine_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_byzantine_ssync) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.exact 3) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Byzantine faults, SSYNC" is impossible.  Impossible. -/
-- The survey records this impossibility for a class of instances that the axes
-- of the variant do not fix: the lower bound of the variant [Agmon2006Fault] has the precondition "$n = 3$, $f = 1$ (Theorem 4.4)", and the optimality of the time reads "Impossible for $n=3$, $f=1$".
-- It is stated on that class (`QuestionOn`, from the table `QUESTION_ON` of
-- `scripts/formalize.py`): among the algorithms that admit an instance of the
-- class, none meets the goal in every instance of the class it admits.  The
-- plain `Question` does not state it: the team axis of the variant is `three-plus`, and the survey records the impossibility for three robots only; the Byzantine fault (`f = 1`) is not among the recorded assumptions of the variant, so the model must carry it.
-- A proof counts only with a witness that the class is inhabited
-- (`QuestionOn.Inhabited`) and that the model is not degenerate (see `QuestionOn`).
-- Reviewed result-specific claim scope: only admitted instances with team = 3 are in scope;
-- the scope is fixed by `SCOPED_QUESTION` in `scripts/formalize.py`, not supplied by the program.
-- This is a scoped form of the same survey impossibility, not a new independent result.
-- The team class is the exact team of the source, in the agent slot.
def obligation_optimal_colours_byzantine_ssync (M : Model) (hassumptions : M.assumptions = assumptions_byzantine_ssync) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.exact 3) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `time` of the variant "Byzantine faults, SSYNC" is impossible.  Impossible for $n=3$, $f=1$. -/
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, ∀ w : M.World, (M.size w = 3) → ¬ M.Solves alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: `M.size` counts the distinct points of the start (`Assemble/Plane.lean`), while the survey's `n = 3` is three robots (the team axis is `three-plus`); and the per-instance reading is false, since three robots that start at one point are gathered; the impossibility of [Agmon2006Fault] (Theorem 4.4) is the adversary's (Byzantine moves, schedule), stated for the team of three -- the class of `optimal_colours` (`QUESTION_ON`).
-- The survey's record: the optimality "impossible": "Impossible for $n=3$, $f=1$.".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
-- Reviewed result-specific claim scope: only admitted instances with team = 3 are in scope;
-- the scope is fixed by `SCOPED_QUESTION` in `scripts/formalize.py`, not supplied by the program.
-- This is a scoped form of the same survey impossibility, not a new independent result.
-- The team class is the exact team of the source, in the agent slot.
def obligation_optimal_time_byzantine_ssync (M : Model) (hassumptions : M.assumptions = assumptions_byzantine_ssync) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.exact 3) Bound.finite Bound.finite Bound.finite

end byzantine_ssync

end gathering

end Claims
