module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `byzantine` of the family `mutual-visibility`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/MutualVisibility.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace mutual_visibility
-- The survey's problem `mutual-visibility`: Mutual visibility
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section byzantine
-- Variant "Lights, one Byzantine robot".

/-- The variant's assumptions, as the survey records them: body = point, frames = compass, memory = lights, movement = rigid, scheduler = ssync, visibility = unlimited. -/
def assumptions_byzantine : Assumptions :=
  [("body", "point"), ("frames", "compass"), ("memory", "lights"), ("movement", "rigid"), ("scheduler", "ssync"), ("visibility", "unlimited")]

/-- **Survey lower bound [Aljohani2018Faults]** on the measure `time`: at least \\text{impossible}.  Bottleneck: indistinguishable Byzantine agents.   -/
-- The precondition: $n = 3$ with one Byzantine robot.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, ∀ w : M.World, (M.size w = 3) → ¬ M.Solves alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: `M.size` counts the distinct points of the start, while the survey's `n = 3` is three robots; and the per-instance reading is false, since three robots that start in general position already see each other; the impossibility of [Aljohani2018Faults] is stated for the team of three, the Byzantine robot being the adversary's (the fault is not among the recorded assumptions, so the model must carry it).
-- The survey's record: bound "\\text{impossible}"; preconditions "$n = 3$ with one Byzantine robot".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
-- The team class is the exact team three of the source, in the agent slot.
def obligation_lb_Aljohani2018Faults_byzantine_0 (M : Model) (hassumptions : M.assumptions = assumptions_byzantine) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.exact 3) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Lights, one Byzantine robot" is impossible.  For $n = 3$. -/
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, ∀ w : M.World, (M.size w = 3) → ¬ M.Solves alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: `M.size` counts the distinct points of the start, while the survey's `n = 3` is three robots; and the per-instance reading is false, since three robots that start in general position already see each other; the impossibility of [Aljohani2018Faults] is stated for the team of three, the Byzantine robot being the adversary's (the fault is not among the recorded assumptions, so the model must carry it).
-- The survey's record: the optimality "impossible": "For $n = 3$.".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
-- The team class is the exact team three of the source, in the agent slot.
def obligation_optimal_colours_byzantine (M : Model) (hassumptions : M.assumptions = assumptions_byzantine) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.exact 3) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `time` of the variant "Lights, one Byzantine robot" is impossible.  For $n = 3$. -/
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, ∀ w : M.World, (M.size w = 3) → ¬ M.Solves alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: `M.size` counts the distinct points of the start, while the survey's `n = 3` is three robots; and the per-instance reading is false, since three robots that start in general position already see each other; the impossibility of [Aljohani2018Faults] is stated for the team of three, the Byzantine robot being the adversary's (the fault is not among the recorded assumptions, so the model must carry it).
-- The survey's record: the optimality "impossible": "For $n = 3$.".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
-- The team class is the exact team three of the source, in the agent slot.
def obligation_optimal_time_byzantine (M : Model) (hassumptions : M.assumptions = assumptions_byzantine) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.exact 3) Bound.finite Bound.finite Bound.finite

end byzantine

end mutual_visibility

end Claims
