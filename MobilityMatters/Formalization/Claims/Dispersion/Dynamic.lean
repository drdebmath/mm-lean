module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic` of the family `dispersion`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Dispersion.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace dispersion
-- The survey's problem `dispersion`: Dispersion
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section dynamic
-- Variant "Dynamic graphs (1-interval connected)".

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = 1-interval, faults = none, ids = unique, timing = sync. -/
def assumptions_dynamic : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "1-interval"), ("faults", "none"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey lower bound [Kshemkalyani2020Dynamic]** on the measure `time`: at least \\text{impossible}.  Bottleneck: adversarial edge changes.  For $k \\ge 5$ with local communication, even with 1-neighbourhood knowledge and unbounded memory. Also impossible for $k \\ge 3$ without 1-neighbourhood knowledge, even with global communication. $\\Omega(k)$ rounds where solvable. -/
-- The precondition: $k \\ge 5$.
-- The precondition: deterministic.
-- The precondition: local communication.
-- The precondition: holds even with 1-neighbourhood knowledge and unbounded memory.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, ∀ w : M.World, (5 ≤ M.agents alg) → ¬ M.Solves alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the per-instance reading is false: five agents that start on five distinct nodes are dispersed at once; the impossibility of [Kshemkalyani2020Dynamic] (Theorem 1) is the adversary's choice of the start and of the graph sequence, for every team of at least five agents -- the class of the optimality rows of the variant (`QUESTION_ON`).
-- The survey's record: bound "\\text{impossible}"; preconditions "$k \\ge 5$"; "deterministic".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
-- The source's k ≥ 5 is the team class: no program disperses every team of at least 5.
def obligation_lb_Kshemkalyani2020Dynamic_dynamic_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.atLeast (fun _ => 5)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Kshemkalyani2020Dynamic]** on the measure `memory`: at least \\text{impossible}.  Bottleneck: adversarial edge changes.   -/
-- The precondition: $k \\ge 5$.
-- The precondition: deterministic.
-- The precondition: local communication.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, ∀ w : M.World, (5 ≤ M.agents alg) → ¬ M.Solves alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the per-instance reading is false: five agents that start on five distinct nodes are dispersed at once; the impossibility of [Kshemkalyani2020Dynamic] (Theorem 1) is the adversary's choice of the start and of the graph sequence, for every team of at least five agents -- the class of the optimality rows of the variant (`QUESTION_ON`).
-- The survey's record: bound "\\text{impossible}"; preconditions "$k \\ge 5$"; "deterministic".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
-- The source's k ≥ 5 is the team class: no program disperses every team of at least 5.
def obligation_lb_Kshemkalyani2020Dynamic_dynamic_1 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.atLeast (fun _ => 5)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `memory` of the variant "Dynamic graphs (1-interval connected)" is impossible.   -/
-- The survey records this impossibility for a class of instances that the axes
-- of the variant do not fix: the two lower bounds of the variant [Kshemkalyani2020Dynamic] have the precondition "$k \\ge 5$" ("For $k \\ge 5$ with local communication, even with 1-neighbourhood knowledge and unbounded memory").
-- It is stated on that class (`QuestionOn`, from the table `QUESTION_ON` of
-- `scripts/formalize.py`): among the algorithms that admit an instance of the
-- class, none meets the goal in every instance of the class it admits.  The
-- plain `Question` does not state it: the axes of the variant (`count = k-le-n`) admit the team of one, and one agent is always dispersed (`assemble_dispersion_one_agent_solver`).
-- A proof counts only with a witness that the class is inhabited
-- (`QuestionOn.Inhabited`) and that the model is not degenerate (see `QuestionOn`).
-- The source's k ≥ 5 is the team class: no program disperses every team of at least 5.
def obligation_optimal_memory_dynamic (M : Model) (hassumptions : M.assumptions = assumptions_dynamic) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.atLeast (fun _ => 5)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `time` of the variant "Dynamic graphs (1-interval connected)" is impossible.  Local communication is not enough; see the global-communication branch. -/
-- The survey records this impossibility for a class of instances that the axes
-- of the variant do not fix: the two lower bounds of the variant [Kshemkalyani2020Dynamic] have the precondition "$k \\ge 5$" ("For $k \\ge 5$ with local communication, even with 1-neighbourhood knowledge and unbounded memory").
-- It is stated on that class (`QuestionOn`, from the table `QUESTION_ON` of
-- `scripts/formalize.py`): among the algorithms that admit an instance of the
-- class, none meets the goal in every instance of the class it admits.  The
-- plain `Question` does not state it: the axes of the variant (`count = k-le-n`) admit the team of one, and one agent is always dispersed (`assemble_dispersion_one_agent_solver`).
-- A proof counts only with a witness that the class is inhabited
-- (`QuestionOn.Inhabited`) and that the model is not degenerate (see `QuestionOn`).
-- The source's k ≥ 5 is the team class: no program disperses every team of at least 5.
def obligation_optimal_time_dynamic (M : Model) (hassumptions : M.assumptions = assumptions_dynamic) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.atLeast (fun _ => 5)) Bound.finite Bound.finite Bound.finite

-- **Open question of the survey**: Which combination of communication range and visibility is **necessary** for dispersion on $T$-interval connected graphs with $T > 1$, where the impossibility proof for $T = 1$ does not apply? [Saxena2025PathConnected]
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Dynamic graphs with a bounded number of missing edges per round: [Saxena2025Balanced] gives impossibilities on 1-bounded 1-interval connected graphs for several weaker communication and visibility combinations and an $O(k)$ algorithm with global communication and 1-hop visibility; the local-communication case with few missing edges is not settled.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end dynamic

end dispersion

end Claims
