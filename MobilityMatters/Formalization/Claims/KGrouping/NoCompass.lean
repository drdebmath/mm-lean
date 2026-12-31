module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `no_compass` of the family `k-grouping`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/KGrouping.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace k_grouping
-- The survey's problem `k-grouping`: k-grouping
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section no_compass
-- Variant "$k$ equal groups, no common orientation, deterministic".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, opacity = transparent, scheduler = fsync, visibility = unlimited. -/
def assumptions_no_compass : Assumptions :=
  [("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("scheduler", "fsync"), ("visibility", "unlimited")]

/-- **Survey lower bound [Efrima2009Partition]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry breaking.   -/
-- The precondition: Proposition 3.3: deterministic, $k > 1$.
-- The precondition: robots start at the vertices of a regular $n$-gon and always make the same move.
-- The precondition: holds even in FSYNC, hence in SSYNC and ASYNC.
-- The precondition: with common axes but no orientation, still unsolvable for some $n, k$ (Proposition 3.4).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, ∀ w : M.World, (1 < M.agents alg) → ¬ M.Solves alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the survey's `k` is the number of groups (a parameter of the instance, `Survey/KGrouping/Goal.lean`), not the number of robots, which the generator read as `M.agents`; and the per-instance reading is false (a start without symmetry is split into groups); the impossibility is the adversary's choice of the start ("robots start at the vertices of a regular n-gon and always make the same move"); the generic `Model` has no field for the number of groups, so the class of the instances with `1 < k` groups is a parameter `instances` of the obligation (`INSTANCE_CLASS`), which the binding supplies.
-- The survey's record: bound "\\text{impossible}"; preconditions "Proposition 3.3: deterministic, $k > 1$"; "robots start at the vertices of a regular $n$-gon and always make the same move".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the instances with more than one group, each of at least two robots: `1 < k < n`, `k ∣ n` (`KGrouping.Instance.ManyGroups`, on the instances of `Survey/KGrouping/Goal.lean`; with `k = n` the start is already a partition; the variant has no model yet, and Proposition 3.3 is proved for this class outside the generated models, `Variants.KGrouping.NoCompass.no_compass_unsolvable`).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_lb_Efrima2009Partition_no_compass_0 (M : Model) (hassumptions : M.assumptions = assumptions_no_compass) (instances : M.World → Prop) : Prop :=
  QuestionOn M instances Bound.finite Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `colours` of the variant "$k$ equal groups, no common orientation, deterministic" is tight.  No colours.
-- Not stated (reviewed optimality, hub task 270, coordinator ruling of 20 Nov 2026): the
-- upper half of ColourComplexityIs M 0 asks for one algorithm meeting the goal on every
-- admitted world, and [Efrima2009Partition] Prop 3.3 (p.1366) shows that no deterministic
-- algorithm solves Partition(n, k), k > 1, without a compass; over model_no_compass the row is
-- false (argued, not machine-checked here: a solver would contradict the PROVED lower bound
-- NoCompassRows.obligation_lb_Efrima2009Partition_no_compass_0_proved, hub task 135, on the
-- regular n-gon starts with n = 4, k = 2).  0 colours is the OBLOT assumption of the model, not
-- an optimality result (as ruled for flocking/basic, hub task 253).

/-- **Survey optimality**: the measure `time` of the variant "$k$ equal groups, no common orientation, deterministic" is impossible.  Deterministically unsolvable for $k > 1$. -/
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, ∀ w : M.World, (1 < M.agents alg) → ¬ M.Solves alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the survey's `k` is the number of groups (a parameter of the instance, `Survey/KGrouping/Goal.lean`), not the number of robots, which the generator read as `M.agents`; and the per-instance reading is false (a start without symmetry is split into groups); the impossibility is the adversary's choice of the start ("robots start at the vertices of a regular n-gon and always make the same move"); the generic `Model` has no field for the number of groups, so the class of the instances with `1 < k` groups is a parameter `instances` of the obligation (`INSTANCE_CLASS`), which the binding supplies.
-- The survey's record: the optimality "impossible": "Deterministically unsolvable for $k > 1$.".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the instances with more than one group, as for the lower bound of the variant.
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_optimal_time_no_compass (M : Model) (hassumptions : M.assumptions = assumptions_no_compass) (instances : M.World → Prop) : Prop :=
  QuestionOn M instances Bound.finite Bound.finite Bound.finite Bound.finite

end no_compass

end k_grouping

end Claims
