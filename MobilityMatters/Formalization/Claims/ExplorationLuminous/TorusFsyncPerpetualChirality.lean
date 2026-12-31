module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `torus_fsync_perpetual_chirality` of the family `exploration-luminous`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ExplorationLuminous.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration_luminous
-- The survey's problem `exploration-luminous`: Exploration by luminous robots
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section torus_fsync_perpetual_chirality
-- Variant "Tori, FSYNC, perpetual, chirality, $\\varphi = 1$".

/-- The variant's assumptions, as the survey records them: chirality = common, direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = torus, scheduler = fsync. -/
def assumptions_torus_fsync_perpetual_chirality : Assumptions :=
  [("chirality", "common"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "perpetual"), ("memory", "lights"), ("network", "torus"), ("scheduler", "fsync")]

/-- **Survey result [Darwich2023Torus]** (role "best"), on the variant "Tori, FSYNC, perpetual, chirality, $\\varphi = 1$", under the assumptions chirality = common, direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = torus, scheduler = fsync: 3 agents, 2 colours, memory -, time -.  Conditions the survey records for this result: exclusive: no two robots ever share a node or traverse an edge together; opaque robots; torus with both sides at least $k\\varphi + 1$.  Introductory and current best (algorithm $A_1$). One robot more than on grids, which have walls to turn at. -/
def obligation_Darwich2023Torus_torus_fsync_perpetual_chirality_0 (M : Model) (hassumptions : M.assumptions = assumptions_torus_fsync_perpetual_chirality) : Prop :=
  Claim M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Darwich2023Torus]** on the measure `agents`: at least 3.  Bottleneck: symmetry breaking.   -/
-- The precondition: two robots, any finite colours and $\\varphi$, even with chirality (Theorem 1).
-- The precondition: two robots that travel together follow an integer vector, which fails on tori whose sides are multiples of its components.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the adversary chooses the torus ("two robots that travel together follow an integer vector, which fails on tori whose sides are multiples of its components"), so the argument picks a torus for the algorithm, and the per-instance reading claims the failure on every torus; the survey's bound is the variant's.
-- The survey's record: bound "3"; preconditions "two robots, any finite colours and $\\varphi$, even with chirality (Theorem 1)"; "two robots that travel together follow an integer vector, which fails on tori whose sides are multiples of its components".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Darwich2023Torus_torus_fsync_perpetual_chirality_0 (M : Model) (hassumptions : M.assumptions = assumptions_torus_fsync_perpetual_chirality) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Darwich2023Torus]** on the measure `colours`: at least 2.  Bottleneck: symmetry breaking.   -/
-- The precondition: three oblivious robots, any finite $\\varphi$ (Theorem 2).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the survey's colour bound is for the team of its precondition, not for every team (the variant's other results use more robots and fewer colours), and the adversary chooses the instance, so the per-instance reading over every team is false; the bound is stated for that team, uniformly.
-- The survey's record: bound "2"; preconditions "three oblivious robots, any finite $\\varphi$ (Theorem 2)".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Darwich2023Torus_torus_fsync_perpetual_chirality_1 (M : Model) (hassumptions : M.assumptions = assumptions_torus_fsync_perpetual_chirality) : Prop :=
  QuestionOn M (fun _ => True) (Bound.exact 3) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Tori, FSYNC, perpetual, chirality, $\\varphi = 1$" is tight.  Three. -/
def obligation_optimal_agents_torus_fsync_perpetual_chirality (M : Model) (hassumptions : M.assumptions = assumptions_torus_fsync_perpetual_chirality) : Prop :=
  AgentComplexityIs M 3

/-- **Survey optimality**: the measure `colours` of the variant "Tori, FSYNC, perpetual, chirality, $\\varphi = 1$" is tight.  Two. -/
-- The survey's note gives the number of colours for a team of 3 robots
-- ("Two"), so the tightness is stated for that team: 3 robots with 2
-- colours meet the goal in every instance they admit, and no algorithm of
-- that team with fewer colours meets it in every admitted instance.
def obligation_optimal_colours_torus_fsync_perpetual_chirality (M : Model) (hassumptions : M.assumptions = assumptions_torus_fsync_perpetual_chirality) : Prop :=
  Claim M (Bound.exact 3) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite ∧ QuestionOn M (fun _ => True) (Bound.exact 3) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

end torus_fsync_perpetual_chirality

end exploration_luminous

end Claims
