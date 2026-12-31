module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `grid` of the family `oblivious-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ObliviousExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace oblivious_exploration
-- The survey's problem `oblivious-exploration`: Exploration by oblivious robots
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section grid
-- Variant "Grids, ASYNC, terminating".

/-- The variant's assumptions, as the survey records them: algorithm = deterministic, direction = undirected, dynamics = static, goal = terminating, scheduler = async, topology = grid. -/
def assumptions_grid : Assumptions :=
  [("algorithm", "deterministic"), ("direction", "undirected"), ("dynamics", "static"), ("goal", "terminating"), ("scheduler", "async"), ("topology", "grid")]

/-- **Survey result [Devismes2012Grid]** (role "best"), on the variant "Grids, ASYNC, terminating", under the assumptions algorithm = deterministic, direction = undirected, dynamics = static, goal = terminating, scheduler = async, topology = grid: 3 agents, memory -, time -.  Introductory and current best. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: every grid except the (2,2)- and (3,3)-grids, `Models.threeRobotGrid_grid` ([Devismes2012Grid] abstract p.1: "except in two particular cases, 3 robots are necessary and sufficient ... 4 for the (2, 2)-Grid and 5 for the (3, 3)-Grid"; §4 p.9: Thms 2-3 refute three robots on those two grids; hub task 296).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Devismes2012Grid_grid_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid) (instances : M.World → Prop) : Prop :=
  ClaimOn M instances (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Devismes2012Grid]** on the measure `agents`: at least 3.  Bottleneck: symmetry.   -/
-- The precondition: grids with at least 3 nodes, deterministic or probabilistic.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: two robots at the two ends of the grid of three nodes in a row explore it (they meet in the middle and stop), so the per-instance reading is false; the survey's bound ("grids with at least 3 nodes") is the adversary's choice of the start and the grid.
-- The survey's record: bound "3"; preconditions "grids with at least 3 nodes, deterministic or probabilistic".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Devismes2012Grid_grid_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Grids, ASYNC, terminating" is tight.  Three. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: every grid except the (2,2)- and (3,3)-grids, `Models.threeRobotGrid_grid` ([Devismes2012Grid] abstract p.1: "except in two particular cases, 3 robots are necessary and sufficient ... 4 for the (2, 2)-Grid and 5 for the (3, 3)-Grid"; §4 p.9: Thms 2-3 refute three robots on those two grids; hub task 296).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_optimal_agents_grid (M : Model) (hassumptions : M.assumptions = assumptions_grid) (instances : M.World → Prop) : Prop :=
  AgentComplexityIsOn M instances 3

-- **Survey optimality**: the measure `time` of the variant "Grids, ASYNC, terminating" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end grid

end oblivious_exploration

end Claims
