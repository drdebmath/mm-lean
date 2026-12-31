module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `grid_fsync_stop` of the family `exploration-luminous`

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

section grid_fsync_stop
-- Variant "Grids, FSYNC, terminating, no chirality, $\\varphi = 1$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = grid, scheduler = fsync. -/
def assumptions_grid_fsync_stop : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "terminating"), ("memory", "lights"), ("network", "grid"), ("scheduler", "fsync")]

/-- **Survey result [Nagahama2022Grid]** (role "best"), on the variant "Grids, FSYNC, terminating, no chirality, $\\varphi = 1$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = grid, scheduler = fsync: 4 agents, 3 colours, memory -, time -.  Conditions the survey records for this result: robots start in a designated formation at a corner of the grid; towers allowed (not exclusive); $a \\ge 2$, $b \\ge 3$.  Introductory (Section 4.2.6). -/
def obligation_Nagahama2022Grid_grid_fsync_stop_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_stop) : Prop :=
  Claim M (Bound.atMost (fun _ => 4)) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

/-- **Survey result [Nagahama2022Grid]** (role "other"), on the variant "Grids, FSYNC, terminating, no chirality, $\\varphi = 1$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = grid, scheduler = fsync: 5 agents, 2 colours, memory -, time -.  Conditions the survey records for this result: robots start in a designated formation at a corner of the grid; towers allowed (not exclusive); $a \\ge 2$, $b \\ge 3$.  Section 4.2.8. -/
def obligation_Nagahama2022Grid_grid_fsync_stop_1 (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_stop) : Prop :=
  Claim M (Bound.atMost (fun _ => 5)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Bramas2023Chirality]** on the measure `agents`: at least 2.  Bottleneck: symmetry breaking.   -/
-- The precondition: one robot (perpetual-exploration bound that also holds for terminating exploration [Nagahama2022Grid]).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: a single robot on the grid of one node (or on a grid of two nodes) meets the goal, and the instances of the variant include it, so the per-instance reading is false; the survey's bound is the variant's.
-- The survey's record: bound "2"; preconditions "one robot (perpetual-exploration bound that also holds for terminating exploration [Nagahama2022Grid])".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Bramas2023Chirality_grid_fsync_stop_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_stop) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `agents` of the variant "Grids, FSYNC, terminating, no chirality, $\\varphi = 1$" is tight.  Constant on both sides, so tight up to a constant: two against four; the two-robot impossibility of [Rauch2021Chirality] is proved for perpetual exploration (Theorem 1). The exact number is open.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `colours` of the variant "Grids, FSYNC, terminating, no chirality, $\\varphi = 1$" is unknown.  No colour lower bound for four robots.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: How many robots are needed for terminating grid exploration under FSYNC with $\\varphi = 1$ and no chirality: three or four? -/
-- Reviewed (hub task 245, `OPEN_STATED` of `scripts/formalize.py`): the question asks
-- whether the agent complexity of the model is three or four (the survey's range, from
-- Table 1 p. 75 of [Nagahama2022Grid] and the two-robot bound of [Bramas2023Chirality]).
-- The earlier statement `∃ c, AgentComplexityIs M c` was provable without answering it.
-- Answered in the library: three (`GridTwoRobotsTheorem.agentComplexity_three_grid`,
-- `proof/grid-two-robots.md`).
def open_grid_fsync_stop_exploration_luminous_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_stop) : Prop :=
  AgentComplexityIs M 3 ∨ AgentComplexityIs M 4

end grid_fsync_stop

end exploration_luminous

end Claims
