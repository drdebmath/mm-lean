module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `grid_fsync_stop_chirality_phi2` of the family `exploration-luminous`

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

section grid_fsync_stop_chirality_phi2
-- Variant "Grids, FSYNC, terminating, chirality, $\\varphi = 2$".

/-- The variant's assumptions, as the survey records them: chirality = common, direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = grid, scheduler = fsync, visibility = phi-2. -/
def assumptions_grid_fsync_stop_chirality_phi2 : Assumptions :=
  [("chirality", "common"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "terminating"), ("memory", "lights"), ("network", "grid"), ("scheduler", "fsync"), ("visibility", "phi-2")]

/-- **Survey result [Nagahama2022Grid]** (role "best"), on the variant "Grids, FSYNC, terminating, chirality, $\\varphi = 2$", under the assumptions chirality = common, direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = grid, scheduler = fsync, visibility = phi-2: 2 agents, 2 colours, memory -, time -.  Conditions the survey records for this result: robots start in a designated formation at a corner of the grid; towers allowed (not exclusive); $a \\ge 2$, $b \\ge 3$.  Introductory; optimal in robots (Section 4.2.1). -/
def obligation_Nagahama2022Grid_grid_fsync_stop_chirality_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_stop_chirality_phi2) : Prop :=
  Claim M (Bound.atMost (fun _ => 2)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey result [Nagahama2022Grid]** (role "other"), on the variant "Grids, FSYNC, terminating, chirality, $\\varphi = 2$", under the assumptions chirality = common, direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = grid, scheduler = fsync, visibility = phi-2: 3 agents, 1 colours, memory -, time -.  Conditions the survey records for this result: robots start in a designated formation at a corner of the grid; towers allowed (not exclusive); $a \\ge 2$, $b \\ge 3$.  Oblivious robots (Section 4.2.3); optimal for one colour. -/
def obligation_Nagahama2022Grid_grid_fsync_stop_chirality_phi2_1 (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_stop_chirality_phi2) : Prop :=
  Claim M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 1)) (Bound.finite) (Bound.finite)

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
def obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_stop_chirality_phi2) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Bramas2023Chirality]** on the measure `colours`: at least 2.  Bottleneck: symmetry breaking.   -/
-- The precondition: two robots with one colour, any finite $\\varphi$ (Theorem 2, applied to terminating exploration in [Nagahama2022Grid]).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the survey's colour bound is for the team of its precondition, not for every team (the variant's other results use more robots and fewer colours), and the adversary chooses the instance, so the per-instance reading over every team is false; the bound is stated for that team, uniformly; three oblivious robots suffice (the variant's second result).
-- The survey's record: bound "2"; preconditions "two robots with one colour, any finite $\\varphi$ (Theorem 2, applied to terminating exploration in [Nagahama2022Grid])".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_phi2_1 (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_stop_chirality_phi2) : Prop :=
  QuestionOn M (fun _ => True) (Bound.exact 2) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Grids, FSYNC, terminating, chirality, $\\varphi = 2$" is tight.  Two. -/
def obligation_optimal_agents_grid_fsync_stop_chirality_phi2 (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_stop_chirality_phi2) : Prop :=
  AgentComplexityIs M 2

/-- **Survey optimality**: the measure `colours` of the variant "Grids, FSYNC, terminating, chirality, $\\varphi = 2$" is tight.  Two for two robots. -/
-- The survey's note gives the number of colours for a team of 2 robots
-- ("Two for two robots"), so the tightness is stated for that team: 2 robots with 2
-- colours meet the goal in every instance they admit, and no algorithm of
-- that team with fewer colours meets it in every admitted instance.
def obligation_optimal_colours_grid_fsync_stop_chirality_phi2 (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_stop_chirality_phi2) : Prop :=
  Claim M (Bound.exact 2) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite ∧ QuestionOn M (fun _ => True) (Bound.exact 2) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

end grid_fsync_stop_chirality_phi2

end exploration_luminous

end Claims
