module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `grid_async_perpetual_chirality_phi2` of the family `exploration-luminous`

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

section grid_async_perpetual_chirality_phi2
-- Variant "Grids, ASYNC, perpetual, chirality, $\\varphi = 2$".

/-- The variant's assumptions, as the survey records them: chirality = common, direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = grid, scheduler = async, visibility = phi-2. -/
def assumptions_grid_async_perpetual_chirality_phi2 : Assumptions :=
  [("chirality", "common"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "perpetual"), ("memory", "lights"), ("network", "grid"), ("scheduler", "async"), ("visibility", "phi-2")]

/-- **Survey result [Bramas2023Chirality]** (role "best"), on the variant "Grids, ASYNC, perpetual, chirality, $\\varphi = 2$", under the assumptions chirality = common, direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = grid, scheduler = async, visibility = phi-2: 3 agents, 2 colours, memory -, time -.  Conditions the survey records for this result: exclusive: no two robots ever share a node or traverse an edge together.  Transformation of $V^{one}_{32}$ to ASYNC under $\\varphi = 2$, as reported in Table 1 of [Bramas2026AsyncGrid]. -/
def obligation_Bramas2023Chirality_grid_async_perpetual_chirality_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_async_perpetual_chirality_phi2) : Prop :=
  Claim M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey result [Bramas2026AsyncGrid]** (role "other"), on the variant "Grids, ASYNC, perpetual, chirality, $\\varphi = 2$", under the assumptions chirality = common, direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = grid, scheduler = async, visibility = phi-2: 4 agents, 1 colours, memory -, time -.  Conditions the survey records for this result: exclusive: no two robots ever share a node or traverse an edge together; grids with at least five rows and columns (smaller cases by special rules); initial configuration not locally defined.  Algorithm $A_1$: oblivious robots, optimal for $c = 1$. -/
def obligation_Bramas2026AsyncGrid_grid_async_perpetual_chirality_phi2_1 (M : Model) (hassumptions : M.assumptions = assumptions_grid_async_perpetual_chirality_phi2) : Prop :=
  Claim M (Bound.atMost (fun _ => 4)) (Bound.atMost (fun _ => 1)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Bramas2023Chirality]** on the measure `agents`: at least 2.  Bottleneck: symmetry breaking.   -/
-- The precondition: one robot, any finite $\\varphi$ (Theorem 1); FSYNC bound.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: a single robot on the grid of one node (or on a grid of two nodes) meets the goal, and the instances of the variant include it, so the per-instance reading is false; the survey's bound is the variant's.
-- The survey's record: bound "2"; preconditions "one robot, any finite $\\varphi$ (Theorem 1); FSYNC bound".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Bramas2023Chirality_grid_async_perpetual_chirality_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_async_perpetual_chirality_phi2) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Bramas2026AsyncGrid]** on the measure `colours`: at least 2.  Bottleneck: symmetry breaking.   -/
-- The precondition: three oblivious robots, $\\varphi = 2$, even with chirality (Theorem 3).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the survey's colour bound is for the team of its precondition, not for every team (the variant's other results use more robots and fewer colours), and the adversary chooses the instance, so the per-instance reading over every team is false; the bound is stated for that team, uniformly; four oblivious robots suffice (the variant's second result).
-- The survey's record: bound "2"; preconditions "three oblivious robots, $\\varphi = 2$, even with chirality (Theorem 3)".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Bramas2026AsyncGrid_grid_async_perpetual_chirality_phi2_1 (M : Model) (hassumptions : M.assumptions = assumptions_grid_async_perpetual_chirality_phi2) : Prop :=
  QuestionOn M (fun _ => True) (Bound.exact 3) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `agents` of the variant "Grids, ASYNC, perpetual, chirality, $\\varphi = 2$" is tight.  Constant on both sides, so tight up to a constant: two against three: no impossibility for two luminous robots under ASYNC with chirality and $\\varphi = 2$ was found (two robots with two colours work under FSYNC [Bramas2023Chirality]). The exact number is open.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

/-- **Survey optimality**: the measure `colours` of the variant "Grids, ASYNC, perpetual, chirality, $\\varphi = 2$" is tight.  Two for three robots; one for four. -/
-- The survey's note gives the number of colours for a team of 3 robots
-- ("Two for three robots; one for four"), so the tightness is stated for that team: 3 robots with 2
-- colours meet the goal in every instance they admit, and no algorithm of
-- that team with fewer colours meets it in every admitted instance.
def obligation_optimal_colours_grid_async_perpetual_chirality_phi2 (M : Model) (hassumptions : M.assumptions = assumptions_grid_async_perpetual_chirality_phi2) : Prop :=
  Claim M (Bound.exact 3) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite ∧ QuestionOn M (fun _ => True) (Bound.exact 3) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- **Open question of the survey**: Can two luminous robots with common chirality and $\\varphi = 2$ explore a finite grid perpetually under ASYNC (or SSYNC)? -/
def open_grid_async_perpetual_chirality_phi2_exploration_luminous_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_async_perpetual_chirality_phi2) : Prop :=
  Question M (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

end grid_async_perpetual_chirality_phi2

end exploration_luminous

end Claims
