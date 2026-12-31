module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `grid_fsync_perpetual` of the family `exploration-luminous`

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

section grid_fsync_perpetual
-- Variant "Grids, FSYNC, perpetual, no chirality, $\\varphi = 1$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = grid, scheduler = fsync. -/
def assumptions_grid_fsync_perpetual : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "perpetual"), ("memory", "lights"), ("network", "grid"), ("scheduler", "fsync")]

/-- **Survey result [Rauch2021Chirality]** (role "best"), on the variant "Grids, FSYNC, perpetual, no chirality, $\\varphi = 1$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = grid, scheduler = fsync: 3 agents, 3 colours, memory -, time -.  Conditions the survey records for this result: exclusive: no two robots ever share a node or traverse an edge together; locally defined initial configurations (three aligned robots coloured L, L, F); grid with at least $k$ rows and $k$ columns.  Introductory and current best (algorithm $V^{one}_{33}$, Theorem 2). With $\\varphi = 2$, five oblivious robots suffice (algorithm $V^{two}_{51}$, Theorem 3). -/
def obligation_Rauch2021Chirality_grid_fsync_perpetual_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_perpetual) : Prop :=
  Claim M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Rauch2021Chirality]** on the measure `agents`: at least 3.  Bottleneck: symmetry breaking.   -/
-- The precondition: two robots with $\\varphi = 1$ and any finite number of colours (Theorem 1), on a large enough grid.
-- The precondition: holds without exclusiveness for edges, but the model forbids two robots on one node.
-- The precondition: self-inconsistent robots: the adversary may rotate and mirror each snapshot differently in every round.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the argument is the adversary's choice of a large enough grid ("on a large enough grid", "grids of at least 9 × 9 nodes"), and two robots meet the goal on the grid of one or two nodes, so the per-instance reading is false; the survey's bound is the variant's.
-- The survey's record: bound "3"; preconditions "two robots with $\\varphi = 1$ and any finite number of colours (Theorem 1), on a large enough grid"; "holds without exclusiveness for edges, but the model forbids two robots on one node".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Rauch2021Chirality_grid_fsync_perpetual_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_perpetual) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Grids, FSYNC, perpetual, no chirality, $\\varphi = 1$" is tight.  Three. -/
def obligation_optimal_agents_grid_fsync_perpetual (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_perpetual) : Prop :=
  AgentComplexityIs M 3

-- **Survey optimality**: the measure `colours` of the variant "Grids, FSYNC, perpetual, no chirality, $\\varphi = 1$" is unknown.  No colour lower bound is proved for three robots [Rauch2021Chirality].
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end grid_fsync_perpetual

end exploration_luminous

end Claims
