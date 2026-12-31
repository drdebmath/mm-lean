module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `grid_async_stop` of the family `exploration-luminous`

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

section grid_async_stop
-- Variant "Grids, ASYNC, terminating, no chirality, $\\varphi = 1$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = grid, scheduler = async. -/
def assumptions_grid_async_stop : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "terminating"), ("memory", "lights"), ("network", "grid"), ("scheduler", "async")]

/-- **Survey result [Nagahama2022Grid]** (role "best"), on the variant "Grids, ASYNC, terminating, no chirality, $\\varphi = 1$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = grid, scheduler = async: 6 agents, 3 colours, memory -, time -.  Conditions the survey records for this result: robots start in a designated formation at a corner of the grid; towers allowed (not exclusive); $a \\ge 2$, $b \\ge 3$.  Introductory and current best (Section 4.3.6); needs $a, b \\ge 3$. -/
def obligation_Nagahama2022Grid_grid_async_stop_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_async_stop) : Prop :=
  Claim M (Bound.atMost (fun _ => 6)) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Nagahama2022Grid]** on the measure `agents`: at least 3.  Bottleneck: adversarial activation.   -/
-- The precondition: two robots, $\\varphi = 1$, any number of colours, with or without chirality, under SSYNC (Theorem 1).
-- The precondition: grids of at least $9 \\times 9$ nodes.
-- The precondition: also rules out perpetual exploration.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the argument is the adversary's choice of a large enough grid ("on a large enough grid", "grids of at least 9 × 9 nodes"), and two robots meet the goal on the grid of one or two nodes, so the per-instance reading is false; the survey's bound is the variant's.
-- The survey's record: bound "3"; preconditions "two robots, $\\varphi = 1$, any number of colours, with or without chirality, under SSYNC (Theorem 1)"; "grids of at least $9 \\times 9$ nodes".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Nagahama2022Grid_grid_async_stop_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_async_stop) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `agents` of the variant "Grids, ASYNC, terminating, no chirality, $\\varphi = 1$" is tight.  Constant on both sides, so tight up to a constant: three against six. The exact number is open.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `colours` of the variant "Grids, ASYNC, terminating, no chirality, $\\varphi = 1$" is unknown.  No colour lower bound.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the gap between three and six robots for terminating grid exploration under ASYNC with $\\varphi = 1$ and no chirality [Nagahama2022Grid].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end grid_async_stop

end exploration_luminous

end Claims
