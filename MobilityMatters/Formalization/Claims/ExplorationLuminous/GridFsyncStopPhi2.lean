module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `grid_fsync_stop_phi2` of the family `exploration-luminous`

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

section grid_fsync_stop_phi2
-- Variant "Grids, FSYNC, terminating, no chirality, $\\varphi = 2$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = grid, scheduler = fsync, visibility = phi-2. -/
def assumptions_grid_fsync_stop_phi2 : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "terminating"), ("memory", "lights"), ("network", "grid"), ("scheduler", "fsync"), ("visibility", "phi-2")]

/-- **Survey result [Nagahama2022Grid]** (role "best"), on the variant "Grids, FSYNC, terminating, no chirality, $\\varphi = 2$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = grid, scheduler = fsync, visibility = phi-2: 3 agents, 2 colours, memory -, time -.  Conditions the survey records for this result: robots start in a designated formation at a corner of the grid; towers allowed (not exclusive); $a \\ge 2$, $b \\ge 3$.  Introductory (Section 4.2.2). -/
def obligation_Nagahama2022Grid_grid_fsync_stop_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_stop_phi2) : Prop :=
  Claim M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey result [Nagahama2022Grid]** (role "other"), on the variant "Grids, FSYNC, terminating, no chirality, $\\varphi = 2$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = grid, scheduler = fsync, visibility = phi-2: 4 agents, 1 colours, memory -, time -.  Conditions the survey records for this result: robots start in a designated formation at a corner of the grid; towers allowed (not exclusive); $a \\ge 2$, $b \\ge 3$.  Oblivious robots (Section 4.2.4). -/
def obligation_Nagahama2022Grid_grid_fsync_stop_phi2_1 (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_stop_phi2) : Prop :=
  Claim M (Bound.atMost (fun _ => 4)) (Bound.atMost (fun _ => 1)) (Bound.finite) (Bound.finite)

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
def obligation_lb_Bramas2023Chirality_grid_fsync_stop_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_stop_phi2) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `agents` of the variant "Grids, FSYNC, terminating, no chirality, $\\varphi = 2$" is tight.  Constant on both sides, so tight up to a constant: two against three. The exact number is open.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `colours` of the variant "Grids, FSYNC, terminating, no chirality, $\\varphi = 2$" is unknown.  No colour lower bound for three robots.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end grid_fsync_stop_phi2

end exploration_luminous

end Claims
