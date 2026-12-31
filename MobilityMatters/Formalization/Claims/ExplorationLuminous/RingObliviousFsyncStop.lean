module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Programs

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_oblivious_fsync_stop` of the family `exploration-luminous`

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

section ring_oblivious_fsync_stop
-- Variant "Rings, oblivious, FSYNC, terminating, $\\varphi = 1$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = terminating, memory = oblivious, network = ring, scheduler = fsync. -/
def assumptions_ring_oblivious_fsync_stop : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "terminating"), ("memory", "oblivious"), ("network", "ring"), ("scheduler", "fsync")]

/-- **Survey result [Datta2013Local]** (role "best"), on the variant "Rings, oblivious, FSYNC, terminating, $\\varphi = 1$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = terminating, memory = oblivious, network = ring, scheduler = fsync: 5 agents, 1 colours, memory -, time -.  Conditions the survey records for this result: initial configuration: one block of five robots on consecutive nodes; $n \\ge 7$; for $3 \\le n \\le 6$ the paper uses $n - 1$ robots ($4$ for $n = 6$).  Introductory and current best. -/
-- The precondition on the **programs** (reviewed table `PROGRAM_CLASS`):
-- the obligation is stated over `M.onPrograms programs`, the programs of the class only.
-- The class: `fun a => Assemble.LuminousRing.TowerlessStart a.1`, towerless designated starts.
-- This is the source's upper bound over the class; it implies the class-free
-- claim (a solver of the class is a solver of the model).
def obligation_Datta2013Local_ring_oblivious_fsync_stop_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_oblivious_fsync_stop) (programs : M.Algo → Prop) : Prop :=
  Claim (M.onPrograms programs) (Bound.atMost (fun _ => 5)) (Bound.atMost (fun _ => 1)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Datta2013Local]** on the measure `agents`: at least 5.  Bottleneck: symmetry breaking.   -/
-- The precondition: $n > 7$, $2 \\le k < 5$, deterministic (Theorem 3.2).
-- The precondition: from one block of adjacent robots, every rule either repeats an indistinguishable configuration or disperses the robots.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 5` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the adversary chooses the ring (the robots cannot tell a small ring from a large one before they stop), and on a ring of at most as many nodes as robots a start that covers every node is explored at once, so the per-instance reading is false; the survey's bound is the variant's ("$n > 7$").
-- The survey's record: bound "5"; preconditions "$n > 7$, $2 \\le k < 5$, deterministic (Theorem 3.2)"; "from one block of adjacent robots, every rule either repeats an indistinguishable configuration or disperses the robots".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
-- The precondition on the **programs** (reviewed table `PROGRAM_CLASS`):
-- the obligation is stated over `M.onPrograms programs`, the programs of the class only.
-- The class: `fun a => Assemble.LuminousRing.TowerlessStart a.1`, towerless designated starts.
-- A restricted lower bound counts only with a solver in the class
-- (`Model.ProgramsMet`).
def obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_oblivious_fsync_stop) (programs : M.Algo → Prop) : Prop :=
  QuestionOn (M.onPrograms programs) (fun w => 8 ≤ M.size w) (Bound.atMost (fun _ => 4)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Rings, oblivious, FSYNC, terminating, $\\varphi = 1$" is tight.  Five. -/
-- The precondition on the **programs** (reviewed table `PROGRAM_CLASS`):
-- each half of the obligation is stated over `M.onPrograms programs`, the programs of the class only.
-- The class: `fun a => Assemble.LuminousRing.TowerlessStart a.1`, towerless designated starts.
-- A restricted lower bound counts only with a solver in the class
-- (`Model.ProgramsMet`).
def obligation_optimal_agents_ring_oblivious_fsync_stop (M : Model) (hassumptions : M.assumptions = assumptions_ring_oblivious_fsync_stop) (programs : M.Algo → Prop) : Prop :=
  Claim (M.onPrograms programs) (Bound.atMost (fun _ => 5)) Bound.finite Bound.finite Bound.finite ∧ QuestionOn (M.onPrograms programs) (fun w => 8 ≤ M.size w) (Bound.atMost (fun _ => 4)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Rings, oblivious, FSYNC, terminating, $\\varphi = 1$" is tight.  No light. -/
def obligation_optimal_colours_ring_oblivious_fsync_stop (M : Model) (hassumptions : M.assumptions = assumptions_ring_oblivious_fsync_stop) : Prop :=
  ColourComplexityIs M 1

end ring_oblivious_fsync_stop

end exploration_luminous

end Claims
