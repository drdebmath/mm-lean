module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Programs

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_fsync_stop` of the family `exploration-luminous`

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

section ring_fsync_stop
-- Variant "Rings, FSYNC, terminating, $\\varphi = 1$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = ring, scheduler = fsync. -/
def assumptions_ring_fsync_stop : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "terminating"), ("memory", "lights"), ("network", "ring"), ("scheduler", "fsync")]

/-- **Survey result [Ooshita2022Ring]** (role "best"), on the variant "Rings, FSYNC, terminating, $\\varphi = 1$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = ring, scheduler = fsync: 3 agents, 2 colours, memory -, time -.  Conditions the survey records for this result: designated initial configurations: three robots on consecutive nodes coloured WWW, GWW, WWG or GWG; $n \\ge 3$.  Introductory and current best (Theorem 9). No algorithm with three robots and two colours is universal (Theorem 11). -/
def obligation_Ooshita2022Ring_ring_fsync_stop_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_fsync_stop) : Prop :=
  Claim M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Ooshita2022Ring]** on the measure `agents`: at least 3.  Bottleneck: locality.   -/
-- The precondition: two robots, any number of colours (Theorem 8).
-- The precondition: while two robots stay within distance one they cannot tell a ring of $n_1$ nodes from one of $n_2 > 2(t+1)$ nodes, so they stop too early in the larger ring; once they separate, each is confined to two nodes (Lemma 4).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the adversary chooses the ring (the robots cannot tell a small ring from a large one before they stop), and on a ring of at most as many nodes as robots a start that covers every node is explored at once, so the per-instance reading is false; the survey's bound is the variant's.
-- The survey's record: bound "3"; preconditions "two robots, any number of colours (Theorem 8)"; "while two robots stay within distance one they cannot tell a ring of $n_1$ nodes from one of $n_2 > 2(t+1)$ nodes, so they stop too early in the larger ring; once they separate, each is confined to two nodes (Lemma 4)".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Ooshita2022Ring_ring_fsync_stop_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_fsync_stop) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Datta2013Local]** on the measure `colours`: at least 2.  Bottleneck: symmetry breaking.   -/
-- The precondition: three or four oblivious robots on rings with $n > 7$ (Theorem 3.2).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the survey's colour bound is for the team of its precondition, not for every team (the variant's other results use more robots and fewer colours), and the adversary chooses the instance, so the per-instance reading over every team is false; the bound is stated for that team, uniformly; the bound is for three or four oblivious robots, and at most two robots fail with any number of colours (the agent bound of the variant), so the team is at most four; five oblivious robots suffice (variant `ring-oblivious-fsync-stop`); the class is the rings of more than seven nodes ("$n > 7$", Theorem 3.2 p. 12) and the programs with a towerless designated start (`PROGRAM_CLASS`, hub task 250).
-- The survey's record: bound "2"; preconditions "three or four oblivious robots on rings with $n > 7$ (Theorem 3.2)".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
-- The precondition on the **programs** (reviewed table `PROGRAM_CLASS`):
-- the obligation is stated over `M.onPrograms programs`, the programs of the class only.
-- The class: `fun a => Assemble.LuminousRing.TowerlessStart a`, towerless designated starts.
-- A restricted lower bound counts only with a solver in the class
-- (`Model.ProgramsMet`).
def obligation_lb_Datta2013Local_ring_fsync_stop_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring_fsync_stop) (programs : M.Algo → Prop) : Prop :=
  QuestionOn (M.onPrograms programs) (fun w => 8 ≤ M.size w) (Bound.atMost (fun _ => 4)) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Rings, FSYNC, terminating, $\\varphi = 1$" is tight.  Three. -/
def obligation_optimal_agents_ring_fsync_stop (M : Model) (hassumptions : M.assumptions = assumptions_ring_fsync_stop) : Prop :=
  AgentComplexityIs M 3

/-- **Survey optimality**: the measure `colours` of the variant "Rings, FSYNC, terminating, $\\varphi = 1$" is tight.  Two, for three robots: oblivious robots need five [Datta2013Local]. -/
-- The survey's note gives the number of colours for a team of 3 robots
-- ("Two, for three robots: oblivious robots need five [Datta2013Local]"), so the tightness is stated for that team: 3 robots with 2
-- colours meet the goal in every instance they admit, and no algorithm of
-- that team with fewer colours meets it in every admitted instance.
def obligation_optimal_colours_ring_fsync_stop (M : Model) (hassumptions : M.assumptions = assumptions_ring_fsync_stop) : Prop :=
  Claim M (Bound.exact 3) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite ∧ QuestionOn M (fun _ => True) (Bound.exact 3) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

-- **Open question of the survey**: Characterise the initial configurations of three robots with $c \\ge 3$ colours from which terminating exploration of a ring is solvable under FSYNC with $\\varphi = 1$ (with two colours no universal algorithm exists [Ooshita2022Ring]).
-- Not stated (hub task 250, coordinator ruling of 22 Nov 2026, item 3): the question asks
-- for solvability start by start, which the model cannot express: the start is part of the
-- algorithm (`RingAlgo.start`, designated start, [Ooshita2022Ring] §2.2 p. 5).  The generated
-- Question read <= 2 colours while the question is about c >= 3, and it was the negation of
-- the proved result row (`GeneratedRing.result_stop`).  Nearest source: [Ooshita2022Ring]
-- Theorem 11, p. 10.  Tracker: OPEN, NOT STATED.

end ring_fsync_stop

end exploration_luminous

end Claims
