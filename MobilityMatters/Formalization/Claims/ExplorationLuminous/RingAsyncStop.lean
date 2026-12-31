module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_async_stop` of the family `exploration-luminous`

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

section ring_async_stop
-- Variant "Rings, ASYNC, terminating, $\\varphi = 1$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = ring, scheduler = async. -/
def assumptions_ring_async_stop : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "terminating"), ("memory", "lights"), ("network", "ring"), ("scheduler", "async")]

/-- **Survey result [Ooshita2022Ring]** (role "best"), on the variant "Rings, ASYNC, terminating, $\\varphi = 1$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = ring, scheduler = async: 4 agents, 2 colours, memory -, time -.  Conditions the survey records for this result: designated initial configurations of four robots on consecutive nodes (WWGG, WWWG, WWGW and colour swaps); $n \\ge 5$.  Introductory and current best (Theorem 16). No universal algorithm with four robots and two colours exists (Theorem 18). -/
def obligation_Ooshita2022Ring_ring_async_stop_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_stop) : Prop :=
  Claim M (Bound.atMost (fun _ => 4)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Ooshita2022Ring]** on the measure `agents`: at least 4.  Bottleneck: locality.   -/
-- The precondition: three robots, any number of colours, proved under SSYNC (Theorem 15).
-- The precondition: robots that stay close cannot tell a ring of $n_1 \\ge 9$ nodes from one of $4(t+1)$ nodes.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 4` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the adversary chooses the ring (the robots cannot tell a small ring from a large one before they stop), and on a ring of at most as many nodes as robots a start that covers every node is explored at once, so the per-instance reading is false; the survey's bound is the variant's.
-- The survey's record: bound "4"; preconditions "three robots, any number of colours, proved under SSYNC (Theorem 15)"; "robots that stay close cannot tell a ring of $n_1 \\ge 9$ nodes from one of $4(t+1)$ nodes".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Ooshita2022Ring_ring_async_stop_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_stop) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Rings, ASYNC, terminating, $\\varphi = 1$" is tight.  Four. -/
def obligation_optimal_agents_ring_async_stop (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_stop) : Prop :=
  AgentComplexityIs M 4

/-- **Survey optimality**: the measure `colours` of the variant "Rings, ASYNC, terminating, $\\varphi = 1$" is tight.  Two: oblivious robots cannot explore at all under SSYNC or ASYNC with $\\varphi = 1$ [Datta2013Local]. -/
def obligation_optimal_colours_ring_async_stop (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_stop) : Prop :=
  ColourComplexityIs M 2

-- **Open question of the survey**: Does any task separate SSYNC from ASYNC for myopic luminous robots on rings? The known exploration bounds coincide under both [Ooshita2022Ring].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end ring_async_stop

end exploration_luminous

end Claims
