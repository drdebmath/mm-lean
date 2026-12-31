module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_async_perpetual` of the family `exploration-luminous`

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

section ring_async_perpetual
-- Variant "Rings, ASYNC, perpetual, $\\varphi = 1$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = ring, scheduler = async. -/
def assumptions_ring_async_perpetual : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "perpetual"), ("memory", "lights"), ("network", "ring"), ("scheduler", "async")]

/-- **Survey result [Ooshita2022Ring]** (role "best"), on the variant "Rings, ASYNC, perpetual, $\\varphi = 1$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = ring, scheduler = async: 3 agents, 2 colours, memory -, time -.  Conditions the survey records for this result: designated initial configurations of three connected robots (e.g. WWG, WGG); $n \\ge 3$.  Introductory and current best (Theorem 13); universal for $n \\ge 9$ under SSYNC and ASYNC (Theorem 14). -/
def obligation_Ooshita2022Ring_ring_async_perpetual_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_perpetual) : Prop :=
  Claim M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Ooshita2022Ring]** on the measure `agents`: at least 3.  Bottleneck: adversarial activation.   -/
-- The precondition: two robots, any number of colours, $n \\ge 6$, proved under SSYNC (Theorem 12).
-- The precondition: when a robot steps away from the other, the adversary activates it alone; the two robots are then too far apart to see each other and stay confined to two nodes each (Lemma 4).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the adversary activates the robots and chooses the ring ("two robots, any number of colours, n ≥ 6"), and on the ring of two nodes two robots that start on both nodes explore it perpetually by standing still, so the per-instance reading is false; the survey's bound is the variant's.
-- The survey's record: bound "3"; preconditions "two robots, any number of colours, $n \\ge 6$, proved under SSYNC (Theorem 12)"; "when a robot steps away from the other, the adversary activates it alone; the two robots are then too far apart to see each other and stay confined to two nodes each (Lemma 4)".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Ooshita2022Ring_ring_async_perpetual_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_perpetual) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Rings, ASYNC, perpetual, $\\varphi = 1$" is tight.  Three. -/
def obligation_optimal_agents_ring_async_perpetual (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_perpetual) : Prop :=
  AgentComplexityIs M 3

-- **Survey optimality**: the measure `colours` of the variant "Rings, ASYNC, perpetual, $\\varphi = 1$" is unknown.  No lower bound on colours for three robots is stated.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: Can three oblivious robots ($c = 1$) with $\\varphi = 1$ explore a ring perpetually under SSYNC or ASYNC, or are two colours necessary? -/
def open_ring_async_perpetual_exploration_luminous_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_perpetual) : Prop :=
  Question M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

end ring_async_perpetual

end exploration_luminous

end Claims
