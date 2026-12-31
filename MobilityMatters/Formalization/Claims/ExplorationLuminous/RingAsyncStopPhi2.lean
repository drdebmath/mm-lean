module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_async_stop_phi2` of the family `exploration-luminous`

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

section ring_async_stop_phi2
-- Variant "Rings, ASYNC, terminating, $\\varphi \\ge 2$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = ring, scheduler = async, visibility = phi-2. -/
def assumptions_ring_async_stop_phi2 : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "terminating"), ("memory", "lights"), ("network", "ring"), ("scheduler", "async"), ("visibility", "phi-2")]

/-- **Survey result [Nagahama2023Ring]** (role "best"), on the variant "Rings, ASYNC, terminating, $\\varphi \\ge 2$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = terminating, memory = lights, network = ring, scheduler = async, visibility = phi-2: 3 agents, 2 colours, memory -, time -.  Conditions the survey records for this result: designated initial configurations: three robots that see one another in a row coloured W, W, G with gaps of at most $\\varphi - 1$ free nodes, and the mirror image; $n \\ge 4$.  Introductory and current best (Algorithm 2, Theorem 4). Two further algorithms cover the other configurations in which the three robots see one another and no two share a node, for $n \\ge 3\\varphi + 1$ (Theorems 5 and 6, Lemmas 4 to 6), but no single algorithm with three robots and two colours works from all of them (Theorem 7). -/
def obligation_Nagahama2023Ring_ring_async_stop_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_stop_phi2) : Prop :=
  Claim M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Nagahama2023Ring]** on the measure `agents`: at least 3.  Bottleneck: locality.   -/
-- The precondition: two robots, any $\\varphi$, even with infinitely many colours, under FSYNC (hence ASYNC) (Theorem 3).
-- The precondition: two robots that keep seeing each other cannot tell a ring of $n_1 \\ge 2\\varphi + 4$ nodes from a larger one before they stop; two robots that lose sight of each other stay in disjoint territories (Lemma 1).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the adversary chooses the ring (the robots cannot tell a small ring from a large one before they stop), and on a ring of at most as many nodes as robots a start that covers every node is explored at once, so the per-instance reading is false; the survey's bound is the variant's.
-- The survey's record: bound "3"; preconditions "two robots, any $\\varphi$, even with infinitely many colours, under FSYNC (hence ASYNC) (Theorem 3)"; "two robots that keep seeing each other cannot tell a ring of $n_1 \\ge 2\\varphi + 4$ nodes from a larger one before they stop; two robots that lose sight of each other stay in disjoint territories (Lemma 1)".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Nagahama2023Ring_ring_async_stop_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_stop_phi2) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Rings, ASYNC, terminating, $\\varphi \\ge 2$" is tight.  Three. -/
def obligation_optimal_agents_ring_async_stop_phi2 (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_stop_phi2) : Prop :=
  AgentComplexityIs M 3

-- **Survey optimality**: the measure `colours` of the variant "Rings, ASYNC, terminating, $\\varphi \\ge 2$" is unknown.  No lower bound on colours for three robots is proved for every $\\varphi \\ge 2$; without lights and with $\\varphi = 2$ or $3$, five robots are necessary under SSYNC and ASYNC (Datta et al., as listed in Table 1 of [Nagahama2023Ring]).
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end ring_async_stop_phi2

end exploration_luminous

end Claims
