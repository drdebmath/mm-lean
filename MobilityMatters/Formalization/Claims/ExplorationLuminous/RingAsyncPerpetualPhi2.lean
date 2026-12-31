module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_async_perpetual_phi2` of the family `exploration-luminous`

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

section ring_async_perpetual_phi2
-- Variant "Rings, ASYNC, perpetual, $\\varphi \\ge 2$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = ring, scheduler = async, visibility = phi-2. -/
def assumptions_ring_async_perpetual_phi2 : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "perpetual"), ("memory", "lights"), ("network", "ring"), ("scheduler", "async"), ("visibility", "phi-2")]

/-- **Survey result [Nagahama2023Ring]** (role "best"), on the variant "Rings, ASYNC, perpetual, $\\varphi \\ge 2$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = ring, scheduler = async, visibility = phi-2: 2 agents, 2 colours, memory -, time -.  Conditions the survey records for this result: initial configurations in which the two robots have different colours and see each other (on one node, or at distance at most $\\varphi$); $n \\ge 5$.  Introductory and current best (Algorithm 1, Theorem 1, ASYNC). It is universal for $n \\ge 2\\varphi + 4$ (Theorem 2): every other configuration of two robots (out of sight of each other, or of the same colour) is unsolvable even under FSYNC (Lemmas 2 and 3). -/
def obligation_Nagahama2023Ring_ring_async_perpetual_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_perpetual_phi2) : Prop :=
  Claim M (Bound.atMost (fun _ => 2)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Nagahama2023Ring]** on the measure `agents`: at least 2.  Bottleneck: symmetry breaking.   -/
-- The precondition: one robot: when it sees nobody its snapshot is symmetric and the scheduler chooses the direction of each move (Section 3); any $\\varphi$, any number of colours.
-- The precondition: also stated for every $\\varphi$ and every number of colours in [Ooshita2024Crash].
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: one robot explores the ring of two nodes (both of its directions lead to the other node), and the instances of the variant include it, so the per-instance reading is false; the survey's bound is the variant's: no algorithm with fewer robots explores every ring.
-- The survey's record: bound "2"; preconditions "one robot: when it sees nobody its snapshot is symmetric and the scheduler chooses the direction of each move (Section 3); any $\\varphi$, any number of colours"; "also stated for every $\\varphi$ and every number of colours in [Ooshita2024Crash]".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Nagahama2023Ring_ring_async_perpetual_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_perpetual_phi2) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Nagahama2023Ring]** on the measure `colours`: at least 2.  Bottleneck: symmetry breaking.   -/
-- The precondition: two robots of the same colour on a ring of $n \\ge 2\\varphi + 4$ nodes, even under FSYNC (Lemma 3): the scheduler moves both at once, so they keep the same colour and move symmetrically.
-- The precondition: with one colour every configuration of two robots is of this kind.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the survey's colour bound is for the team of its precondition, not for every team (the variant's other results use more robots and fewer colours), and the adversary chooses the instance, so the per-instance reading over every team is false; the bound is stated for that team, uniformly.
-- The survey's record: bound "2"; preconditions "two robots of the same colour on a ring of $n \\ge 2\\varphi + 4$ nodes, even under FSYNC (Lemma 3): the scheduler moves both at once, so they keep the same colour and move symmetrically"; "with one colour every configuration of two robots is of this kind".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Nagahama2023Ring_ring_async_perpetual_phi2_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_perpetual_phi2) : Prop :=
  QuestionOn M (fun _ => True) (Bound.exact 2) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Rings, ASYNC, perpetual, $\\varphi \\ge 2$" is tight.  Two. -/
def obligation_optimal_agents_ring_async_perpetual_phi2 (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_perpetual_phi2) : Prop :=
  AgentComplexityIs M 2

/-- **Survey optimality**: the measure `colours` of the variant "Rings, ASYNC, perpetual, $\\varphi \\ge 2$" is tight.  Two, for two robots on rings of $n \\ge 2\\varphi + 4$ nodes. -/
-- The survey's note gives the number of colours for a team of 2 robots
-- ("Two, for two robots on rings of $n \\ge 2\\varphi + 4$ nodes"), so the tightness is stated for that team: 2 robots with 2
-- colours meet the goal in every instance they admit, and no algorithm of
-- that team with fewer colours meets it in every admitted instance.
def obligation_optimal_colours_ring_async_perpetual_phi2 (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_perpetual_phi2) : Prop :=
  Claim M (Bound.exact 2) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite ∧ QuestionOn M (fun _ => True) (Bound.exact 2) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

end ring_async_perpetual_phi2

end exploration_luminous

end Claims
