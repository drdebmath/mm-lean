module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_fsync_perpetual` of the family `exploration-luminous`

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

section ring_fsync_perpetual
-- Variant "Rings, FSYNC, perpetual, $\\varphi = 1$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = ring, scheduler = fsync. -/
def assumptions_ring_fsync_perpetual : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "perpetual"), ("memory", "lights"), ("network", "ring"), ("scheduler", "fsync")]

/-- **Survey result [Ooshita2022Ring]** (role "best"), on the variant "Rings, FSYNC, perpetual, $\\varphi = 1$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = ring, scheduler = fsync: 2 agents, 2 colours, memory -, time -.  Conditions the survey records for this result: initial configuration: the two robots on adjacent nodes, coloured G and W; $n \\ge 2$.  Introductory and current best. Universal for $n \\ge 6$: it works from every initial configuration from which two robots with colours $\\{G, W\\}$ can explore (Theorem 7). -/
def obligation_Ooshita2022Ring_ring_fsync_perpetual_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_fsync_perpetual) : Prop :=
  Claim M (Bound.atMost (fun _ => 2)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Ooshita2022Ring]** on the measure `agents`: at least 2.  Bottleneck: symmetry breaking.   -/
-- The precondition: one robot sees nobody, so its snapshot is symmetric and the adversary chooses its direction (any $\\varphi$, any number of colours).
-- The precondition: stated in Section 3.1.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: one robot explores the ring of two nodes (both of its directions lead to the other node), and the instances of the variant include it, so the per-instance reading is false; the survey's bound is the variant's: no algorithm with fewer robots explores every ring.
-- The survey's record: bound "2"; preconditions "one robot sees nobody, so its snapshot is symmetric and the adversary chooses its direction (any $\\varphi$, any number of colours)"; "stated in Section 3.1".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Ooshita2022Ring_ring_fsync_perpetual_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_fsync_perpetual) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Ooshita2022Ring]** on the measure `colours`: at least 2.  Bottleneck: symmetry breaking.   -/
-- The precondition: two robots, $n \\ge 6$ (Lemma 6).
-- The precondition: two robots with the same colour take the same snapshot and move symmetrically.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the survey's colour bound is for the team of its precondition, not for every team (the variant's other results use more robots and fewer colours), and the adversary chooses the instance, so the per-instance reading over every team is false; the bound is stated for that team, uniformly; the optimality of the colours: "Two, for two robots. With one colour, three robots suffice".
-- The survey's record: bound "2"; preconditions "two robots, $n \\ge 6$ (Lemma 6)"; "two robots with the same colour take the same snapshot and move symmetrically".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Ooshita2022Ring_ring_fsync_perpetual_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring_fsync_perpetual) : Prop :=
  QuestionOn M (fun _ => True) (Bound.exact 2) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Rings, FSYNC, perpetual, $\\varphi = 1$" is tight.  Two. -/
def obligation_optimal_agents_ring_fsync_perpetual (M : Model) (hassumptions : M.assumptions = assumptions_ring_fsync_perpetual) : Prop :=
  AgentComplexityIs M 2

/-- **Survey optimality**: the measure `colours` of the variant "Rings, FSYNC, perpetual, $\\varphi = 1$" is tight.  Two, for two robots. With one colour, three robots suffice (the case $f = 0$ of the one-colour algorithm of [Ooshita2025Colors]). -/
-- The survey's note gives the number of colours for a team of 2 robots
-- ("Two, for two robots"), so the tightness is stated for that team: 2 robots with 2
-- colours meet the goal in every instance they admit, and no algorithm of
-- that team with fewer colours meets it in every admitted instance.
def obligation_optimal_colours_ring_fsync_perpetual (M : Model) (hassumptions : M.assumptions = assumptions_ring_fsync_perpetual) : Prop :=
  Claim M (Bound.exact 2) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite ∧ QuestionOn M (fun _ => True) (Bound.exact 2) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

end ring_fsync_perpetual

end exploration_luminous

end Claims
