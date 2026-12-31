module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `triangular_fsync_perpetual` of the family `exploration-luminous`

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

section triangular_fsync_perpetual
-- Variant "Triangular grids, FSYNC, perpetual, no chirality, $\\varphi = 1$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = triangular, scheduler = fsync. -/
def assumptions_triangular_fsync_perpetual : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "perpetual"), ("memory", "lights"), ("network", "triangular"), ("scheduler", "fsync")]

/-- **Survey result [Das2025Triangular]** (role "best"), on the variant "Triangular grids, FSYNC, perpetual, no chirality, $\\varphi = 1$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = triangular, scheduler = fsync: 2 agents, 3 colours, memory -, time -.  Conditions the survey records for this result: each robot keeps the same chirality in every round (robots need not agree on it); initial configuration: two robots on neighbouring nodes, one coloured $L$ or $R$ and the other $F$; at least four columns of at least four nodes; no two robots share a node.  Introductory and current best (algorithm $A^{VRL}_{123}$, Section 4): the robot coloured $F$ follows the other, and the pair sweeps the columns one by one, turning at the border. Correctness is argued informally. -/
def obligation_Das2025Triangular_triangular_fsync_perpetual_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangular_fsync_perpetual) : Prop :=
  Claim M (Bound.atMost (fun _ => 2)) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Das2025Triangular]** on the measure `agents`: at least 2.  Bottleneck: symmetry breaking.   -/
-- The precondition: one robot, any number of colours and any finite $\\varphi$ (Theorem 3.1).
-- The precondition: a robot far from the border sees nothing, and the adversary sets its local orientation so that it moves between two nodes.
-- The precondition: proof sketch only.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: a robot far from the border is moved back and forth by the adversary, which needs a large enough grid; a single robot meets the goal on a grid of one or two nodes, so the per-instance reading is false; the survey's bound is the variant's.
-- The survey's record: bound "2"; preconditions "one robot, any number of colours and any finite $\\varphi$ (Theorem 3.1)"; "a robot far from the border sees nothing, and the adversary sets its local orientation so that it moves between two nodes".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Das2025Triangular_triangular_fsync_perpetual_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangular_fsync_perpetual) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Das2025Triangular]** on the measure `colours`: at least 2.  Bottleneck: symmetry breaking.   -/
-- The precondition: two oblivious robots with $\\varphi = 2$, hence also with $\\varphi = 1$ (Theorem 3.2).
-- The precondition: self-inconsistent robots: the adversary sets each robot's local orientation in every round.
-- The precondition: proof sketch only.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the survey's colour bound is for the team of its precondition, not for every team (the variant's other results use more robots and fewer colours), and the adversary chooses the instance, so the per-instance reading over every team is false; the bound is stated for that team, uniformly.
-- The survey's record: bound "2"; preconditions "two oblivious robots with $\\varphi = 2$, hence also with $\\varphi = 1$ (Theorem 3.2)"; "self-inconsistent robots: the adversary sets each robot's local orientation in every round".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Das2025Triangular_triangular_fsync_perpetual_1 (M : Model) (hassumptions : M.assumptions = assumptions_triangular_fsync_perpetual) : Prop :=
  QuestionOn M (fun _ => True) (Bound.exact 2) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Triangular grids, FSYNC, perpetual, no chirality, $\\varphi = 1$" is tight.  Two. -/
def obligation_optimal_agents_triangular_fsync_perpetual (M : Model) (hassumptions : M.assumptions = assumptions_triangular_fsync_perpetual) : Prop :=
  AgentComplexityIs M 2

-- **Survey optimality**: the measure `colours` of the variant "Triangular grids, FSYNC, perpetual, no chirality, $\\varphi = 1$" is tight.  Between two and three; the one-colour impossibility is a sketch for self-inconsistent robots, while the algorithm assumes robots that keep their chirality.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

/-- **Open question of the survey**: Is there a proof of perpetual triangular-grid exploration by two robots with $\\varphi = 1$ for self-inconsistent robots, or with two colours? -/
def open_triangular_fsync_perpetual_exploration_luminous_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangular_fsync_perpetual) : Prop :=
  Question M (Bound.atMost (fun _ => 2)) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite

end triangular_fsync_perpetual

end exploration_luminous

end Claims
