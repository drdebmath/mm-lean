module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `torus_fsync_perpetual_phi2` of the family `exploration-luminous`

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

section torus_fsync_perpetual_phi2
-- Variant "Tori, FSYNC, perpetual, no chirality, $\\varphi = 2$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = torus, scheduler = fsync, visibility = phi-2. -/
def assumptions_torus_fsync_perpetual_phi2 : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "perpetual"), ("memory", "lights"), ("network", "torus"), ("scheduler", "fsync"), ("visibility", "phi-2")]

/-- **Survey result [Darwich2023Torus]** (role "best"), on the variant "Tori, FSYNC, perpetual, no chirality, $\\varphi = 2$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = torus, scheduler = fsync, visibility = phi-2: 3 agents, 3 colours, memory -, time -.  Conditions the survey records for this result: exclusive: no two robots ever share a node or traverse an edge together; opaque robots; torus with both sides at least $k\\varphi + 1$; self-inconsistent robots.  Algorithm $A_2$, designed for $\\varphi = 1$. -/
def obligation_Darwich2023Torus_torus_fsync_perpetual_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_torus_fsync_perpetual_phi2) : Prop :=
  Claim M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

/-- **Survey result [Darwich2023Torus]** (role "other"), on the variant "Tori, FSYNC, perpetual, no chirality, $\\varphi = 2$", under the assumptions direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = torus, scheduler = fsync, visibility = phi-2: 5 agents, 1 colours, memory -, time -.  Conditions the survey records for this result: exclusive: no two robots ever share a node or traverse an edge together; opaque robots; torus with both sides at least $k\\varphi + 1$; self-inconsistent robots.  Algorithm $A_4$: oblivious robots; three oblivious robots cannot (Theorem 2), so four or five is open for $c = 1$. -/
def obligation_Darwich2023Torus_torus_fsync_perpetual_phi2_1 (M : Model) (hassumptions : M.assumptions = assumptions_torus_fsync_perpetual_phi2) : Prop :=
  Claim M (Bound.atMost (fun _ => 5)) (Bound.atMost (fun _ => 1)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Darwich2023Torus]** on the measure `agents`: at least 3.  Bottleneck: symmetry breaking.   -/
-- The precondition: two robots (Theorem 1).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the adversary chooses the torus ("two robots that travel together follow an integer vector, which fails on tori whose sides are multiples of its components"), so the argument picks a torus for the algorithm, and the per-instance reading claims the failure on every torus; the survey's bound is the variant's.
-- The survey's record: bound "3"; preconditions "two robots (Theorem 1)".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Darwich2023Torus_torus_fsync_perpetual_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_torus_fsync_perpetual_phi2) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Tori, FSYNC, perpetual, no chirality, $\\varphi = 2$" is tight.  Three. -/
def obligation_optimal_agents_torus_fsync_perpetual_phi2 (M : Model) (hassumptions : M.assumptions = assumptions_torus_fsync_perpetual_phi2) : Prop :=
  AgentComplexityIs M 3

-- **Survey optimality**: the measure `colours` of the variant "Tori, FSYNC, perpetual, no chirality, $\\varphi = 2$" is tight.  Constant on both sides, so tight up to a constant: two against three, for three robots. The exact number is open.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

/-- **Open question of the survey**: Can four oblivious robots with $\\varphi = 2$ explore a torus perpetually without chirality? -/
def open_torus_fsync_perpetual_phi2_exploration_luminous_0 (M : Model) (hassumptions : M.assumptions = assumptions_torus_fsync_perpetual_phi2) : Prop :=
  Question M (Bound.atMost (fun _ => 4)) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

end torus_fsync_perpetual_phi2

end exploration_luminous

end Claims
