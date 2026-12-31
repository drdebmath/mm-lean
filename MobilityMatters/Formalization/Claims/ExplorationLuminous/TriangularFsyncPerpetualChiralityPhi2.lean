module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `triangular_fsync_perpetual_chirality_phi2` of the family `exploration-luminous`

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

section triangular_fsync_perpetual_chirality_phi2
-- Variant "Triangular grids, FSYNC, perpetual, chirality, $\\varphi = 2$".

/-- The variant's assumptions, as the survey records them: chirality = common, direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = triangular, scheduler = fsync, visibility = phi-2. -/
def assumptions_triangular_fsync_perpetual_chirality_phi2 : Assumptions :=
  [("chirality", "common"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "perpetual"), ("memory", "lights"), ("network", "triangular"), ("scheduler", "fsync"), ("visibility", "phi-2")]

/-- **Survey result [Das2025Triangular]** (role "best"), on the variant "Triangular grids, FSYNC, perpetual, chirality, $\\varphi = 2$", under the assumptions chirality = common, direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = triangular, scheduler = fsync, visibility = phi-2: 2 agents, 2 colours, memory -, time -.  Conditions the survey records for this result: initial configuration: two robots on one column or diagonal line within distance two, coloured $L$ and $F$; at least four columns of at least four nodes; no two robots share a node.  Introductory and current best (algorithm $A^{VRL}_{222}$, Section 5), built like $A^{VRL}_{123}$ with a single leader colour. -/
def obligation_Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangular_fsync_perpetual_chirality_phi2) : Prop :=
  Claim M (Bound.atMost (fun _ => 2)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Das2025Triangular]** on the measure `agents`: at least 2.  Bottleneck: symmetry breaking.   -/
-- The precondition: one robot, any number of colours and any finite $\\varphi$ (Theorem 3.1).
-- The precondition: proof sketch only.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: a robot far from the border is moved back and forth by the adversary, which needs a large enough grid; a single robot meets the goal on a grid of one or two nodes, so the per-instance reading is false; the survey's bound is the variant's.
-- The survey's record: bound "2"; preconditions "one robot, any number of colours and any finite $\\varphi$ (Theorem 3.1)"; "proof sketch only".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangular_fsync_perpetual_chirality_phi2) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Triangular grids, FSYNC, perpetual, chirality, $\\varphi = 2$" is tight.  Two. -/
def obligation_optimal_agents_triangular_fsync_perpetual_chirality_phi2 (M : Model) (hassumptions : M.assumptions = assumptions_triangular_fsync_perpetual_chirality_phi2) : Prop :=
  AgentComplexityIs M 2

-- **Survey optimality**: the measure `colours` of the variant "Triangular grids, FSYNC, perpetual, chirality, $\\varphi = 2$" is unknown.  The one-colour impossibility of [Das2025Triangular] (Theorem 3.2) is argued for self-inconsistent robots without chirality.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end triangular_fsync_perpetual_chirality_phi2

end exploration_luminous

end Claims
