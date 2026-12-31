module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `recolourable_cactus` of the family `exploration-recolourable`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ExplorationRecolourable.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration_recolourable
-- The survey's problem `exploration-recolourable`: Exploration of recolourable graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section recolourable_cactus
-- Variant "Recolourable nodes on cacti".

/-- The variant's assumptions, as the survey records them: colouring = uniform, direction = undirected, dynamics = static, memory = oblivious, network = cactus, ports = none, recolouring = unrestricted, termination = return, view = neighbours. -/
def assumptions_recolourable_cactus : Assumptions :=
  [("colouring", "uniform"), ("direction", "undirected"), ("dynamics", "static"), ("memory", "oblivious"), ("network", "cactus"), ("ports", "none"), ("recolouring", "unrestricted"), ("termination", "return"), ("view", "neighbours")]

/-- **Survey result [Takahashi2025Recolorable]** (role "other"), on the variant "Recolourable nodes on cacti", under the assumptions colouring = uniform, direction = undirected, dynamics = static, memory = oblivious, network = cactus, ports = none, recolouring = unrestricted, termination = return, view = neighbours: - agents, 5 colours, memory 0, time -.  Theorem 3: cacti are φ-free. Uses the three colours $d_0, d_1, d_2$ to keep a directed acyclic graph that guides forward moves and backtracking. Time not analysed. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Takahashi2025Recolorable_recolourable_cactus_0 (M : Model) (hassumptions : M.assumptions = assumptions_recolourable_cactus) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 5)) (Bound.exact 0) (Bound.finite)

/-- **Survey result [Hiraoka2026Block]** (role "best"), on the variant "Recolourable nodes on cacti", under the assumptions colouring = uniform, direction = undirected, dynamics = static, memory = oblivious, network = cactus, ports = none, recolouring = unrestricted, termination = return, view = neighbours: - agents, 4 colours, memory 0, time O(n).  Conditions the survey records for this result: holds for every graph whose blocks are cycles or complete bipartite graphs.  Theorem 6. Introductory for four colours and current best. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Hiraoka2026Block_recolourable_cactus_1 (M : Model) (hassumptions : M.assumptions = assumptions_recolourable_cactus) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 4)) (Bound.exact 0) (Bound.bigO (fun w => M.size w))

/-- **Survey lower bound [Hiraoka2026Block]** on the measure `colours`: at least 4.  Bottleneck: indistinguishable starts.   -/
-- The precondition: subcubic pseudotrees, which are cacti (Theorem 13).
-- The precondition: computer-assisted (SAT certificate checked with DRAT).
-- [Hiraoka2026Block] Theorem 13, p. 15: "No single rule with at most three colors explores
-- every subcubic pseudotree" (computer-assisted; pseudotrees are cacti).  Read uniformly over
-- the cacti.
-- The per-instance shape is false: one instance alone may need fewer colours
-- (`lb_Hiraoka2026Block_recolourable_cactus_0_false`).
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 6817).
def obligation_lb_Hiraoka2026Block_recolourable_cactus_0 (M : Model) (hassumptions : M.assumptions = assumptions_recolourable_cactus) : Prop :=
  QuestionT M Bound.finite (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite

/-- **Survey lower bound [Bojko2022Dual]** on the measure `time`: at least \\Omega(n).  Bottleneck: every node visited.   -/
-- The precondition: trivial: any agent must visit all $n$ nodes (stated for trees in [Bojko2022Dual]).
def obligation_lb_Bojko2022Dual_recolourable_cactus_1 (M : Model) (hassumptions : M.assumptions = assumptions_recolourable_cactus) : Prop :=
  NeedsOmegaTime M (fun w => M.size w)

/-- **Survey optimality**: the measure `colours` of the variant "Recolourable nodes on cacti" is tight.  Exactly 4 (counting $c_0$); the lower bound is computer-assisted. -/
def obligation_optimal_colours_recolourable_cactus (M : Model) (hassumptions : M.assumptions = assumptions_recolourable_cactus) : Prop :=
  ColourComplexityIs M 4

/-- **Survey optimality**: the measure `memory` of the variant "Recolourable nodes on cacti" is tight.  Zero bits. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_optimal_memory_recolourable_cactus (M : Model) (hassumptions : M.assumptions = assumptions_recolourable_cactus) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 4)) (Bound.exact 0) (Bound.bigO (fun w => M.size w))

/-- **Survey optimality**: the measure `time` of the variant "Recolourable nodes on cacti" is tight.  $\\Theta(n)$. -/
-- Read on the admitted instances (`ThetaBoundTimeT`, defect queue item 30): the old
-- shape read its claim on every world and grew the size, not the bound.
def obligation_optimal_time_recolourable_cactus (M : Model) (hassumptions : M.assumptions = assumptions_recolourable_cactus) : Prop :=
  ThetaBoundTimeT M (Bound.finite) (Bound.atMost (fun _ => 4)) (Bound.exact 0) (Bound.bigO (fun w => M.size w)) (fun w => M.size w)

-- **Open question of the survey**: Is four colours enough for φ-free graphs, or for graphs of maximum degree three? Both lie between 4 and 5 [Hiraoka2026Block].
-- Not stated.  The question is about φ-free graphs and graphs of maximum degree three, and the
-- network of the variant is a cactus, where four colours are enough ([Hiraoka2026Block] Theorem 6).
-- The earlier reading over the cacti is false:
-- `open_recolourable_cactus_exploration_recolourable_0_false` (hub task 6817).

end recolourable_cactus

end exploration_recolourable

end Claims
