module

public import MobilityMatters.Formalization.Framework.Real
public import MobilityMatters.Formalization.TeamFromInstance.Programs

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `cycles_randomized` of the family `online-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/OnlineExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace online_exploration
-- The survey's problem `online-exploration`: Online exploration of weighted graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section cycles_randomized
-- Variant "Weighted cycles, randomized agent".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, direction = undirected, dynamics = static, node-ids = labelled, topology = ring. -/
def assumptions_cycles_randomized : Assumptions :=
  [("algorithm", "randomized"), ("direction", "undirected"), ("dynamics", "static"), ("node-ids", "labelled"), ("topology", "ring")]

/-- **Survey result [Baligacs2026Randomization]** (role "best"), on the variant "Weighted cycles, randomized agent", under the assumptions algorithm = randomized, direction = undirected, dynamics = static, node-ids = labelled, topology = ring: - agents, memory -, time 1+\\tfrac{(3-\\sqrt2)^2}{8}.  Conditions the survey records for this result: oblivious adversary; the analysis also holds against an adversary that adapts in a limited way to the random choices.  Introductory and current best (Theorem 2), about $1.3144$: RandHeavyTest with parameter $1/2$ crosses the edge ahead when $b \\le \\tfrac32 a + d$ and otherwise with probability $a/(2(b-d-a))$. The proof is a supermartingale argument with a stopping time. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most (1 + (((3 - Real.sqrt (2)) ^ 2) / 8)).
def obligation_Baligacs2026Randomization_cycles_randomized_0 (M : Model) (hassumptions : M.assumptions = assumptions_cycles_randomized) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost (1 + (((3 - Real.sqrt (2)) ^ 2) / 8)))

/-- **Survey lower bound [Baligacs2026Randomization]** on the measure `time`: at least 1+\\tfrac{\\sqrt2}{8+3\\sqrt2}.  Bottleneck: online graph revelation.  About $1.1155$. -/
-- The precondition: any randomized algorithm, against an adversary that fixes the cycle in advance (oblivious).
-- The precondition: Yao's principle on three cycles of four nodes that look the same from the start node (Theorem 3).
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below (1 + (Real.sqrt (2) / (8 + (3 * Real.sqrt (2))))).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, (1 + (Real.sqrt (2) / (8 + (3 * Real.sqrt (2))))) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Baligacs2026Randomization_cycles_randomized_0 (M : Model) (hassumptions : M.assumptions = assumptions_cycles_randomized) : Prop :=
  RNeeds M (1 + (Real.sqrt (2) / (8 + (3 * Real.sqrt (2)))))

/-- **Survey lower bound [Baligacs2026Randomization]** on the measure `time`: at least \\tfrac{1+\\sqrt2}{2}.  Bottleneck: online graph revelation.  About $1.2071$. -/
-- The precondition: only for forward-greedy algorithms: those that cross the edge ahead whenever its weight $b$ is at most $a + d$, the cost of turning back to the unvisited end of the other boundary edge; RandHeavyTest is one (Theorem 4).
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below ((1 + Real.sqrt (2)) / 2).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, ((1 + Real.sqrt (2)) / 2) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
-- The precondition on the **programs** (reviewed table `PROGRAM_CLASS`):
-- the obligation is stated over `M.onPrograms programs`, the programs of the class only.
-- The class: the forward-greedy algorithms of [Baligacs2026Randomization], bound as `OnlineExploration.VisitingModels.ForwardGreedy`.
-- A restricted lower bound counts only with a solver in the class
-- (`Model.ProgramsMet`).
def obligation_lb_Baligacs2026Randomization_cycles_randomized_1 (M : Model) (hassumptions : M.assumptions = assumptions_cycles_randomized) (programs : M.Algo → Prop) : Prop :=
  RNeeds (M.onPrograms programs) ((1 + Real.sqrt (2)) / 2)

-- **Survey optimality**: the measure `time` of the variant "Weighted cycles, randomized agent" is tight.  Constants: between $1.1155$ and $1.3144$ (between $1.2071$ and $1.3144$ for forward-greedy algorithms).
-- Not stated (reviewed optimality, hub task 299, coordinator ruling of 23 Nov 2026, R4): 1.1155
-- against 1.3144 is a gap, not tightness (the survey's own note).  [Baligacs2026Randomization]
-- p.3: Theorem 2 (RandHeavyTest_0.5 has competitive ratio at most 1+(3-sqrt2)^2/8, about 1.314)
-- and Theorem 3 (every randomized algorithm has competitive ratio at least 1+sqrt2/(8+3sqrt2),
-- about 1.116); the two constants differ (1+sqrt2/(8+3sqrt2) < 1+(3-sqrt2)^2/8, machine-checked
-- in the scratch of hub task 299). Both bounds can hold together without determining the optimal ratio.
-- The survey status "tight" goes to the coordinator's survey-data batch.

-- **Open question of the survey**: Determine the randomized competitive ratio on cycles: $1.1155$ against $1.3144$ [Baligacs2026Randomization].
-- Not stated (hub task 299, coordinator ruling of 23 Nov 2026, R5): the family has no model of
-- weighted cycles (no expected cost over OPT; coordinator model task G2 of #299), so the least
-- randomized competitive ratio, known to lie in [1+sqrt2/(8+3sqrt2), 1+(3-sqrt2)^2/8]
-- ([Baligacs2026Randomization] Thms 2-3, p.3), cannot be stated; it was the placeholder `True`.
-- The question is the survey's own, from the gap between Theorems 2 and 3.

-- **Open question of the survey**: Must an optimal randomized algorithm on cycles be forward-greedy [Baligacs2026Randomization]?
-- Not stated (hub task 299, coordinator ruling of 23 Nov 2026, R6): the family has no model of
-- weighted cycles (coordinator model task G2 of #299) and the forward-greedy class is not
-- defined in Lean; it was the placeholder `True`.  Source: [Baligacs2026Randomization] p.6:
-- "it is unclear whether an optimal randomized algorithm for cycle exploration should
-- necessarily be forward-greedy".

end cycles_randomized

end online_exploration

end Claims
