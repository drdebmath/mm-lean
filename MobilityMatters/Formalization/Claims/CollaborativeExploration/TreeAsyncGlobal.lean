module

public import MobilityMatters.Formalization.CollaborativeBounds

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `tree_async_global` of the family `collaborative-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/CollaborativeExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds

namespace collaborative_exploration
-- The survey's problem `collaborative-exploration`: Collaborative exploration
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section tree_async_global
-- Variant "Trees, asynchronous, complete communication".

/-- The variant's assumptions, as the survey records them: communication = global, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, topology = tree. -/
def assumptions_tree_async_global : Assumptions :=
  [("communication", "global"), ("connectivity", "free"), ("direction", "undirected"), ("dynamics", "static"), ("node-ids", "labelled"), ("topology", "tree")]

/-- **Survey result [Cosson2023BFDN]** (role "introductory"), on the variant "Trees, asynchronous, complete communication", under the assumptions communication = global, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, topology = tree: - agents, memory -, time 2n+kD^2(\\log k+2).  Proposition 6: adversarial break-downs, the setting later formalised as asynchronous exploration; stated as an average of $2n/k+D^2(\\log k+2)$ moves per agent. -/
-- Family-specific source bound; measures are supplied by the graph-agent assembler.
def obligation_Cosson2023BFDN_tree_async_global_0 (M : Model) (hassumptions : M.assumptions = assumptions_tree_async_global) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  MoveOverhead M measures (fun w => (M.team w) * (measures.depth w) ^ 2 * ((Nat.log2 (max 2 (M.team w))) + 2))

/-- **Survey result [Cosson2024Potential]** (role "other"), on the variant "Trees, asynchronous, complete communication", under the assumptions communication = global, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, topology = tree: - agents, memory -, time 2n+O(k^2D). -/
-- Family-specific source bound; measures are supplied by the graph-agent assembler.
def obligation_Cosson2024Potential_tree_async_global_1 (M : Model) (hassumptions : M.assumptions = assumptions_tree_async_global) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  MoveOverhead M measures (fun w => (M.team w) ^ 2 * (measures.depth w))

/-- **Survey result [Cosson2026Polylog]** (role "best"), on the variant "Trees, asynchronous, complete communication", under the assumptions communication = global, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, topology = tree: - agents, memory -, time 2n+O(kD\\log^2 k).  Order-optimal regret. Preprint (2026). -/
-- Family-specific source bound; measures are supplied by the graph-agent assembler.
def obligation_Cosson2026Polylog_tree_async_global_2 (M : Model) (hassumptions : M.assumptions = assumptions_tree_async_global) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  MoveOverhead M measures (fun w => (M.team w) * (measures.depth w) * (Nat.log2 (max 2 (M.team w))) ^ 2)

/-- **Survey lower bound [Cosson2025Asynchronous]** on the measure `time`: at least \\Omega(\\log^2 k)\\cdot(n+kD).  Bottleneck: adversarial activation.  Equivalently, any $\\mathrm{CR}(k)(n+kD)$-move algorithm has $\\mathrm{CR}(k)=\\Omega(\\log^2 k)$. -/
-- The precondition: asynchronous: the adversary picks the agent that moves.
-- The precondition: centralised or distributed.
-- The precondition: from a layered-graph-traversal lower bound.
-- [Cosson2025Asynchronous] Theorem 3.2 (p. 7-8; p. 9-10 of v2): "Any asynchronous collective tree
-- exploration algorithm that explores any tree with n nodes and depth D in at most O(c(k)(n+kD)) moves
-- satisfies c(k) = Ω(log² k)."  Moves are activations summed over the agents.  Every algorithm that
-- solves every admitted instance has admitted instances with arbitrarily large teams `k` on which
-- `log² k · (n + kD) ≤ C · b + C` for every bound `b` on its moves.  This is the second half of
-- `obligation_optimal_time_tree_async_global`.  The `measures` argument is free; the row counts only at
-- the measures of its `_at_model` pin.
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 53).
-- Family-specific source bound; measures are supplied by the graph-agent assembler.
def obligation_lb_Cosson2025Asynchronous_tree_async_global_0 (M : Model) (hassumptions : M.assumptions = assumptions_tree_async_global) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  MoveRegretLower M measures

-- **Survey optimality**: the measure `memory` of the variant "Trees, asynchronous, complete communication" is unknown.  Memory is not bounded in these papers.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `time` of the variant "Trees, asynchronous, complete communication" is tight.  Regret $O(\\log^2 k)$ matches $\\Omega(\\log^2 k)$; both bounds are from preprints. -/
-- Family-specific source bound; measures are supplied by the graph-agent assembler.
def obligation_optimal_time_tree_async_global (M : Model) (hassumptions : M.assumptions = assumptions_tree_async_global) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  MoveOverhead M measures (fun w => (M.team w) * (measures.depth w) * (Nat.log2 (max 2 (M.team w))) ^ 2) ∧ MoveRegretLower M measures

end tree_async_global

end collaborative_exploration

end Claims
