module

public import MobilityMatters.Formalization.Framework.Real
public import MobilityMatters.Formalization.Framework.RealQuantity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `estimates_complete` of the family `online-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/OnlineExploration.lean` imports the files of all its variants.

| Source | Lean declaration | Status |
|---|---|---|
| Gehnen2025Graph Corollary 8, p. 11 | `obligation_Gehnen2025Graph_estimates_complete_0` | STATED ONLY |
| Gehnen2025Graph Theorem 10, p. 12 | `obligation_lb_Gehnen2025Graph_estimates_complete_0` | STATED ONLY |
| Gehnen2025Graph Corollary 8 and Theorem 10 | `obligation_optimal_time_estimates_complete` | STATED ONLY |
-/

namespace Claims

open MobilityMatters.Formalization

namespace online_exploration
-- The survey's problem `online-exploration`: Online exploration of weighted graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section estimates_complete
-- Variant "Complete graphs, uniform weight estimates".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, knowledge = estimates, node-ids = labelled, topology = complete. -/
def assumptions_estimates_complete : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("knowledge", "estimates"), ("node-ids", "labelled"), ("topology", "complete")]

/-- **Survey result [Gehnen2025Graph]** (role "best"), on the variant "Complete graphs, uniform weight estimates", under the assumptions direction = undirected, dynamics = static, knowledge = estimates, node-ids = labelled, topology = complete: - agents, memory -, time \\tfrac{1+\\vartheta}{2}.  Conditions the survey records for this result: every weight announced in $[1, \\vartheta]$ with $\\vartheta < 2$; start and end nodes distinct; unbounded computation.  Introductory and current best (Theorem 6, Corollary 8): after every step, recompute a walk through the unvisited nodes that is shortest when unrevealed weights take their upper ends. On such graphs it takes the cheapest edge to an unvisited node (Lemma 7). The same holds on every graph in which each path extends to a Hamiltonian path to the end node, including $K_{j,j}$ and $K_{j+1,j}$ (Corollary 9). -/
-- Hub task 300 (EC1), Gehnen2025Graph Theorem 6 and Corollary 8, PDF pp. 10–11.
-- Read on `model_estimates_complete_vartheta`: complete graphs with uniform intervals
-- and distinct start and end nodes. The real cost is travelled weight / offline optimum.
-- `RClaimAt` uses one algorithm on all admitted instances with ϑ < 2. STATED ONLY.
def obligation_Gehnen2025Graph_estimates_complete_0 (M : Model.WithReal "estimateRatio") (hassumptions : M.assumptions = assumptions_estimates_complete) : Prop :=
  RClaimAt M.toModel (Bound.finite) (Bound.finite) (Bound.finite) (fun w => M.q w < 2)
      (fun w => ((1 : ℝ) + M.q w) / 2)

/-- **Survey lower bound [Gehnen2025Graph]** on the measure `time`: at least \\tfrac{1+\\vartheta}{2}.  Bottleneck: online graph revelation. -/
-- Task 60 step 2b(a), approved preview E2, Gehnen2025Graph Theorem 10, PDF p. 12.
-- The bound is a supremum for deterministic algorithms, with the witness at the same
-- ϑ in [1, 2]. Remark 11 (ϑ > 2) and the bipartite bound remain NOT STATED.
-- Read on `model_estimates_complete_vartheta`. STATED ONLY.
-- The precondition: complete graph on $2j$ nodes, every weight announced in $[1, \\vartheta]$, $\\vartheta \\le 2$.
-- The precondition: edges at the first $j$ nodes visited have weight 1, edges revealed later weight $\\vartheta$ (Theorem 10); for $\\vartheta > 2$ the same construction gives $3/2$ (Remark 11), and an analogous one works on $K_{j,j}$.
def obligation_lb_Gehnen2025Graph_estimates_complete_0 (M : Model.WithReal "estimateRatio") (hassumptions : M.assumptions = assumptions_estimates_complete) : Prop :=
  RNeedsAt M.toModel M.q (fun w => (1 : ℝ) ≤ M.q w ∧ M.q w ≤ 2)
    (fun w => ((1 : ℝ) + M.q w) / 2)

/-- **Survey optimality**: the measure `time` of the variant "Complete graphs, uniform weight estimates" is tight.  Exactly $\\tfrac{1+\\vartheta}{2}$ for $\\vartheta < 2$. -/
-- Task 60 step 2b(a), approved preview E3, Gehnen2025Graph Corollary 8 and Theorem 10,
-- PDF pp. 11–12. Both halves read the real competitive ratio for ϑ < 2.
-- Read on `model_estimates_complete_vartheta`. STATED ONLY.
def obligation_optimal_time_estimates_complete (M : Model.WithReal "estimateRatio") (hassumptions : M.assumptions = assumptions_estimates_complete) : Prop :=
  RClaimAt M.toModel (Bound.finite) (Bound.finite) (Bound.finite) (fun w => M.q w < 2)
      (fun w => ((1 : ℝ) + M.q w) / 2) ∧
    RNeedsAt M.toModel M.q (fun w => (1 : ℝ) ≤ M.q w ∧ M.q w < 2)
      (fun w => ((1 : ℝ) + M.q w) / 2)

end estimates_complete

end online_exploration

end Claims
