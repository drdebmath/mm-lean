module

public import MobilityMatters.Formalization.CollaborativeLower

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `tree_global` of the family `collaborative-exploration`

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

section tree_global
-- Variant "Trees, complete communication".

/-- The variant's assumptions, as the survey records them: communication = global, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, timing = sync, topology = tree. -/
def assumptions_tree_global : Assumptions :=
  [("communication", "global"), ("connectivity", "free"), ("direction", "undirected"), ("dynamics", "static"), ("node-ids", "labelled"), ("timing", "sync"), ("topology", "tree")]

/-- **Survey result [Fraigniaud2006Collective]** (role "introductory"), on the variant "Trees, complete communication", under the assumptions communication = global, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, timing = sync, topology = tree: - agents, memory -, time O(D + n/\\log k).  Works already with write-read communication at nodes; $O(k/\\log k)$-competitive. The analysis is tight on a tree of [Higashikawa2014Online]. -/
-- Family-specific source bound; measures are supplied by the graph-agent assembler.
def obligation_Fraigniaud2006Collective_tree_global_0 (M : Model) (hassumptions : M.assumptions = assumptions_tree_global) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  RoundUpper M (fun w => measures.depth w + ((M.size w + Nat.log2 (max 2 (M.team w)) - 1) / Nat.log2 (max 2 (M.team w))))

/-- **Survey result [Cosson2023BFDN]** (role "other"), on the variant "Trees, complete communication", under the assumptions communication = global, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, timing = sync, topology = tree: - agents, memory -, time \\tfrac{2n}{k}+D^2(\\min\\{\\log\\Delta,\\log k\\}+2).  Breadth-first depth-next; optimal when $D=o(\\sqrt n)$. -/
-- Family-specific source bound; measures are supplied by the graph-agent assembler.
def obligation_Cosson2023BFDN_tree_global_1 (M : Model) (hassumptions : M.assumptions = assumptions_tree_global) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  RoundOverhead M (fun w => ((M.size w + M.team w - 1) / M.team w)) (fun w => (measures.depth w) ^ 2 * (min (Nat.log2 (max 2 (measures.maxDegree w))) (Nat.log2 (max 2 (M.team w))) + 2))

/-- **Survey result [Cosson2024Mining]** (role "other"), on the variant "Trees, complete communication", under the assumptions communication = global, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, timing = sync, topology = tree: - agents, memory -, time \\tfrac{2n}{k}+O(k^{\\log_2 k-1}D).  First ratio below $k/\\log k$: $O(k/\\exp(\\sqrt{\\ln 2\\ln k}))$. -/
-- Family-specific source bound; measures are supplied by the graph-agent assembler.
def obligation_Cosson2024Mining_tree_global_2 (M : Model) (hassumptions : M.assumptions = assumptions_tree_global) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  RoundOverhead M (fun w => ((M.size w + M.team w - 1) / M.team w)) (fun w => ⌈Real.rpow ((M.team w : ℕ) : ℝ) (Real.log ((M.team w : ℕ) : ℝ) / Real.log 2 - 1)⌉₊ * (measures.depth w))

/-- **Survey result [Cosson2024Potential]** (role "other"), on the variant "Trees, complete communication", under the assumptions communication = global, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, timing = sync, topology = tree: - agents, memory -, time \\tfrac{2n}{k}+O(kD).  First polynomial improvement: $O(\\sqrt k)$-competitive by using $\\sqrt k$ of the agents. Current best among peer-reviewed results. -/
-- Family-specific source bound; measures are supplied by the graph-agent assembler.
def obligation_Cosson2024Potential_tree_global_3 (M : Model) (hassumptions : M.assumptions = assumptions_tree_global) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  RoundOverhead M (fun w => ((M.size w + M.team w - 1) / M.team w)) (fun w => (M.team w) * (measures.depth w))

/-- **Survey result [Cosson2026Polylog]** (role "best"), on the variant "Trees, complete communication", under the assumptions communication = global, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, timing = sync, topology = tree: - agents, memory -, time \\tfrac{2n}{k}+O(D\\log^2 k).  $O(\\log^2 k)$-competitive. A September 2026 preprint, not yet peer-reviewed. -/
-- Family-specific source bound; measures are supplied by the graph-agent assembler.
def obligation_Cosson2026Polylog_tree_global_4 (M : Model) (hassumptions : M.assumptions = assumptions_tree_global) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  RoundOverhead M (fun w => ((M.size w + M.team w - 1) / M.team w)) (fun w => (measures.depth w) * (Nat.log2 (max 2 (M.team w))) ^ 2)

/-- **Survey lower bound [Disser2020General]** on the measure `time`: at least \\Omega\\big(\\tfrac{\\log k}{\\log\\log k}\\,(\\tfrac nk + D)\\big).  Bottleneck: online tree revelation.  Before that, a ratio of at least $2-1/k$ on trees of $n = xk^2+1$ nodes, so for $k<\\sqrt n$ (Theorem 3.2 of [Fraigniaud2006Collective], proved with an adversary that answers each choice of an unexplored edge); [Dereniowski2015Fast] state it for deterministic and randomized algorithms. [Dynia2007Maps] prove their bound for deterministic algorithms on trees of $O(tk)$ nodes with $t > k$ (Theorem 1). -/
-- The precondition: deterministic.
-- The precondition: holds with global communication and unbounded memory.
-- The precondition: for $k \\le n\\log^\\kappa n$; first shown by [Dynia2007Maps] for $k<\\sqrt n$.
-- The precondition: the hard instances are trees.
-- [Disser2020General] Theorem 2.1, p. 4 (proof pp. 9-10): "Let c be any positive integer
-- constant. Then for every n and every 1 ≤ k ≤ n log^c n there is some D = D(n,k,c) such
-- that ... for any given deterministic exploration strategy with k agents, there exists a
-- tree T on n vertices and with height D on which the strategy needs
-- Ω((log k / log log k)(n/k + D)) rounds."  `TreeRevelationLower` (`CollaborativeLower`):
-- the constant C and the threshold N0 come first (they depend on the exponent κ, the
-- paper's c); D is chosen before the strategy.  The transfer to the engine's local
-- programs is argued, not Lean-checked: local programs are among the paper's strategies,
-- labelled nodes make no difference (p. 2), the `arrival` ports reveal nothing when the
-- parent edge has port 0 (finding E4).  The `measures` argument is free; the row counts
-- only at `measures axes_tree_global`, its `_at_model` pin (hub task 183 ruling (3)).
-- The note's ratio 2 - 1/k ([Fraigniaud2006Collective] Theorem 3.2, p. 173) is text only.
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 183, from #53).
-- Family-specific source bound; measures are supplied by the graph-agent assembler.
def obligation_lb_Disser2020General_tree_global_0 (M : Model) (hassumptions : M.assumptions = assumptions_tree_global) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  ∀ κ : ℕ, 1 ≤ κ → TreeRevelationLower M measures κ

-- **Survey optimality**: the measure `memory` of the variant "Trees, complete communication" is unknown.  Memory is not bounded in these papers.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Trees, complete communication" is near.  $O(\\log^2 k)$ versus $\\Omega(\\log k/\\log\\log k)$ competitive: about a $\\log k\\log\\log k$ factor (upper bound from a preprint; the peer-reviewed gap is $O(\\sqrt k)$ versus the same lower bound).
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Determine the competitive ratio of synchronous collective tree exploration: between $\\Omega(\\log k/\\log\\log k)$ and $O(\\log^2 k)$.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Do randomized algorithms help? A randomized lower bound of $\\Omega(\\sqrt{\\log k}/\\log\\log k)$ is attributed to Ortolf and Schindelhauer (SPAA 2012), not checked here. Cosson and Massoulié conjecture they do not [Cosson2025Asynchronous].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end tree_global

end collaborative_exploration

end Claims
