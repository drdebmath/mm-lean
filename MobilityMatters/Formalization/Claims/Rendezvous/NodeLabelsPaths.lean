module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `node_labels_paths` of the family `rendezvous`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Rendezvous.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace rendezvous
-- The survey's problem `rendezvous`: Rendezvous
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section node_labels_paths
-- Variant "Anonymous agents on paths and rings with labelled nodes".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, graph-size = locally-finite, node-ids = labelled, timing = sync, topology = ring. -/
def assumptions_node_labels_paths : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("graph-size", "locally-finite"), ("node-ids", "labelled"), ("timing", "sync"), ("topology", "ring")]

/-- **Survey result [Miller2025Fast]** (role "introductory"), on the variant "Anonymous agents on paths and rings with labelled nodes", under the assumptions direction = undirected, dynamics = static, graph-size = locally-finite, node-ids = labelled, timing = sync, topology = ring: - agents, memory -, time O(d^2(\\log^*\\sigma_{\\max})^3).  Conditions the survey records for this result: unbounded memory.  Theorem 5.31 of the arXiv version: each agent knows only the node label of its start node. The algorithms 3-colour the path around the start nodes with an early-stopping version of the Cole–Vishkin algorithm, so that a node with a small node label stops early (Theorem 2.1), and let the colours decide which agent waits while the other searches. On finite paths and rings with $n$ nodes, $O(\\min(n, d^2(\\log^*\\sigma_{\\max})^3))$. -/
-- Restated by review (coordinator, 27 Dec 2026): `O(min(n, d² (log* σ_max)³))` rounds on rings
-- ([Miller2025Fast] Theorem 5.31, p. 62, in the ring form of section 1.3, p. 5).  `logMax` is
-- `max 1 (log* σ_max)`, pinned at the model (`ROW_BINDINGS`).
-- The source's main statement is on the two-way infinite path; the model has rings only, so finite and
-- infinite paths are NOT STATED.  The start distance is `d`, `M.size` is the number `n` of nodes.
def obligation_Miller2025Fast_node_labels_paths_0 (M : Model) (hassumptions : M.assumptions = assumptions_node_labels_paths) (logMax : M.World → ℕ) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite)
      (Bound.bigO (fun w => min (M.size w) (M.startDistance w ^ 2 * logMax w ^ 3)))

/-- **Survey result [Bourreau2026Optimal]** (role "best"), on the variant "Anonymous agents on paths and rings with labelled nodes", under the assumptions direction = undirected, dynamics = static, graph-size = locally-finite, node-ids = labelled, timing = sync, topology = ring: - agents, memory -, time O(d\\log^*\\sigma_{\\min}).  Conditions the survey records for this result: unbounded memory.  Theorem 1.1 (arXiv v2), on the two-way infinite path, counting rounds from the wake-up of the earlier agent; Corollary 1.2 gives $O(\\min(n, d\\log^*\\sigma_{\\min}))$ on finite paths and rings with $n$ nodes, and Remark 5.1 a faster bound when a start node is near an end of a finite path. Since $\\sigma_{\\min}\\le\\sigma_{\\max}$ it is never slower than $O(d\\log^*\\sigma_{\\max})$. It improves the $O(d^2(\\log^*\\sigma_{\\max})^3)$ algorithm of [Miller2025Fast] for unknown $d$, and needs no knowledge of $d$ to match their $O(d\\log^*\\sigma_{\\max})$ algorithm for known $d$. -/
-- Restated by review (coordinator, 27 Dec 2026): `O(min(n, d log* σ_min))` rounds on rings
-- ([Bourreau2026Optimal] Corollary 1.2, p. 3, the ring form of Theorem 1.1).  `logMin` is
-- `max 1 (log* σ_min)`, `σ_min` the smallest node label within distance `d` of a start node, pinned at
-- the model (`ROW_BINDINGS`).
-- The source's main statement is on the two-way infinite path; the model has rings only, so finite and
-- infinite paths are NOT STATED.  The start distance is `d`, `M.size` is the number `n` of nodes.
def obligation_Bourreau2026Optimal_node_labels_paths_1 (M : Model) (hassumptions : M.assumptions = assumptions_node_labels_paths) (logMin : M.World → ℕ) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite)
      (Bound.bigO (fun w => min (M.size w) (M.startDistance w * logMin w)))

/-- **Survey result [Miller2025Fast]** (role "other"), on the variant "Anonymous agents on paths and rings with labelled nodes", under the assumptions direction = undirected, dynamics = static, graph-size = locally-finite, node-ids = labelled, timing = sync, topology = ring: - agents, memory -, time O(d\\log^*\\sigma_{\\max}).  Conditions the survey records for this result: knows $d$; unbounded memory.  Theorem 4.2: optimal when $d$ is known. If each agent also knows its position relative to the node with the smallest node label, $O(d)$ rounds suffice for any delay (Theorem 3.4). -/
-- Restated by review (coordinator, 27 Dec 2026): agents that know `d` meet within `O(min(n, d log* σ_max))` rounds on
-- rings ([Miller2025Fast] Theorem 4.2, p. 23, in the ring form of section 1.3, p. 5).  `logMax` is
-- `max 1 (log* σ_max)`, pinned at the model (`ROW_BINDINGS`).
-- The source's main statement is on the two-way infinite path; the model has rings only, so finite and
-- infinite paths are NOT STATED.  The start distance is `d`, `M.size` is the number `n` of nodes.
-- NOT STATED: Theorem 3.4.
def obligation_Miller2025Fast_node_labels_paths_2 (M : Model) (hassumptions : M.assumptions = assumptions_node_labels_paths) (logMax : M.World → ℕ) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite)
      (Bound.bigO (fun w => min (M.size w) (M.startDistance w * logMax w)))

-- **Survey lower bound [Miller2025Fast]** on the measure `time`: at least \\Omega(d\\log^*\\sigma_{\\max}).  Bottleneck: symmetry breaking.  Theorems 4.9 and 4.10 of the arXiv version (their $D$ is $d$ and their $\\ell$ is $\\sigma_{\\max}$ here). On finite paths and rings with $n$ nodes the bound becomes $\\Omega(\\min(n, d\\log^*\\sigma_{\\max}))$ (Section 1.3).
-- The precondition: an algorithm that always meets within $\\frac{1}{16\\kappa}\\log^*\\sigma_{\\max}$ rounds from adjacent start nodes would give a 3-colouring algorithm for labelled paths in the LOCAL model faster than Linial's lower bound allows ($\\kappa$ the constant of their colouring algorithm; Theorem 4.9); for $d > 1$, $d - 1$ nodes inserted between consecutive nodes reduce to $d = 1$ (Theorem 4.10).
-- The precondition: a two-way infinite path made of consecutive segments, each labelled so that 3-colouring it needs time close to Linial's bound.
-- The precondition: holds even with simultaneous start, known $d$ and a global sense of direction.
-- The bound \\Omega(d\\log^*\\sigma_{\\max}) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `memory` of the variant "Anonymous agents on paths and rings with labelled nodes" is unknown.  Memory is unbounded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Anonymous agents on paths and rings with labelled nodes" is tight.  $\\Theta(d\\log^*\\sigma_{\\max})$ in the worst case: the lower bound uses paths whose node labels all have the same $\\log^*$, so there $\\sigma_{\\min}$ and $\\sigma_{\\max}$ give the same bound.
-- The survey does not record a value for this measure that the model can
-- state, so no proposition is stated for it; the survey's own words are in
-- the text above.

end node_labels_paths

end rendezvous

end Claims
