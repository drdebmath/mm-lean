module

public import MobilityMatters.Formalization.CollaborativeLower

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `tree_n_agents` of the family `collaborative-exploration`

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

section tree_n_agents
-- Variant "Trees with $k = n$ agents".
-- Audit #184 (coordinator ruling of 19 Nov 2026).  Engine finding GA-global, fixed by hub task
-- 362 (26 Nov 2026): `communication = global` is read with the global view, every agent reads
-- the lights of every other agent; [Disser2020General] (pp.1-2) lets agents "communicate globally".
-- `obligation_Disser2020General_tree_n_agents_0` (D², Sect. 2 p.5, breadth-first phases that need
-- the shared map): STATED ONLY (the proof over the co-located run was withdrawn by #362); in the
-- model it is to be met by a local algorithm whose agents record their node and ignore far agents,
-- [Augustine2018Tradeoffs] Thm 6 (p.12, dispersion of n robots in O(D²) rounds on rooted trees,
-- co-located communication; dispersion with k = n visits every node), with the E3 caveat of
-- #180 (2) (argued, not Lean-checked).
-- `obligation_lb_Disser2020General_tree_n_agents_0` (Thm 2.5): the model's programs are among
-- the source's strategies, so the row is implied by Thm 2.5 (argued); the proof over the
-- co-located run was withdrawn by #362.
-- `obligation_Fraigniaud2006Collective_tree_n_agents_1` (once the survey batch adds the row):
-- [Fraigniaud2006Collective] Lemma 3.3 (p.170, complete communication, any k), here k = n;
-- STATED ONLY, as tree-global R1.

/-- The variant's assumptions, as the survey records them: communication = global, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, team = k-eq-n, timing = sync, topology = tree. -/
def assumptions_tree_n_agents : Assumptions :=
  [("communication", "global"), ("connectivity", "free"), ("direction", "undirected"), ("dynamics", "static"), ("node-ids", "labelled"), ("team", "k-eq-n"), ("timing", "sync"), ("topology", "tree")]

/-- **Survey result [Disser2020General]** (role "best"), on the variant "Trees with $k = n$ agents", under the assumptions communication = global, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, team = k-eq-n, timing = sync, topology = tree: - agents, memory -, time D^2.  Introductory and current best: phase-wise breadth-first search, $D$ phases of $D$ rounds. -/
-- Family-specific source bound; measures are supplied by the graph-agent assembler.
def obligation_Disser2020General_tree_n_agents_0 (M : Model) (hassumptions : M.assumptions = assumptions_tree_n_agents) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  RoundUpper M (fun w => (measures.depth w) ^ 2)

/-- **Survey lower bound [Disser2020General]** on the measure `time`: at least D^2/3.  Bottleneck: online tree revelation.   -/
-- The precondition: deterministic, global communication.
-- The precondition: **existential in $D$**: the hard tree has depth $D=\\lceil\\sqrt{\\log n}\\rceil$ (Theorem 2.5).
-- The precondition: not shown for larger heights.
-- [Disser2020General] Theorem 2.5, p. 5 (proof p. 10): "For every n and every
-- deterministic exploration strategy using k = n agents, there exists a tree T on n
-- vertices and with height D = ω(1) such that the strategy needs at least D²/3 rounds to
-- explore T."  The proof takes m = ⌈√(log n)⌉ (L = 1) for sufficiently large n, and its D
-- does not depend on the strategy.  `DepthSquaredLower` (`CollaborativeLower`): a depth
-- function D → ∞ fixed before the strategy, every n ≥ N0, and D² ≤ 3·time (or the time is
-- unbounded); the `√log` form is not stated (APPROVAL #53 (1/2), E3).  The team k = n is
-- the model's (`team = k-eq-n`).  Transfer from Thm 2.5 argued.  `communication = global`
-- is read with the global view (engine finding GA-global, fixed by hub task 362: every
-- agent reads the lights of every other agent).  The `measures` argument is free; the row counts only at
-- `measures axes_tree_n_agents`, its `_at_model` pin (preview of #53; family follow-up
-- #364).
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 184, from #53).
-- Family-specific source bound; measures are supplied by the graph-agent assembler.
def obligation_lb_Disser2020General_tree_n_agents_0 (M : Model) (hassumptions : M.assumptions = assumptions_tree_n_agents) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  DepthSquaredLower M measures

/-- **Survey lower bound [Disser2020General]** on the measure `time`: at least \\Omega(D).  Bottleneck: distance.   -/
-- The precondition: the root must reach the deepest node.
-- `D` is the height of the rooted tree, the `depth` of this family's measures (as in
-- the `D²` result row of the variant).  The bound is the distance bound
-- ([Disser2020General], Section 1, p. 2: "Clearly, any offline exploration algorithm
-- needs Ω(n/k + D) rounds"; the survey: "the root must reach the deepest node").
-- It is stated in the family's Ω-shape: every algorithm that meets the goal on every
-- admitted instance has admitted instances of arbitrarily large depth on which its
-- time is at least a fixed fraction of the depth (or is unbounded).
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 40).
def obligation_lb_Disser2020General_tree_n_agents_1 (M : Model) (hassumptions : M.assumptions = assumptions_tree_n_agents) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  NeedsOmegaTimeT M (fun w => measures.depth w)

-- **Survey optimality**: the measure `memory` of the variant "Trees with $k = n$ agents" is unknown.  Memory is not bounded in these papers.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Trees with $k = n$ agents" is gap.  $D^2$ is matched only for trees of depth about $\\sqrt{\\log n}$; for other depths the gap is a factor $D$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: For $k=n$ and trees of depth $D$ well above $\\sqrt{\\log n}$ (e.g. $D=\\sqrt n$), is $\\Omega(D^2)$ still necessary?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end tree_n_agents

end collaborative_exploration

end Claims
