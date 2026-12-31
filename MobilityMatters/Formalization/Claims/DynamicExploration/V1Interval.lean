module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `v_1_interval` of the family `dynamic-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/DynamicExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace dynamic_exploration
-- The survey's problem `dynamic-exploration`: Exploration of dynamic graphs by teams
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section v_1_interval
-- Variant "Connected at every step, any graph".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = 1-interval, timing = sync. -/
def assumptions_v_1_interval : Assumptions :=
  [("direction", "undirected"), ("dynamics", "1-interval"), ("timing", "sync")]

/-- **Survey result [Dobrev2020Exploration]** (role "best"), on the variant "Connected at every step, any graph", under the assumptions direction = undirected, dynamics = 1-interval, timing = sync: 2m-n+1 agents, memory -, time -.  Conditions the survey records for this result: sense of direction: from the labels of traversed edges an agent can name nodes; silent agents: a mutual-exclusion mechanism lets one agent per port move, and the others learn that they failed; any starting nodes.  Introductory and current best (Theorem 1); whether this algorithm explores in polynomial time is not known. -/
-- STATED ONLY (hub task 383): Theorem 1, p. 149, arbitrary starts.
-- Adversarial ports without sense of direction strengthen the upper row.
def obligation_Dobrev2020Exploration_v_1_interval_0 (M : Model) (hassumptions : M.assumptions = assumptions_v_1_interval) : Prop :=
  ClaimT M (Bound.atLeast (fun w => 2 * M.edges w + 1 - M.size w)) Bound.finite Bound.finite Bound.finite

-- **Survey result [Dobrev2020Exploration]** (role "other"), on the variant "Connected at every step, any graph", under the assumptions direction = undirected, dynamics = 1-interval, timing = sync: O(n^4) agents, memory -, time O(n^9).  Conditions the survey records for this result: agents also see how many agents are at their node, and their actions.  Theorem 3: polynomial time with more agents.
-- Not stated (reviewed result, hub task 218, coordinator ruling of 19 Nov 2026):
-- [Dobrev2020Exploration] Thm 3 p. 158 is vertex-based, with all agents at the homebase
-- (the model: arbitrary starts) and n known (the model: knowledge none, GA-known-n).
-- The collision-aware variant still models per-agent decisions.

/-- **Survey lower bound [Dobrev2020Exploration]** on the measure `agents`: at least m-n+1.  Bottleneck: adversarial edge changes.   -/
-- The precondition: all agents start at one node (Theorem 2).
-- The precondition: the adversary blocks one agent on each non-tree edge of a DFS tree.
-- The precondition: holds even for a central offline scheduler that sees all agents but not the future snapshots.
-- Restated by review (coordinator, 27 Dec 2026, hub task 7364): Theorem 2, p. 150, common homebase:
-- on every graph and rooted instance with fewer than m - n + 1 agents every program fails.  The instance
-- comes before the program, so the program may depend on it.  An admitted footprint is connected,
-- so `n ≤ m + 1` and the subtraction loses nothing.  Before, one bad instance was enough.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: all agents start at the common homebase (the graph-agent rooted initial axis).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_lb_Dobrev2020Exploration_v_1_interval_0 (M : Model) (hassumptions : M.assumptions = assumptions_v_1_interval) (instances : M.World → Prop) : Prop :=
  ∀ w : M.World, instances w → M.team w < M.edges w + 1 - M.size w →
    ∀ a : M.Algo, M.admits a w → ¬ M.Solves a w

-- **Survey optimality**: the measure `agents` of the variant "Connected at every step, any graph" is gap.  $m-n+1$ against $2m-n+1$; the ratio is unbounded on graphs with few cycles.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Connected at every step, any graph" is unknown.  No lower bound; $O(n^9)$ only with $O(n^4)$ agents.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: Does the algorithm with $2m-n+1$ agents explore in polynomial time? Posed in [Dobrev2020Exploration]. -/
-- [Dobrev2020Exploration], §4, p. 154 (hub task 383). This is a question about
-- the designated Algorithm 1 at its stated team size, with a uniform polynomial
-- round bound. Its implementation and sense of direction are still missing.
def open_v_1_interval_dynamic_exploration_0 (M : Model) (hassumptions : M.assumptions = assumptions_v_1_interval) (algorithmOne : M.Algo) : Prop :=
  ∃ d : ℕ, TimeHoldsOn M
    (fun w => M.admits algorithmOne w ∧ M.teamAt algorithmOne w = 2 * M.edges w + 1 - M.size w)
    (Bound.bigO (fun w => M.size w ^ d)) algorithmOne

end v_1_interval

end dynamic_exploration

end Claims
