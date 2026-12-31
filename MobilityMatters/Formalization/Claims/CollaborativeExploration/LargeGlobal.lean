module

public import MobilityMatters.Formalization.CollaborativeLower

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `large_global` of the family `collaborative-exploration`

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

section large_global
-- Variant "Large teams, complete communication".

/-- The variant's assumptions, as the survey records them: communication = global, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, team = large, timing = sync. -/
def assumptions_large_global : Assumptions :=
  [("communication", "global"), ("connectivity", "free"), ("direction", "undirected"), ("dynamics", "static"), ("node-ids", "labelled"), ("team", "large"), ("timing", "sync")]

-- **Survey result [Dereniowski2015Fast]** (role "best"), on the variant "Large teams, complete communication", under the assumptions communication = global, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, team = large, timing = sync: - agents, memory -, time D(1+\\tfrac{1}{\\gamma-1}+o(1)).  Conditions the survey records for this result: $n$ known.  Introductory and current best; trees and general graphs.
-- Not stated (hub task 181, coordinator ruling of 19 Nov 2026, L1): [Dereniowski2015Fast]
-- Thm 3.3 (p.46) gives D(1 + 1/(c-1) + o(1)) for k >= D n^c, c > 1, "in the global
-- communication model" and "with knowledge of n"; the model gives no n (GA-known-n).
-- Communication: since hub task 362 the model reads `global` with the global view (every
-- agent reads the lights of every other agent).  Read as local, as before #362, the
-- statement was false for c > 2 by Thm 4.1 (ii) (p.47; 1 + 2/c > 1 + 1/(c-1); argued).
-- The O(D) content is the optimality row (Thm 3.4).  The previous obligation left the time
-- unconstrained.  Restate with a known-n reading (planned 141).

/-- **Survey lower bound [Dereniowski2015Fast]** on the measure `time`: at least D(1+\\tfrac1{\\gamma}-o(1)).  Bottleneck: distance. -/
-- The precondition: $k=Dn^\\gamma$ agents.
-- The precondition: $D=n^{o(1)}$.
-- The precondition: trees.
-- Source: [Dereniowski2015Fast] Thm 4.1 (i), p.47: "for every exploration strategy with
-- global communication that uses D n^c agents there exists a tree in T_{n,D} such that
-- [the exploration time] is at least D(1 + 1/c − o(1))".
-- In `LargeTeamDepthLower` (`CollaborativeLower`) f is real, strictly increasing, tends to
-- infinity (p.48 "1/D = o(1) because f is increasing"), and D = Θ(f) holds eventually; the
-- family is fixed before the strategy; the team is ⌈D n^c⌉; the algorithm solves the admitted
-- tree instances; o(1) as n → ∞.  Stated for real c ≥ 1; 0 < c < 1 (teams D n^c < n) is not
-- admitted under `team = large`: NOT FORMALISED.  Transfer to the engine's local programs
-- argued, not Lean-checked.  The row counts only at its `_at_model` pin (`treeMeasures`).
-- Reviewed row (`LARGE_TEAM_ROWS` of `scripts/formalize.py`, hub task 181, from #53).
def obligation_lb_Dereniowski2015Fast_large_global_0 (M : Model) (hassumptions : M.assumptions = assumptions_large_global)
    (measures : MobilityMatters.Formalization.CollaborativeBounds.MeasuresTree M) : Prop :=
  ∀ c : ℝ, 1 ≤ c → LargeTeamDepthLower M measures 1 c

-- **Survey optimality**: the measure `memory` of the variant "Large teams, complete communication" is unknown.  Memory is not bounded in these papers.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `time` of the variant "Large teams, complete communication" is tight.  $\\Theta(D)$; the constants differ. -/
-- Upper half: [Dereniowski2015Fast] Thm 3.4 (p.46): on graphs, n and D unknown, local
-- communication, O(D) rounds for k ≥ D n^c, c > 1, constant per c; it needs neither global
-- communication nor n.  Declared deviation GA-nbr-ids (the source's agents read neighbour
-- identifiers).  Lower half: the distance bound Ω(D) on the same class.  Thm 3.3's constants
-- need a known n and are not stated.  The class `LargeTeamClass` (D n^c ≤ k) has no tree
-- condition.  The row counts only at its `_at_model` pin (`measures`).
-- Communication is read with the global view (GA-global, fixed by hub task 362): Thm 3.4's local algorithm does not run unchanged, since the view also holds far agents' lights; the refutation of the upper half over the co-located run was withdrawn by #362.
-- Reviewed row (`LARGE_TEAM_ROWS` of `scripts/formalize.py`, hub task 181, from #53).
def obligation_optimal_time_large_global (M : Model) (hassumptions : M.assumptions = assumptions_large_global)
    (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  ∀ c : ℝ, 1 < c → RoundUpperOn M (LargeTeamClass M measures c) measures.depth ∧
    NeedsOmegaTimeT M measures.depth (LargeTeamClass M measures c)

-- **Open question of the survey**: Which team size is necessary and sufficient for $O(D)$-round exploration of graphs of larger diameter? (Stated in [Dereniowski2015Fast].)
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end large_global

end collaborative_exploration

end Claims
