module

public import MobilityMatters.Formalization.CollaborativeLower

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `large_local` of the family `collaborative-exploration`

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

section large_local
-- Variant "Large teams, local communication".

/-- The variant's assumptions, as the survey records them: communication = local, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, team = large, timing = sync. -/
def assumptions_large_local : Assumptions :=
  [("communication", "local"), ("connectivity", "free"), ("direction", "undirected"), ("dynamics", "static"), ("node-ids", "labelled"), ("team", "large"), ("timing", "sync")]

-- **Survey result [Dereniowski2015Fast]** (role "best"), on the variant "Large teams, local communication", under the assumptions communication = local, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, team = large, timing = sync: - agents, memory -, time D(1+\\tfrac{2}{\\gamma-1}+o(1)).  Introductory and current best; $O(D)$ also when $n$ and $D$ are unknown.
-- Not stated (hub task 181, coordinator ruling of 19 Nov 2026, LL1 option B): the constant
-- 1 + 2/(c-1) of [Dereniowski2015Fast] Thm 3.3 (p.46, local bullet) and Thm 2.5 (p.45, trees)
-- needs known n (GA-known-n); the model's statement with n unknown would be stronger than the
-- source (Thm 3.4 gives only O(D) without n, which is the optimality row).  The previous
-- obligation left the time unconstrained.  Restate after planned 141 (a known-n reading).

/-- **Survey lower bound [Dereniowski2015Fast]** on the measure `time`: at least D(1+\\tfrac2c-o(1)).  Bottleneck: locality of communication. -/
-- The precondition: $k=Dn^\\gamma$ agents.
-- The precondition: $D=n^{o(1)}$.
-- The precondition: separates local from global communication.
-- Source: [Dereniowski2015Fast] Thm 4.1 (ii), p.47: "for every exploration strategy with
-- local communication that uses D n^c agents there exists a tree in T_{n,D} such that [the
-- exploration time] is at least D(1 + 2/c − o(1))" (proof sketched, p.48).  The survey's
-- c is its γ.
-- In `LargeTeamDepthLower` (`CollaborativeLower`) f is real, strictly increasing, tends to
-- infinity (p.48 "1/D = o(1) because f is increasing"), and D = Θ(f) holds eventually; the
-- family is fixed before the strategy; the team is ⌈D n^c⌉; the algorithm solves the admitted
-- tree instances; o(1) as n → ∞.  Stated for real c ≥ 1; 0 < c < 1 (teams D n^c < n) is not
-- admitted under `team = large`: NOT FORMALISED.  Transfer to the engine's local programs
-- argued, not Lean-checked.  The row counts only at its `_at_model` pin (`treeMeasures`).
-- Reviewed row (`LARGE_TEAM_ROWS` of `scripts/formalize.py`, hub task 181, from #53).
def obligation_lb_Dereniowski2015Fast_large_local_0 (M : Model) (hassumptions : M.assumptions = assumptions_large_local)
    (measures : MobilityMatters.Formalization.CollaborativeBounds.MeasuresTree M) : Prop :=
  ∀ c : ℝ, 1 ≤ c → LargeTeamDepthLower M measures 2 c

-- **Survey optimality**: the measure `memory` of the variant "Large teams, local communication" is unknown.  Memory is not bounded in these papers.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `time` of the variant "Large teams, local communication" is tight.  $\\Theta(D)$; the constants differ. -/
-- Upper half: [Dereniowski2015Fast] Thm 3.4 (p.46): on graphs, n and D unknown, local
-- communication, O(D) rounds for k ≥ D n^c, c > 1, constant per c; it needs neither global
-- communication nor n.  Declared deviation GA-nbr-ids (the source's agents read neighbour
-- identifiers).  Lower half: the distance bound Ω(D) on the same class.  Thm 3.3's constants
-- need a known n and are not stated.  The class `LargeTeamClass` (D n^c ≤ k) has no tree
-- condition.  The row counts only at its `_at_model` pin (`measures`).
-- Reviewed row (`LARGE_TEAM_ROWS` of `scripts/formalize.py`, hub task 181, from #53).
def obligation_optimal_time_large_local (M : Model) (hassumptions : M.assumptions = assumptions_large_local)
    (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  ∀ c : ℝ, 1 < c → RoundUpperOn M (LargeTeamClass M measures c) measures.depth ∧
    NeedsOmegaTimeT M measures.depth (LargeTeamClass M measures c)

end large_local

end collaborative_exploration

end Claims
