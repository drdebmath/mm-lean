module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Assemble.DynamicRingInterval
public import MobilityMatters.Survey.Exploration.IlcinkasLowerSeeing

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic_ring` of the family `exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Exploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration
-- The survey's problem `exploration`: Graph exploration by a single agent
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section dynamic_ring
-- Variant "Dynamic rings".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = 1-interval, termination = perpetual, topology = ring. -/
def assumptions_dynamic_ring : Assumptions :=
  [("direction", "undirected"), ("dynamics", "1-interval"), ("termination", "perpetual"), ("topology", "ring")]

/-- **Survey result [Ilcinkas2018Ring]** (role "best"), on the variant "Dynamic rings", under the assumptions direction = undirected, dynamics = 1-interval, termination = perpetual, topology = ring: - agents, memory -, time n+\\tfrac{n}{\\max\\{1,T-1\\}}(\\delta-1)+O(\\delta).  Introductory and current best. If the agent knows the dynamics, the worst case is $2n-T-\\Theta(1)$. -/
-- Restated by review (hub task 394, follow-up of #235 a1).  [Ilcinkas2018Ring] Thm 3 p. 1158:
-- STUBBORN-TRAVERSAL explores every δ-recurrent T-interval-connected dynamic ring C_n in time
-- at most n−1 + ⌈(n−1)/max{1,T−1}⌉(δ−1) (n ≥ 3, T ≥ 1, δ ≥ 1); the survey's
-- n + n/max{1,T−1}(δ−1) + O(δ) is a relaxation of it.  Model: Assemble.DynamicRingInterval
-- (Defs. 3-4 p. 1148 as `Graphs.IntervalConnected T` and `Recurrent δ` on the engine's
-- schedules), one agent, the source's goal (visit every node, no stop), time = completed rounds.
-- The statement does not mention M: `Model` has no T or δ field.  STATED ONLY.
def obligation_Ilcinkas2018Ring_dynamic_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring) : Prop :=
  MobilityMatters.Assemble.DynamicRingInterval.IlcinkasUpper ℕ

/-- **Survey lower bound [Ilcinkas2018Ring]** on the measure `time`: at least n+\\tfrac{n}{\\max\\{1,T-1\\}}(\\delta-1)-O(\\delta).  Bottleneck: adversarial edge changes.   -/
-- The precondition: underlying graph a ring.
-- The precondition: the agent does not know the dynamics.
-- The precondition: $T$-interval connectivity; $\\delta$ = longest absence of an edge.
-- [Ilcinkas2018Ring] Thm 4 p. 1158: for every n ≥ 3, T ≥ 1, δ ≥ 1 and every agent there is a
-- δ-recurrent T-interval-connected dynamic ring C_n on which it needs at least
-- n−1 + ⌊(n−3)/max{1,T−1}⌋(δ−1) time units, "even if the agent knows n, T and δ".
-- Read as: ∀ n T δ, ∀ single agent (chosen after n, T, δ; it reads N = n+3 exactly,
-- boundSlack = 0), some world (start, orientation) has an admitted schedule that leaves a
-- node unvisited at configuration lowerTime − 1.  Restated by review (hub task 7302, ruling of
-- 26 Dec 2026): in each round the agent sees which of the two edges at its node are present, before it
-- moves; the source does not define what an agent sees.  The earlier reading, for the engine's agent,
-- which learns of an absent edge by a failed move, follows (`ilcinkasLower_of_seeing`).
-- The survey's n + n/max{1,T−1}(δ−1) − O(δ) is a relaxation.  The statement does not mention M:
-- `Model` has no T or δ field.
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 394, follow-up of #235).
def obligation_lb_Ilcinkas2018Ring_dynamic_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring) : Prop :=
  MobilityMatters.Survey.Exploration.RowsDynamicRingSeeing.IlcinkasLowerSeeing ℕ

-- **Survey optimality**: the measure `memory` of the variant "Dynamic rings" is unknown.  Memory not studied.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Dynamic rings" is tight.  Matching up to $\\pm\\Theta(\\delta)$.
-- The survey does not record a value for this measure that the model can
-- state, so no proposition is stated for it; the survey's own words are in
-- the text above.

end dynamic_ring

end exploration

end Claims
