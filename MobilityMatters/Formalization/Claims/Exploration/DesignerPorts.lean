module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `designer_ports` of the family `exploration`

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

section designer_ports
-- Variant "Port numbers chosen by the designer (periodic exploration)".

/-- The variant's assumptions, as the survey records them: advice = ports, direction = undirected, dynamics = static, termination = perpetual. -/
def assumptions_designer_ports : Assumptions :=
  [("advice", "ports"), ("direction", "undirected"), ("dynamics", "static"), ("termination", "perpetual")]

/-- **Survey result [Ilcinkas2008Ports]** (role "introductory"), on the variant "Port numbers chosen by the designer (periodic exploration)", under the assumptions advice = ports, direction = undirected, dynamics = static, termination = perpetual: - agents, memory O(1), time 4n-2.  Conditions the survey records for this result: three-state agent.  Theorem 1; the abstract rounds the period to $4n$. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Ilcinkas2008Ports_designer_ports_0 (M : Model) (hassumptions : M.assumptions = assumptions_designer_ports) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => 1)) (Bound.atMost (fun w => ((4 * M.size w) - 2)))

/-- **Survey result [Gasieniec2008Periodic]** (role "other"), on the variant "Port numbers chosen by the designer (periodic exploration)", under the assumptions advice = ports, direction = undirected, dynamics = static, termination = perpetual: - agents, memory O(1), time 3.75n-2.  Period less than $3.75n-2$ (Theorem 2), with port numbers set along a spanning tree; this disproved Ilcinkas's conjecture that $4n - O(1)$ is optimal for any memory [Ilcinkas2008Ports]. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Gasieniec2008Periodic_designer_ports_1 (M : Model) (hassumptions : M.assumptions = assumptions_designer_ports) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => 1)) (Bound.atMost (fun w => (((375 * M.size w) / 100) - 2)))

/-- **Survey result [Czyzowicz2012Periodic]** (role "best"), on the variant "Port numbers chosen by the designer (periodic exploration)", under the assumptions advice = ports, direction = undirected, dynamics = static, termination = perpetual: - agents, memory O(1), time 3.5n-2.  For oblivious agents the same paper gives $(4+\\tfrac13)n-4$; the best oblivious period is $4n-2$ [Kosowski2012Decomposition]. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Czyzowicz2012Periodic_designer_ports_2 (M : Model) (hassumptions : M.assumptions = assumptions_designer_ports) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => 1)) (Bound.atMost (fun w => (((35 * M.size w) / 10) - 2)))

/-- **Survey result [Kosowski2012Decomposition]** (role "other"), on the variant "Port numbers chosen by the designer (periodic exploration)", under the assumptions advice = ports, direction = undirected, dynamics = static, termination = perpetual: - agents, memory 0, time 4n-2.  Conditions the survey records for this result: oblivious agent following the right-hand rule: it leaves by port $(i \\bmod \\deg(v)) + 1$ after entering by port $i$.  Theorem 3; the labelling is computed in polynomial time (Theorem 4). It is the best possible for labellings in which the edges traversed twice form a connected spanning subgraph: $K_{2,l}$ needs $4n-8$ under that restriction (Theorem 5). -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Kosowski2012Decomposition_designer_ports_3 (M : Model) (hassumptions : M.assumptions = assumptions_designer_ports) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.exact 0) (Bound.atMost (fun w => ((4 * M.size w) - 2)))

/-- **Survey lower bound [Czyzowicz2012Periodic]** on the measure `time`: at least 2n-2.  Bottleneck: every tree edge twice.   -/
-- The precondition: any agent, whatever its memory: on a tree every edge is traversed in both directions.
-- The precondition: folklore, stated in [Czyzowicz2012Periodic] and [Gasieniec2008Periodic].
-- The precondition: for oblivious agents the bound is $2.8n - O(1)$: for $n = 5k + l$ with $l < 5$ some $n$-node graph has no witness cycle shorter than $14k + 2l$ (Theorem 13 of [Czyzowicz2012Periodic]).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, (∀ w : M.World, M.Solves alg w) → ∃ w : M.World, (((2 * M.size w) - 2)) ≤ M.time alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the statement is the worst-case reading (some instance needs the bound), as the survey's, but its hypothesis "meets the goal in every instance" ranges over the instances the algorithm does not admit (ill-formed ones, S11) and its witness need not be admitted; the corrected statement quantifies over the admitted instances, as `Claim` does, and asks for an algorithm that admits an instance; and, read on one instance, the bound is met by the instance of one node (`2 · 1 - 2 = 0`).
-- The survey's record: bound "2n-2"; preconditions "any agent, whatever its memory: on a tree every edge is traversed in both directions"; "folklore, stated in [Czyzowicz2012Periodic] and [Gasieniec2008Periodic]".
-- Reviewed 6 Nov 2026 (the one-instance defect): read on one instance the bound was met by the
-- smallest instance of the variant.  The source states it exactly for every size `n` (the
-- bound holds on every `n`-node tree, every edge being traversed in both directions in a
-- period, and there is a tree of every size), so it is stated per value: for every admitted
-- instance `w₀`, an admitted instance with the same value on which the bound holds; with the
-- inhabitation guard of `_with_admits`.
def obligation_lb_Czyzowicz2012Periodic_designer_ports_0 (M : Model) (hassumptions : M.assumptions = assumptions_designer_ports) : Prop :=
  ∀ alg : M.Algo, (∃ w : M.World, M.admits alg w) → (∀ w : M.World, M.admits alg w → M.Solves alg w) → ∀ w₀ : M.World, M.admits alg w₀ → ∃ w₁ : M.World, M.admits alg w₁ ∧ M.size w₁ = M.size w₀ ∧ (¬ M.timeBounded alg w₁ ∨ ((2 * M.size w₁) - 2) ≤ M.time alg w₁)

/-- **Survey optimality**: the measure `memory` of the variant "Port numbers chosen by the designer (periodic exploration)" is tight.  Constant memory. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
-- **One half only** (repair 6, `TightnessLedger.json`): the upper half of the
-- tightness is stated, under the name `obligation_optimal_memory_designer_ports_upper`; the lower half is NOT STATED: the survey records no lower bound on the measure `memory` that the model can state.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_memory_designer_ports_upper (M : Model) (hassumptions : M.assumptions = assumptions_designer_ports) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => 1)) (Bound.atMost (fun w => (((35 * M.size w) / 10) - 2)))

/-- **Survey optimality**: the measure `time` of the variant "Port numbers chosen by the designer (periodic exploration)" is tight.  $\\Theta(n)$; the constant is open: $2n-2$ versus $3.5n-2$ (constant memory), $2.8n - O(1)$ versus $4n-2$ (oblivious). -/
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Claim M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => 1)) (Bound.atMost (fun w => (((35 * M.size w) / 10) - 2))) ∧ ∀ alg : M.Algo, (∀ w : M.World, M.Solves alg w) → ∃ w : M.World, (((2 * M.size w) - 2)) ≤ M.time alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the statement is the worst-case reading (some instance needs the bound), as the survey's, but its hypothesis "meets the goal in every instance" ranges over the instances the algorithm does not admit (ill-formed ones, S11) and its witness need not be admitted; the corrected statement quantifies over the admitted instances, as `Claim` does, and asks for an algorithm that admits an instance; and, read on one instance, the lower half is met by the instance of one node.
-- The survey's record: the optimality "tight": "$\\Theta(n)$; the constant is open: $2n-2$ versus $3.5n-2$ (constant memory), $2.8n - O(1)$ versus $4n-2$ (oblivious).".
-- Reviewed 6 Nov 2026 (the one-instance defect): read on one instance the lower half was met
-- by the smallest instance of the variant.  The survey's optimality is `Θ(n)`, an asymptotic
-- claim, so the lower half is the growth reading (as `NeedsOmegaT`): some constant `c > 0`
-- and, for every `N`, an admitted instance with `n` at least `N` on which the bound holds up
-- to `c`; with the inhabitation guard of `_with_admits`.
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_optimal_time_designer_ports (M : Model) (hassumptions : M.assumptions = assumptions_designer_ports) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => 1)) (Bound.bigO (fun w => M.size w)) ∧ ∀ alg : M.Algo, (∃ w : M.World, M.admits alg w) → (∀ w : M.World, M.admits alg w → M.Solves alg w) → ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ w₁ : M.World, M.admits alg w₁ ∧ N ≤ M.size w₁ ∧ (¬ M.timeBounded alg w₁ ∨ M.size w₁ ≤ c * M.time alg w₁ + c)

-- **Open question of the survey**: Close the constant gaps: $2n-2$ versus $3.5n-2$ for constant memory, $2.8n - O(1)$ versus $4n-2$ for oblivious agents [Czyzowicz2012Periodic] [Kosowski2012Decomposition].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Trade-offs between period and memory: the only lower bound for agents with memory does not depend on memory.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end designer_ports

end exploration

end Claims
