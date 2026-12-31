module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `trees_perpetual` of the family `exploration`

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

section trees_perpetual
-- Variant "Trees, perpetual exploration".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, termination = perpetual, topology = tree. -/
def assumptions_trees_perpetual : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("termination", "perpetual"), ("topology", "tree")]

/-- **Survey result [Diks2004Tree]** (role "best"), on the variant "Trees, perpetual exploration", under the assumptions direction = undirected, dynamics = static, termination = perpetual, topology = tree: - agents, memory O(\\log\\Delta), time -.  Introductory and current best. Equivalently, the sequence $1^n$ is a universal exploration sequence for trees [Koucky2002Backtracking]: leave by the port after the entry port. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Diks2004Tree_trees_perpetual_0 (M : Model) (hassumptions : M.assumptions = assumptions_trees_perpetual) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.degree w))) (Bound.finite)

/-- **Survey lower bound [Diks2004Tree]** on the measure `memory`: at least \\lceil\\log\\Delta\\rceil.  Bottleneck: port addressing.   -/
-- The precondition: trees of maximum degree $\\Delta$.
-- The precondition: deterministic.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, (∀ w : M.World, M.Solves alg w) → ∃ w : M.World, (Nat.log2 (M.degree w)) ≤ M.bits alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the statement is the worst-case reading (some instance needs the bound), as the survey's, but its hypothesis "meets the goal in every instance" ranges over the instances the algorithm does not admit (ill-formed ones, S11) and its witness need not be admitted; the corrected statement quantifies over the admitted instances, as `Claim` does, and asks for an algorithm that admits an instance; and, read on one instance, the bound is met by an instance of maximum degree at most one (`⌊log₂ 1⌋ = 0`).
-- The survey's record: bound "\\lceil\\log\\Delta\\rceil"; preconditions "trees of maximum degree $\\Delta$"; "deterministic".
-- Reviewed 6 Nov 2026 (the one-instance defect): read on one instance the bound was met by the
-- smallest instance of the variant.  The source states it exactly for every maximum degree `Δ`
-- ([Diks2004Tree] (Proposition 2.1 and the table of §5) states `⌈log Δ⌉` for every `Δ`: an
-- agent exploring the star with `Δ` leaves needs `Δ` states), so it is stated per value: for
-- every admitted instance `w₀`, an admitted instance with the same value on which the bound
-- holds; with the inhabitation guard of `_with_admits`.
def obligation_lb_Diks2004Tree_trees_perpetual_0 (M : Model) (hassumptions : M.assumptions = assumptions_trees_perpetual) : Prop :=
  ∀ alg : M.Algo, (∃ w : M.World, M.admits alg w) → (∀ w : M.World, M.admits alg w → M.Solves alg w) → ∀ w₀ : M.World, M.admits alg w₀ → ∃ w₁ : M.World, M.admits alg w₁ ∧ M.degree w₁ = M.degree w₀ ∧ Nat.log2 (M.degree w₁) ≤ M.bits alg w₁

/-- **Survey optimality**: the measure `memory` of the variant "Trees, perpetual exploration" is tight.  $\\Theta(\\log\\Delta)$ bits. -/
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Claim M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.degree w))) (Bound.finite) ∧ ∀ alg : M.Algo, (∀ w : M.World, M.Solves alg w) → ∃ w : M.World, (Nat.log2 (M.degree w)) ≤ M.bits alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the statement is the worst-case reading (some instance needs the bound), as the survey's, but its hypothesis "meets the goal in every instance" ranges over the instances the algorithm does not admit (ill-formed ones, S11) and its witness need not be admitted; the corrected statement quantifies over the admitted instances, as `Claim` does, and asks for an algorithm that admits an instance; and, read on one instance, the lower half is met by an instance of maximum degree at most one.
-- The survey's record: the optimality "tight": "$\\Theta(\\log\\Delta)$ bits.".
-- Reviewed 6 Nov 2026 (the one-instance defect): read on one instance the lower half was met
-- by the smallest instance of the variant.  The survey's optimality is `Θ(log Δ)`, an
-- asymptotic claim, so the lower half is the growth reading (as `NeedsOmegaT`): some constant
-- `c > 0` and, for every `N`, an admitted instance with `log₂ Δ` at least `N` on which the
-- bound holds up to `c`; with the inhabitation guard of `_with_admits`.
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_optimal_memory_trees_perpetual (M : Model) (hassumptions : M.assumptions = assumptions_trees_perpetual) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.degree w))) (Bound.finite) ∧ ∀ alg : M.Algo, (∃ w : M.World, M.admits alg w) → (∀ w : M.World, M.admits alg w → M.Solves alg w) → ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ w₁ : M.World, M.admits alg w₁ ∧ N ≤ Nat.log2 (M.degree w₁) ∧ Nat.log2 (M.degree w₁) ≤ c * M.bits alg w₁ + c

-- **Survey optimality**: the measure `time` of the variant "Trees, perpetual exploration" is unknown.  Time not stated in the sources read.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end trees_perpetual

end exploration

end Claims
