module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `trees_stop` of the family `exploration`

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

section trees_stop
-- Variant "Trees, exploration with stop".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, termination = stop, topology = tree. -/
def assumptions_trees_stop : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("termination", "stop"), ("topology", "tree")]

/-- **Survey result [Ambuhl2011Tree]** (role "best"), on the variant "Trees, exploration with stop", under the assumptions direction = undirected, dynamics = static, termination = stop, topology = tree: - agents, memory O(\\log n), time -.  Via exploration with return, which implies stop. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Ambuhl2011Tree_trees_stop_0 (M : Model) (hassumptions : M.assumptions = assumptions_trees_stop) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.finite)

/-- **Survey lower bound [Diks2004Tree]** on the measure `memory`: at least \\Omega(\\log\\log\\log n).  Bottleneck: deciding when to stop.   -/
-- The precondition: bounded-degree trees built from paths.
-- The precondition: $n$ unknown.
-- The precondition: deterministic.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`) is
-- the instance predicate of the bound: the trees of maximum degree at most 3, `M.degree w ≤ 3` ([Diks2004Tree] Theorem 3.2: "any n-node tree of maximum degree 3").
def obligation_lb_Diks2004Tree_trees_stop_0 (M : Model) (hassumptions : M.assumptions = assumptions_trees_stop) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (Nat.log2 (Nat.log2 (M.size w)))) (fun w => M.degree w ≤ 3)

-- **Survey optimality**: the measure `memory` of the variant "Trees, exploration with stop" is gap.  $O(\\log n)$ versus $\\Omega(\\log\\log\\log n)$: exponentially apart.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Trees, exploration with stop" is unknown.  Time not studied.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: Can exploration with stop on trees use asymptotically less memory than exploration with return? (Open problem of [Diks2004Tree].) Equivalently: close $\\Omega(\\log\\log\\log n)$ versus $O(\\log n)$. -/
-- Reviewed (hub task 239, `OPEN_STATED` of `scripts/formalize.py`): the question asks
-- whether exploration with stop needs less memory than exploration with return, which is
-- `Θ(log n)` (rows of `trees-return`) ([Diks2004Tree] Section 5 p. 597; [Ambuhl2011Tree]
-- p. 17:4).  Stated on the class of the lower-bound row, trees of maximum degree at most 3
-- ([Diks2004Tree] Thm 3.2 p. 593): some algorithm, admitted on such trees with arbitrarily
-- large `log₂ n`, explores with stop all of them with `bits = o(log n)`; this is the
-- negation of `NeedsOmegaT M bits (log₂ n) (degree ≤ 3)` plus non-vacuity.  Over all trees
-- it is false in the model: `TreeDiks.star_bits_ge_stop` gives `⌊log₂ Δ⌋` bits on the stars.
-- Memory is counted per run (engine finding E6), so the answer may differ from the source's.
def open_trees_stop_exploration_0 (M : Model) (hassumptions : M.assumptions = assumptions_trees_stop) : Prop :=
  ∃ alg : M.Algo, (∀ N : ℕ, ∃ w, M.admits alg w ∧ M.degree w ≤ 3 ∧ N ≤ Nat.log2 (M.size w)) ∧ (∀ w, M.admits alg w → M.degree w ≤ 3 → M.Solves alg w) ∧ ∀ c : ℕ, 0 < c → ∃ N : ℕ, ∀ w, M.admits alg w → M.degree w ≤ 3 → N ≤ Nat.log2 (M.size w) → c * M.bits alg w + c < Nat.log2 (M.size w)

end trees_stop

end exploration

end Claims
