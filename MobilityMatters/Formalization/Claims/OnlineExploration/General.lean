module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `general` of the family `online-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/OnlineExploration.lean` imports the files of all its variants.

| Source | Lean declaration | Status |
|---|---|---|
| Baligacs2026Sublogarithmic Theorem 2 | `obligation_Baligacs2026Sublogarithmic_general_1` | STATED ONLY, no model |
| Klimm2026Sublogarithmic Theorems 7 and 11(b) | `obligation_Klimm2026Sublogarithmic_general_2` | STATED ONLY, order only, no model |
| Baligacs2026Exploration Theorem 2 | `obligation_Baligacs2026Exploration_general_3` | STATED ONLY, no model |
| Baligacs2026Lower Theorem 1 | — | NOT STATED |
| Survey optimality and four open questions | — | NOT STATED |
-/

namespace Claims

open MobilityMatters.Formalization

namespace online_exploration
-- The survey's problem `online-exploration`: Online exploration of weighted graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section general
-- Variant "Arbitrary weighted graphs".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, node-ids = labelled. -/
def assumptions_general : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("node-ids", "labelled")]

/-- **Survey result [Baligacs2026Constant]** (role "best"), on the variant "Arbitrary weighted graphs", under the assumptions direction = undirected, dynamics = static, node-ids = labelled: - agents, memory -, time O(1).  Theorem 1 (preprint): deterministic algorithm $\\mathrm{Traverse}_{\\alpha,\\delta}$ modifies Blocking by maintaining, at each power-of-two scale $W$, pairwise disjoint clusters of explored nodes of diameter at most $2\\alpha W$ organised into cluster paths; a boundary edge of weight $W$ is eligible only if it is not $\\delta$-dominated and its explored endpoint lies outside all scale-$W$ clusters or in an endpoint cluster. For any constants $\\alpha \\ge 64$ and $\\delta \\ge 5\\alpha + 3$, the cost is at most $(2\\delta+2)\\cdot 56\\cdot\\mathrm{OPT}$ on power-of-two weights (Observations 2 and 5, Lemmas 3, 4, 6 and 8, Theorem 9), losing at most a factor 2 to contract zero-weight components and round positive weights up to powers of two. Needs no knowledge of $n$ and allows weight-0 edges. Resolves the open question of Kalyanasundaram and Pruhs [Kalyanasundaram1994Constructing]. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Baligacs2026Constant_general_0 (M : Model) (hassumptions : M.assumptions = assumptions_general) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => 1))

/-- **Survey result [Baligacs2026Sublogarithmic]** (role "other"), on the variant "Arbitrary weighted graphs", under the assumptions direction = undirected, dynamics = static, node-ids = labelled: - agents, memory -, time O(\\log n/\\log\\log n).  Theorem 2, proved as Theorem 9: Adaptive-hDFS runs Threshold-hDFS$_b$ with $b = \\max\\{2, \\sqrt{\\log N}\\}$ for a guess $N$ of $n$, and restarts with the guess $N^2$ once more than $N$ nodes are known, so $n$ need not be known. Threshold-hDFS$_b$ modifies the hierarchical depth-first search of Megow, Mehlhorn and Schweitzer (2012, as reported): the thresholds are powers of $b$, the agent explores the component of edges of weight at most $W$ by a depth-first search between components of lighter edges, and inside an explored component it follows a tour of a minimum spanning tree for the original weights, so $b$ may grow with $n$. It is $O(b + \\log n/\\log b)$-competitive (Theorem 4), and this is tight for the algorithm (Remark 8). Edges of weight 0 are allowed. Found independently of [Klimm2026Sublogarithmic] and posted on the same day; neither cites the other. No leading constant is stated. -/
-- Hub task 300 (GN2), Baligacs2026Sublogarithmic Theorem 2, PDF p. 3.
-- The upper bound compares the model's time measure to the real function ln n / ln ln n.
-- For n < 3 the bound uses its value at 3, giving a finite bound on these instances too.
-- The algorithm must solve every admitted instance with bounded time.
def obligation_Baligacs2026Sublogarithmic_general_1 (M : Model) (hassumptions : M.assumptions = assumptions_general) : Prop :=
  ∃ (alg : M.Algo) (C : ℝ), 0 < C ∧
      MeetsOn M (M.admits alg) .finite .finite .finite alg ∧
      ∀ w, M.admits alg w → M.timeBounded alg w ∧
        let n : ℝ := ↑(max 3 (M.size w))
        (M.time alg w : ℝ) ≤ C * (Real.log n / Real.log (Real.log n)) + C

/-- **Survey result [Klimm2026Sublogarithmic]** (role "other"), on the variant "Arbitrary weighted graphs", under the assumptions direction = undirected, dynamics = static, node-ids = labelled: - agents, memory -, time (2+o(1))\\,\\ln n/\\ln\\ln n.  Conditions the survey records for this result: positive weights (Section 2).  Theorem 7 for known $n$, with base $\\max\\{2, \\ln n/(\\ln\\ln n)^2\\}$; without knowing $n$, restarts with growing guesses give $(4+o(1))\\ln n/\\ln\\ln n$ (Theorem 11(b)), and a randomly shifted schedule gives $(2+o(1))\\ln n/\\ln\\ln n$ in expectation against an oblivious adversary (Theorems 9 and 11(a)). The algorithm hDFS$^*_b$ rests on the same idea as [Baligacs2026Sublogarithmic]: weight classes with base $b$ define the hierarchy of hierarchical depth-first search, but inside a fully visited component the agent follows a depth-first tour of a minimum spanning tree for the original weights, so only crossings between components pay for rounding. For every base the algorithm is $\\Omega(\\log n/\\log\\log n)$-competitive, and the constant 2 is attained for the chosen base (Theorem 10). If all weights lie in a known range $[1, 2^{\\sigma}]$ (their $k$), base $\\sigma/\\log_2\\sigma$ gives $O(\\sigma/\\log\\sigma)$ without knowing $n$ (Theorem 8), against $O(\\sigma)$ for power-of-two hierarchical depth-first search. Found independently of [Baligacs2026Sublogarithmic] and posted on the same day; neither cites the other. Klimm states the leading constants and adds the randomized and weight-range versions. -/
-- Hub task 300 (GN3), Klimm2026Sublogarithmic Theorems 7 and 11(b), PDF p. 2, Table 1.
-- The upper bound compares the model's time measure to the real function ln n / ln ln n.
-- For n < 3 the bound uses its value at 3, giving a finite bound on these instances too.
-- The algorithm must solve every admitted instance with bounded time.
-- The leading constant 2 and o(1) term for known n are outside this order claim.
-- The deterministic unknown-n result has the same order.
def obligation_Klimm2026Sublogarithmic_general_2 (M : Model) (hassumptions : M.assumptions = assumptions_general) : Prop :=
  ∃ (alg : M.Algo) (C : ℝ), 0 < C ∧
      MeetsOn M (M.admits alg) .finite .finite .finite alg ∧
      ∀ w, M.admits alg w → M.timeBounded alg w ∧
        let n : ℝ := ↑(max 3 (M.size w))
        (M.time alg w : ℝ) ≤ C * (Real.log n / Real.log (Real.log n)) + C

/-- **Survey result [Baligacs2026Exploration]** (role "other"), on the variant "Arbitrary weighted graphs", under the assumptions direction = undirected, dynamics = static, node-ids = labelled: - agents, memory -, time O(\\log n).  Current best until 2026. Theorem 2 (Corollary 13c): Blocking with parameter $\\log n$. The same ratio as the nearest-neighbour rule of Rosenkrantz, Stearns and Lewis (1977) and hierarchical depth-first search of Megow, Mehlhorn and Schweitzer (2012), as reported; neither paper is in the bibliography. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Baligacs2026Exploration_general_3 (M : Model) (hassumptions : M.assumptions = assumptions_general) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w)))

-- **Survey lower bound [Baligacs2026Lower]** on the measure `time`: at least 4.  Bottleneck: online graph revelation.  Theorem 1, improving $10/3$ of Birx, Disser, Hopp and Karousatou (2021), as reported. Depth-first search that ignores the weights is 4-competitive on the construction, so its analysis is tight. Additive constants do not change the ratio of the problem (Observation 3).
-- The precondition: deterministic algorithms; the adversary builds the graph as the agent explores it.
-- The precondition: holds on subcubic planar graphs (Theorem 1).
-- The precondition: holds even if the agent is told $n$, if it learns only the identifiers and weights of the edges at a node and not the identifiers of the neighbours, and if the weights satisfy the triangle inequality: none of these changes the competitive ratio (Proposition 2, Corollary 5).
-- Not stated (hub task 300, GN4): `NeedsTime` constrains natural time on every instance.
-- Baligacs2026Lower Theorem 1 (PDF p. 2) bounds the supremum of the real competitive
-- ratio for deterministic algorithms with subcubic planar witnesses. See tasks 301 and 152.

/-- **Survey optimality**: the measure `time` of the variant "Arbitrary weighted graphs" is tight.  Both constant: at least 4 [Baligacs2026Lower] against $O(1)$ [Baligacs2026Constant], both preprints. With the smallest parameters it allows, the proof of [Baligacs2026Constant] gives at most $72\\,576$ (our arithmetic). The peer-reviewed bounds are $10/3$ [Birx2021Improved] against $O(\\log n)$ [Baligacs2026Exploration]. The exact constant is open. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
-- **One half only** (repair 6, `TightnessLedger.json`): the upper half of the
-- tightness is stated, under the name `obligation_optimal_time_general_upper`; the lower half is NOT STATED: the lower bound `obligation_lb_Baligacs2026Lower_general_0` on the measure is withdrawn by review.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_time_general_upper (M : Model) (hassumptions : M.assumptions = assumptions_general) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => 1))

-- **Open question of the survey**: Narrow the gap between the deterministic lower bound 4 [Baligacs2026Lower] and the constant competitive ratio of [Baligacs2026Constant] (preprint), where the proof gives $(2\\delta+2)\\cdot 56\\cdot\\mathrm{OPT}$ times at most 2 for weight rounding with $\\alpha \\ge 64$ and $\\delta \\ge 5\\alpha + 3$.
-- Not stated (survey version 2026-12-03; as hub task 300): the exact constant needs a
-- deterministic general-graph model of the competitive ratio (task 152).
-- This question was emitted as a `True` placeholder.

-- **Open question of the survey**: Does randomization lower the competitive ratio on general graphs? It does on cycles [Baligacs2026Randomization]. On general graphs the random shift of [Klimm2026Sublogarithmic] improved only the leading constant of its $O(\\log n/\\log\\log n)$ algorithm when $n$ is unknown, from 4 to 2.
-- Not stated (hub task 300): There are no general-graph deterministic and randomized models to compare.
-- This question was emitted as a `True` placeholder.

-- **Open question of the survey**: Can the $O(\\sigma/\\log\\sigma)$ bound for weights in $[1, 2^{\\sigma}]$ be obtained without knowing $\\sigma$ [Klimm2026Sublogarithmic]?
-- Not stated (hub task 300): There is no model of general-graph exploration with an unknown weight-range parameter.
-- This question was emitted as a `True` placeholder.

end general

end online_exploration

end Claims
