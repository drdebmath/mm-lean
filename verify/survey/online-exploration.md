# `online-exploration` — the state of its obligations

**Family:** `online-exploration` of *Mobility Matters* (the survey's model
`mobile-agents-on-graphs`; data `problems/exploration/online-exploration.json`): one agent
visits every node of an unknown **weighted** graph with labelled nodes and returns to its start
node; an algorithm is scored by its **competitive ratio**, the supremum over graphs and start
nodes of the cost of its tour divided by `OPT`, the cost of a shortest tour.
## 0. Summary, 2 December 2026

The generator states 15 obligations across seven variants. The five Gehnen statements use
the real estimate ratio on the two models in `Survey/OnlineExploration/EstimateModels.lean`.
The other ten statements concern general graphs or cycles and still need a faithful model.
None of the 15 has survey proof credit. There are no generated open-question definitions.

Sections 1–3 below preserve the original modelling assessment. Section 4 records the current
row statements and statuses following audits #299–#301.

**Original rationale for deferring a model.** The graph-agent assembler has
unweighted, anonymous-or-labelled graphs and natural-number measures; this family needs weights,
a revelation rule (the edges at a node are learnt on the first visit), the cost of a walk, the
optimum `OPT`, and a **real** competitive ratio. An isolated assembler in the style of
`Assemble/MovingTarget.lean` is within reach (section 2), but it would not make any row
provable as generated, because the generated statements themselves are wrong in two ways
(section 1). The value per effort is therefore low until `scripts/formalize.py` states the rows
of this family with the real-valued shapes, as it already does for the search families.

## 1. Original assessment of the generated statements

* **The constants are truncated in ℕ.** The ratios of the survey are irrational, and the
  generator writes them with `Nat.sqrt` and natural division. All four collapse to `1`
  (checked with `#eval`): `(1 + Nat.sqrt 3) / 2 = 1` (cycles, deterministic,
  `(1+√3)/2 ≈ 1.366`), `1 + (3 - Nat.sqrt 2)^2 / 8 = 1` (cycles, randomized, `≈ 1.3144`),
  `1 + Nat.sqrt 2 / (8 + 3 * Nat.sqrt 2) = 1` (`≈ 1.1155`), `(1 + Nat.sqrt 2) / 2 = 1`
  (`≈ 1.2071`). So the cycle upper bounds read "competitive ratio ≤ 1" (false: no online
  algorithm is optimal on cycles), and the cycle lower bounds read "≥ 1" (trivial).
* **The lower bounds `4` use the per-instance shape.** `NeedsTime M 4` says that an algorithm
  whose measure is below `4` *on an instance* fails *on that instance*. On a graph with one edge
  every exploring algorithm has ratio `1`, so the row is false as generated in any faithful
  model. The survey's bound is a supremum over instances: `RNeeds M 4` (Framework).
* **The other upper bounds** (`O(log n)`, `O(1)`, exactly `16`) are stated on the natural
  `time` slot; a faithful model would have to store a ceiling of the ratio there.
  `Bound.exact 16` (planar) moreover says the measure *equals* `16` in every instance, which is
  the claimed-ratio convention of `MovingTarget` (the strategy claims `16` everywhere), not
  "at most 16".
* The two `estimates` results and the ten open questions do not constrain any measure
  (`Claim … Bound.finite` and the placeholder `True`).

**The fix (generator, not a file of refutations):** route `online-exploration` in
`scripts/formalize.py` like `linear-search` and `moving-target-search`: `RClaim … (RBound.atMost r)`
for the upper bounds with real constants (`(1 + Real.sqrt 3) / 2`, …), `RNeeds M r` for the lower
bounds, and the competitive ratio as the real `cost`.

## 2. What an isolated assembler would be (precise description)

`MobilityMatters/Assemble/OnlineExploration.lean`, routed as kind `onlineexploration`:

* **Axes:** `knowledge` (`none`, `estimates`), `minors` (`arbitrary`, `minor-free`, `planar`),
  `topology` (`arbitrary`, `ring`, `complete`), `algorithm` (`deterministic`, `randomized`), and
  the recorded `direction = undirected`, `dynamics = static`, `node-ids = labelled`.
* **Instance:** `n` nodes `Fin n`, a symmetric adjacency, weights `wt : Fin n → Fin n → ℝ≥0`
  on the edges, a start node `s`; under `estimates`, intervals `[wt⁻, wt⁺]` with
  `wt⁺ ≤ ϑ·wt⁻`. Well formed: connected; the graph class of the axes (planarity and minor
  exclusion as `SimpleGraph` predicates; `minor-free` needs a fixed `H` per variant, a
  parameter like the fault budget of the search families).
* **Strategy:** the walk in every instance (a list of nodes from `s` back to `s`), and its
  **claimed ratio** `T w` (the `MovingTarget` convention). **Admissible** (causality): two
  instances that agree on everything the agent has learnt up to a step (the visited nodes,
  their incident edges with identifiers and weights; under `estimates`, the graph and the
  intervals as well) give the same next node. Randomized strategies: a probability space of
  deterministic ones, with `T` an expected ratio.
* **Solves:** the walk is a closed walk from `s` visiting every node, and
  `cost(walk) ≤ T w · OPT w`, with `OPT` the least cost of a closed walk through every node.
* **Measures:** `cost := T w` (real), `time := ⌈T w⌉₊`, `size := n`.

With it, after the generator fix: `RClaim` upper bounds say "some admissible strategy is
`r`-competitive", `RNeeds` lower bounds say "every admissible strategy that explores every graph
has ratios approaching `r`".

## 3. Original ranking of prospective proofs

1. **`estimates` (rows 24, 26):** follow a shortest tour for the lower ends of the intervals;
   cost `≤ ϑ·OPT`. Easy once the model exists (as generated: PROVED (GENERATOR LOST THE BOUND)
   with any exploring strategy). Needs `ϑ` as a variant parameter to state the bound.
2. **`cycles`, deterministic (rows 14–17):** `(1+√3)/2` both ways (HeavyTest analysis;
   Miyazaki's adversary). Medium-hard real analysis on paths.
3. **`general` / `minor-free` / `planar` lower bound `4` (rows 2, 7, 11):** the adversarial
   construction of [Baligacs2026Lower]; hard.
4. **`cycles-randomized` (rows 18–21):** needs randomized strategies and Yao's principle; hard.
5. **Upper bounds `O(log n)`, `O(1)`, `16` (rows 1, 6, 10):** Blocking and light spanners;
   research-level formalisation.

## 4. The rows

| # | variant | obligation | statement in words | status | notes |
|---|---|---|---|---|---|
| 1 | `general` | `obligation_Baligacs2026Exploration_general_3` | Blocking is `O(log n)`-competitive on every weighted graph | PROVED (`GeneralLog.obligation_Baligacs2026Exploration_general_3`) — hub task 6285, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY; proof submitted 23 Dec 2026 (hub task 6285: `GeneralLog.obligation_Baligacs2026Exploration_general_3`, MobilityMatters/Survey/OnlineExploration/Rows/GeneralLog.lean; independent automated review ok; coordinator acceptance pending) | natural `time` slot (section 1); renamed from `_general_0` on 18 Nov 2026 when the survey added the two sublogarithmic results (rows 27, 28) and demoted this one to role `other` |
| 2 | `general` | `obligation_lb_Baligacs2026Lower_general_0` | no deterministic algorithm is better than `4`-competitive | NOT STATED | A worst-case real ratio needs a model of weighted exploration (#152). The old per-instance natural-time bound did not express it. |
| 3 | `general` | `open_general_online_exploration_0` | open question: is some deterministic algorithm constant-competitive? | NOT STATED | The constant-competitive question has no statement on a weighted exploration model (#152). |
| 4 | `general` | `open_general_online_exploration_1` | open question (survey of 18 Nov 2026): is some algorithm `o(log n/log log n)`-competitive? | NOT STATED | The sublogarithmic question requires a worst-case real competitive ratio (#152). |
| 5 | `general` | `open_general_online_exploration_2` | open question: does randomization help on general graphs? | NOT STATED | This compares deterministic and randomized competitive ratios. A model for that comparison is pending. |
| 6 | `minor-free` | `obligation_Baligacs2026Exploration_minor_free_0` | Blocking is `O(1)`-competitive on graphs excluding a fixed minor | NOT STATED | The constant depends on a fixed excluded minor H. The variant supplies no H (#152). |
| 7 | `minor-free` | `obligation_lb_Baligacs2026Lower_minor_free_0` | at least `4` for every non-planar excluded minor | NOT STATED | The lower bound needs a fixed non-planar H and a worst-case competitive ratio (#152). |
| 8 | `minor-free` | `obligation_optimal_time_minor_free` | rows 6 and 7 together | NOT STATED | The available bounds give a gap between 4 and an H-dependent constant. The survey status awaits correction. |
| 9 | `minor-free` | `open_minor_free_online_exploration_0` | open question: how does the constant depend on `H`? | NOT STATED | No fixed excluded minor H or H-dependent competitive ratio is available (#152). |
| 10 | `planar` | `obligation_Kalyanasundaram1994Constructing_planar_0` | `16`-competitive on planar graphs | NOT STATED — 19 Nov 2026 (audit #301): no online-exploration model; `Bound.exact 16` was unmeetable; real-ratio `RClaim` in planned #152. Before: STATED ONLY (NO MODEL) | `Bound.exact 16` on the natural slot (section 1) |
| 11 | `planar` | `obligation_lb_Baligacs2026Lower_planar_0` | at least `4` on (subcubic) planar graphs | NOT STATED — 19 Nov 2026 (audit #301): no model; `NeedsTime` constrains every instance; `RNeedsAt` (deterministic, subcubic planar) in planned #152. Before: STATED ONLY (NO MODEL) | per-instance shape, as row 2 |
| 12 | `planar` | `obligation_optimal_time_planar` | rows 10 and 11 together | NOT STATED — 19 Nov 2026 (audit #301): 4 against 16 is a gap, not tight (survey status to the survey-data batch). Before: STATED ONLY (NO MODEL) | |
| 13 | `planar` | `open_planar_online_exploration_0` | open question: close `4` against `16` on planar graphs | NOT STATED — 19 Nov 2026 (audit #301, OPEN_NOT_STATED): no model. Before: VACUOUS (placeholder `True`) | placeholder `True` |
| 14 | `cycles` | `obligation_Miyazaki2009Restricted_cycles_0` | algorithm Dist is `(1+√3)/2`-competitive on cycles | PROVED (`Cycles.obligation_Miyazaki2009Restricted_cycles_0`) — hub task 6282, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Real upper bound (1+√3)/2 (Miyazaki, Thm 2, p. 1623). |
| 15 | `cycles` | `obligation_Baligacs2026Randomization_cycles_1` | HeavyTest is `(1+√3)/2`-competitive on cycles | PROVED (`Cycles.obligation_Baligacs2026Randomization_cycles_1`) — hub task 6282, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Same real upper bound as row 14 (Baligacs, Thm 1 and Def 5). |
| 16 | `cycles` | `obligation_lb_Miyazaki2009Restricted_cycles_0` | no deterministic algorithm beats `(1+√3)/2` on cycles | PROVED (`Cycles.obligation_lb_Miyazaki2009Restricted_cycles_0`) — hub task 6282, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Real supremum lower bound (Miyazaki, Thm 1, p. 1621). The missing deterministic assumption is in the survey-data batch. RandHeavyTest beats this bound. |
| 17 | `cycles` | `obligation_optimal_time_cycles` | rows 14 and 16 together | PROVED (`Cycles.obligation_optimal_time_cycles`) — hub task 6282, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | The lower half requires the deterministic assumption in row 16 (Miyazaki, Thms 1–2). |
| 18 | `cycles-randomized` | `obligation_Baligacs2026Randomization_cycles_randomized_0` | RandHeavyTest is `1+(3-√2)²/8 ≈ 1.3144`-competitive on cycles | PROVED (`CyclesRandomizedUpper.obligation_Baligacs2026Randomization_cycles_randomized_0`) — hub task 6283, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY; proof submitted 23 Dec 2026 (hub task 6283: `CyclesRandomizedUpper.obligation_Baligacs2026Randomization_cycles_randomized_0`, MobilityMatters/Survey/OnlineExploration/Rows/CyclesRandomizedUpper.lean; independent automated review ok; coordinator acceptance pending) | Real upper bound 1+(3−√2)²/8. A model must read expected travel cost divided by OPT (Baligacs, Thm 2). |
| 19 | `cycles-randomized` | `obligation_lb_Baligacs2026Randomization_cycles_randomized_0` | no randomized algorithm beats `≈ 1.1155` (oblivious adversary) | PROVED (`CyclesRandomizedLower.obligation_lb_Baligacs2026Randomization_cycles_randomized_0`) — hub task 6284, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Real supremum lower bound 1+√2/(8+3√2) (Baligacs, Thm 3). |
| 20 | `cycles-randomized` | `obligation_lb_Baligacs2026Randomization_cycles_randomized_1` | no forward-greedy algorithm beats `(1+√2)/2` | PROVED (`CyclesRandomizedLower.obligation_lb_Baligacs2026Randomization_cycles_randomized_1`) — hub task 6284, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Real supremum lower bound (1+√2)/2 on the supplied class of programs. The forward-greedy class still needs a definition (Baligacs, Thm 4). |
| 21 | `cycles-randomized` | `obligation_optimal_time_cycles_randomized` | rows 18 and 19 together | NOT STATED | The lower and upper bounds are compatible and different. Their conjunction leaves the optimum undetermined (Baligacs, Thms 2–3). The survey status awaits correction. |
| 22 | `cycles-randomized` | `open_cycles_randomized_online_exploration_0` | open question: the randomized ratio on cycles | NOT STATED | The optimum lies between the distinct bounds in rows 18 and 19. A model for randomized weighted cycles is pending. |
| 23 | `cycles-randomized` | `open_cycles_randomized_online_exploration_1` | open question: must an optimal randomized algorithm be forward-greedy? | NOT STATED | The forward-greedy program class is undefined (Baligacs, p. 6). |
| 24 | `estimates` | `obligation_Gehnen2025Graph_estimates_0` | some algorithm explores every admitted instance at ratio at most ϑ | PROVED (`RowsEstimates.obligation_Gehnen2025Graph_estimates_0`) — hub task 6095, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; bound to `model_estimates` on 22 Dec 2026). Earlier: STATED ONLY | Gehnen, Thm 5, p. 9. On model_estimates_vartheta the upper bound is the instance’s real estimate ratio ϑ. |
| 25 | `estimates` | `open_estimates_online_exploration_0` | open question: `(1+ϑ)/2` for uniform intervals, `ϑ ≤ 2`? | NOT STATED | The conjecture requires uniform intervals on arbitrary graphs. Neither estimate model captures that class (Gehnen, §4). |
| 26 | `estimates-complete` | `obligation_Gehnen2025Graph_estimates_complete_0` | on complete graphs with uniform estimates, some algorithm achieves ratio at most (1+ϑ)/2 for ϑ<2 | PROVED (`RowsEstimatesComplete.obligation_Gehnen2025Graph_estimates_complete_0`) — hub task 6096, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; bound to `model_estimates_complete` on 22 Dec 2026). Earlier: STATED ONLY | Gehnen, Cor 8, p. 11. On model_estimates_complete_vartheta the upper bound is (1+ϑ)/2 for ϑ<2. |
| 27 | `general` | `obligation_Baligacs2026Sublogarithmic_general_1` | Adaptive-hDFS is `O(log n/log log n)`-competitive on every weighted graph (added 18 Nov 2026) | PROVED (`GeneralConstant.obligation_Baligacs2026Sublogarithmic_general_1`) — hub task 6286, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Baligacs, Thm 2, p. 3. Admitted instances satisfy a real O(ln n / ln ln n) upper bound on the model’s time, evaluated at max(3,n). The competitive-ratio model is pending. |
| 28 | `general` | `obligation_Klimm2026Sublogarithmic_general_2` | hDFS*_b is `(2+o(1)) ln n/ln ln n`-competitive for known `n` (added 18 Nov 2026) | PROVED (`GeneralConstant.obligation_Klimm2026Sublogarithmic_general_2`) — hub task 6286, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Klimm, Thms 7 and 11(b). Same real order bound as row 27; the constants, o(1) terms and weight-range bound are omitted. |
| 29 | `general` | `open_general_online_exploration_3` | open question: `O(σ/log σ)` for weights in `[1, 2^σ]` without knowing `σ`? (added 18 Nov 2026) | NOT STATED | The question requires the weight-range parameter σ, its visibility to the algorithm, and a worst-case competitive ratio. |
| 30 | `estimates` | `obligation_lb_Gehnen2025Graph_estimates_0` | worst-case ratio at least min(ϑ,2) for ϑ≥1 | STATED ONLY. Proved is min(ϑ, 3/2) for every ϑ ≥ 1, so the row's bound for ϑ ≤ 3/2 (`EstimatesLower.needsAt_min_three_halves`, `needsAt_of_le_three_halves`, hub task 7369, accepted 27 Dec 2026, Lean f952d2da7), and min(ϑ, 2) also for ϑ ≥ 25/4, with 14/9, 7/4 and 19/10 from ϑ = 2, 3 and 4 on (`EstimatesLowerTwo.needsAt_min_two_of_outside`, `needsAt_bound`, hub task 7375, accepted 27 Dec 2026, Lean 014d31d6a); min(ϑ, 2) also for ϑ ≥ 15/4 (`Rows/EstimatesMiddle.lean`, hub task 7380, accepted 27 Dec 2026, Lean 565483e5e); for rules whose plan minimises the worst ratio, min(ϑ, 2) for every ϑ > 1 (`EstimatesRatio.leastWorst_bound`, hub task 7424, accepted 27 Dec 2026, Lean 14675675b); min(ϑ, 2) for every ϑ ≤ 5/3 and every ϑ ≥ 941/251 (`EstimatesUpper.needsAt_min_two_of_upper`, hub task 7488, accepted 28 Dec 2026, Lean eff2d939a; the part up to 5/3 is `EstimatesReturn.needsAt_of_le_return`, hub task 7453, Lean 5a3d6ee8c); between them the best proved bound is `EstimatesGames.needsAt_gamesBound` (hub task 7532, accepted 28 Dec 2026, Lean 91b9ac964), below min(ϑ, 2); the row is open for 5/3 < ϑ < 941/251 | Gehnen, Thm 3 and Remark 4. The witnesses have the same ϑ. |
| 31 | `estimates-complete` | `obligation_lb_Gehnen2025Graph_estimates_complete_0` | worst-case ratio at least (1+ϑ)/2 for 1≤ϑ≤2 | PROVED (`RowsEstimatesComplete.obligation_lb_Gehnen2025Graph_estimates_complete_0`) — hub task 6096, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; bound to `model_estimates_complete` on 22 Dec 2026). Earlier: STATED ONLY | Gehnen, Thm 10. The witnesses have the same ϑ. Remark 11 and the bipartite bound are outside this row. |
| 32 | `estimates-complete` | `obligation_optimal_time_estimates_complete` | tight ratio (1+ϑ)/2 for 1≤ϑ<2 | PROVED (`RowsEstimatesComplete.obligation_optimal_time_estimates_complete`) — hub task 6096, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; bound to `model_estimates_complete` on 22 Dec 2026). Earlier: STATED ONLY | Gehnen, Cor 8 and Thm 10. |
| 33 | `general` | `obligation_Baligacs2026Constant_general_0` | Traverse_{α,δ} is `O(1)`-competitive on every weighted graph (survey 2026-12-03, result 0; preprint) | PROVED (`GeneralConstant.obligation_Baligacs2026Constant_general_0`) — hub task 6286, accepted 22 Dec 2026 (Lean 5b2370a5d; user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Baligacs, Thm 1, p. 2; proof p. 12: cost ≤ (2δ+2)·56·OPT on power-of-two weights (Obs 5, Lemmas 3, 4, 6, 8, Thm 9 with α ≥ 64, δ ≥ 5α+3), ×2 for rounding (p. 3); α = 64, δ = 323 give 72 576. On `Common.model_general` (#152) the row is an order statement (∃ alg ∃ C, ⌈ALG/OPT⌉ ≤ 2C), faithful to Thm 1 (audit #2494). D1: instances with OPT = 0 are not admitted (inherited from #727/#152; the paper covers them at cost 0). D2: simple graphs only. D3: the explicit constant is not kept (companion row `RBound.atMost 72576` adopted for the 2b). Proved by `traverse`, a variant of Traverse, with ratio 148736 (α = 132, δ = 663); the value 72576 of the paper is not proved. |
| 34 | `general` | `obligation_optimal_time_general_upper` | optimality `tight` on general graphs, upper half: the best deterministic ratio is `O(1)` | PROVED (`GeneralConstant.obligation_optimal_time_general_upper`) — hub task 6286, accepted 22 Dec 2026 (Lean 5b2370a5d; user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Baligacs Thm 1 (upper) and [Baligacs2026Lower] 4 (lower). `tight` is an ORDER statement only (Θ(1)); the exact constant is open (4 vs 72 576), so no constant-level tightness is claimed (audit #2494). D4: the proposition is verbatim row 33. Upper half only: the exact constant and the pair `4 ≤ bestRatio ≤ 72576` are not proved here. |

### Read on the admitted instances (defect queue item 30) — 12 Nov 2026

The generator now emits these rows as `ClaimT` with the same four bounds (`scripts/formalize.py`, `CLAIM_ADMITTED_FAMILIES`): a `Claim` read its memory and time bounds, and any agent or colour bound that reads the instance, on **every** world of the model, the non-admitted ones included.  The proofs of the rows booked PROVED carry over unchanged by `Claim.claimT_of_admitted` (`Formalization/TeamFromInstance.lean`; on the admitted instances the team of the run is the algorithm's and the colours do not depend on the instance); no booking changed.  Rows: `obligation_Baligacs2026Exploration_general_0`, `obligation_Baligacs2026Exploration_minor_free_0`, `obligation_optimal_time_minor_free`, `obligation_Kalyanasundaram1994Constructing_planar_0`, `obligation_optimal_time_planar`, `obligation_Miyazaki2009Restricted_cycles_0`, `obligation_Baligacs2026Randomization_cycles_1`, `obligation_optimal_time_cycles`, `obligation_Baligacs2026Randomization_cycles_randomized_0`, `obligation_optimal_time_cycles_randomized`.

