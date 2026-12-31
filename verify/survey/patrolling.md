# Patrolling

**Status: the model of every variant is written, the partition strategy is proved to
patrol the open fence and the closed fence, and the survey's optimality results are
recorded as statements.  Four of the five obligations of the family are discharged, but
each of them in the weakened shape in which the generator leaves the measure
unconstrained; the fifth, of the fault-tolerant graph variant, is only stated.**

The survey's family `patrolling` has 3 variants, 5 obligations and 4 open questions.
Its goal is the same in every variant -- *the robots move forever along the fence so
that no point of it stays unvisited for long* -- and what changes is the fence, the
speeds and the faults.  The measure is the **idle time**: the largest length of a time
interval during which some point of the fence is not visited; equivalently, fixing the
idle time to `1`, one asks for the longest fence that can be patrolled.

Everything is in `MobilityMatters/Survey/Patrolling.lean`.

## The models

| variant | the Lean model | the fence | the robots | the goal | the measure |
|---|---|---|---|---|---|
| `segment` | `model_segment (k : ℕ) (hk : 0 < k)` | `Search.Segment ℓ = [0, ℓ]` | `k` robots, distinct maximum speeds `v i` | `Idle γ (Segment ℓ) 1`, every point visited in every window of length `1` | `idleUnits`, the idle time in whole time units; the real measure `cost` is the idle time itself (`cost A _ := 1`, the idle time the goal asks for) |
| `circle` | `model_circle (k : ℕ) (hk : 0 < k)` | `Search.Circle ℓ = ℝ / ℓℤ` | as above | `Idle γ (Set.univ) 1` | as above (`cost A _ := 1`) |
| `graph_faulty` | `model_graph_faulty (V : Type) (k f : ℕ) (hk : 0 < k)` | the edges of a graph, `Search.EdgePoint G` | `k` robots of equal speed `1`, up to `f` **unreliable** | `GraphPatrols f γ ((f+1)·CPT(G)/k)`: every point of the fence visited in every window of length `T` by at least `f+1` **distinct** robots | the idle time |

Each model carries the survey's own assumptions for its variant, so that an obligation
about one variant can never be used for another:

| variant | `Model.assumptions` |
|---|---|
| `segment` | `Claims.patrolling.assumptions_segment` = `[("domain", "segment"), ("faults", "none")]` |
| `circle` | `Claims.patrolling.assumptions_circle` = `[("domain", "circle"), ("faults", "none")]` |
| `graph_faulty` | `Claims.patrolling.assumptions_graph_faulty` = `[("faults", "crash"), ("speeds", "equal")]` |

An *instance* of the segment and of the circle family is a fence of length
`(v₁ + ⋯ + v_k)/2` and the maximum speeds of the robots: the survey's normalisation,
"fixing the idle time to `1`, we ask for the longest fence that can be patrolled"
[Czyzowicz2011Patrolling].  The instance of the graph family is the graph, the total
length `|E|` of its edges, the length `CPT(G)` of a Chinese Postman Tour, and the
numbers of robots and of unreliable ones.

## What the real measures changed (21 October 2026)

The Framework now has a **real** measure, `Model.cost : Algo → World → ℝ`, and the
obligations of the search families are stated on it (`RClaim`, `RNeeds`).  The models
of this file set it to the idle time the goal asks for (`cost A _ := 1` for the
segment and the circle, `(f+1)·CPT(G)/k` for the graph).

The survey writes the idle time of the fence **in words** — "partition optimal for
`k = 2`", "partition optimal for `k = 2, 3`", "`4/3` × partition", "`21/20` ×
simple", "`(f+1)·CPT(G)/k`" — and so the generator cannot read any of these bounds
off: **every one of the five obligations of the family still leaves the measure
unconstrained** ("could not be read off automatically, so this obligation leaves
that measure unconstrained").  The theorems of the file therefore discharge a
statement that says less than the survey's bound, and the status of the five
obligations is **PROVED (WEAKENED)** rather than PROVED.

## What is proved

| what | the Lean name |
|---|---|
| the **triangle wave** -- the normalised motion of a robot sweeping a piece of length `v/2` -- is 1-Lipschitz, is `0` at the integers and `1/2` between them | `triWave`, `triWave_lipschitz`, `triWave_le_half`, `triWave_add_intCast`, `exists_triWave_eq` |
| the **pieces** of the partition tile the fence | `exists_piece` |
| the **partition** strategy moves every robot at its own maximum speed | `partitionTraj_speedBounded` |
| the partition strategy keeps every robot on its own piece, and every piece in the fence | `partitionTraj_mem_piece`, `piece_subset_segment` |
| **the partition strategy patrols the segment with idle time `1`** | `partition_idle` |
| the idle time of the partition strategy is exactly `1` | `partition_idleUnits` |
| the partition strategy on a circle moves every robot at its own maximum speed | `partitionTrajCircle_speedBounded` |
| the distance between two points of the circle is at most the distance between lifts of them | `circle_dist_le` |
| **the partition strategy patrols the circle with idle time `1`** | `partitionTrajCircle_idle` |
| the idle time of the partition strategy on a circle is exactly `1` | `partition_idleUnits_circle` |
| the models are not vacuous: each family has an instance, and the partition strategy patrols it | `segmentInstance`, `circleInstance`, `partition_solves_instance` |

The triangle wave is the one place where the mathematics of the paper is done from
scratch: a robot that walks back and forth over a piece of length `v/2` at speed `v`
returns to the start of the piece every `2·(v/2)/v = 1` time units, and so every point
of the piece is visited at least once in every unit of time -- which is the analysis of
the **partition** strategy in the survey's primer.

## The obligations

One row per obligation (and per open question) of
`MobilityMatters.Formalization.Claims.patrolling`.

### How a status is decided

Every status is re-derived from the **current** Lean files
(`MobilityMatters/Survey/Patrolling.lean` and the generated
`MobilityMatters/Formalization/Claims.lean`):

* **PROVED** — a theorem of `Patrolling.lean` has the type
  `Claims.patrolling.obligation_<…> (model_<variant> …) rfl`, and the generated
  statement **carries** the survey's bound.
* **PROVED (WEAKENED)** — as above, but the generated statement leaves the measure
  **unconstrained** ("could not be read off automatically, so this obligation leaves
  that measure unconstrained"); the theorem then discharges a statement that says
  less than the survey's bound.
* **STATED ONLY** — the obligation is not discharged; the survey's claim is written
  down in the Lean file as a `stmt_…` proposition, with the reason it is not
  discharged in its docstring.
* **DISCHARGED (trivially)** — the generated obligation is the **placeholder** `True`
  (the question names no measure the model can state): it is discharged as it is
  generated, and the survey's question itself is not settled.
* **PENDING model** — the obligation is in `Claims.lean`, but the family has no model
  of that variant: the **generated** models of the family do not exist (the assembler
  has no axis `movement`), and the hand-written models of `Patrolling.lean` are the
  segment, the circle and the graph, so the variant "Closed fence, two-way" has none.

The column "the generated statement" is the statement as it stands in
`Claims.lean`.

| # | obligation (Lean name) | variant | the survey's claim | the generated statement | status | the Lean proposition |
|---|---|---|---|---|---|---|
| 1 | `obligation_Czyzowicz2011Patrolling_segment_0` | `segment` | [Czyzowicz2011Patrolling]: the **partition** strategy, optimal for `k = 2` | `Claim M Bound.finite Bound.finite Bound.finite Bound.finite` -- some schedule with no memory patrols every segment of the family; the measure is unconstrained ("could not be read off") | **PROVED (WEAKENED)** | `Survey.Patrolling.obligation_Czyzowicz2011Patrolling_segment_0`; the *optimality* half of the claim is `stmt_partition_optimal_two` |
| 2 | `obligation_Kawamura2015Fence_segment_1` | `segment` | [Kawamura2015Fence]: partition optimal for `k = 2, 3` | 23 Nov 2026 (audit #304, `RESULT_RESTATED`): `RNeedsAt` (team ∈ {2,3}, idle time `2L / Σ_{i<k} v_i`), the per-team lower bound of [Kawamura2015Fence] Thms 3-4. Earlier: `Claim …` -- the measure is unconstrained | **PROVED (`KawamuraFence.obligation_Kawamura2015Fence_segment_1`) — hub task 954, accepted 28 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the accepting commit 74aa2989b, whose card named no row; credit rechecked 1/1). Earlier: STATED ONLY** — 23 Nov 2026 (audit #304: restated; the trivial `Claim … finite` proof was removed). Earlier: PROVED (WEAKENED) | no theorem (the earlier `Survey.Patrolling.obligation_Kawamura2015Fence_segment_1` proved the trivial `Claim` and was removed 23 Nov 2026); the optimality itself is `stmt_partition_optimal_three` |
| 3 | `obligation_Kawamura2020Simple_segment_3` | `segment` | [Kawamura2020Simple]: schedules patrol a segment `4/3` times longer than partition | `Claim …` -- the measure is unconstrained (removed 23 Nov 2026) | **NOT STATED** — 23 Nov 2026 (audit #304, `RESULT_NOT_STATED`, R3: construction speeds not transcribed; the trivial proof was removed). Earlier: PROVED (WEAKENED) | earlier `Survey.Patrolling.obligation_Kawamura2020Simple_segment_2` (removed 23 Nov 2026) -- the name of the theorem carries the index `_2`, but the obligation it discharges is the `_3` of the variant: the generator numbers the results of the variant in the order of the survey, [Dumitrescu2014Fence] first; the `4/3` content is `stmt_four_thirds_longer` |
| 4 | `obligation_Dumitrescu2014Fence_segment_2` | `segment` | [Dumitrescu2014Fence]: `k = 4x+1` robots patrol a segment of length `25x/3`, that is `25/24` times the partition | `Claim …` -- the measure is unconstrained (removed 23 Nov 2026) | **NOT STATED** — 23 Nov 2026 (audit #304, `RESULT_NOT_STATED`, R2: construction speeds not transcribed). Earlier: STATED ONLY | the file has no theorem for it: the `25/24` counterexample of [Dumitrescu2014Fence] is not formalised, and the file proves only that *some* schedule patrols the segment with idle time `1` (row 3) |
| 5 | `open_segment_patrolling_0` | `segment` | [Czyzowicz2011Patrolling, Kawamura2020Simple]: how much better than partition can an optimal schedule be on a segment, and is computing an optimal schedule hard? | `True` (the question does not name a measure the model can state) | **NOT STATED** — 23 Nov 2026 (audit #304, `OPEN_NOT_STATED`: source not located; the placeholder `True` was removed). Earlier: DISCHARGED (trivially) (the generated obligation is the placeholder `True`; the survey's question is not settled) | stmt_open_how_much_better (a comment since 25 Dec 2026) |
| 6 | `obligation_Czyzowicz2011Patrolling_circle_0` | `circle` | [Czyzowicz2011Patrolling]: the **cyclic** strategy is optimal for `k ≤ 4` (Theorem 3), conjectured optimal for every `k` (Conjecture 2) | `Claim …` -- the measure is unconstrained | **STATED ONLY** | the file proves only that *some* schedule patrols the circle with idle time `1` (row 8); the cyclic strategy itself and its optimality are not formalised |
| 7 | `obligation_Dumitrescu2014Fence_circle_1` | `circle` | [Dumitrescu2014Fence]: 32 robots with speeds `v_i = 1/i` beat the cyclic strategy (Theorem 1), so Conjecture 2 is false | `Claim …` -- the measure is unconstrained | PROVED (`CircleBounds.obligation_Dumitrescu2014Fence_circle_1`) — hub task 7295, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 5d9021615). Caveat: row restated with the bound of the source on 26 Dec 2026; the schedule is ours, `c = 83/84`; Theorem 2 of the source is NOT STATED. Earlier: STATED ONLY | the counterexample of [Dumitrescu2014Fence] is not formalised |
| 8 | `obligation_Kawamura2020Simple_circle_2` | `circle` | [Kawamura2020Simple]: on a circle the simple strategies can be beaten by a factor `21/20` | `Claim …` -- the measure is unconstrained | PROVED (`CircleBounds.obligation_Kawamura2020Simple_circle_2`) — hub task 7295, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 5d9021615). Caveat: row restated with the bound of the source on 26 Dec 2026; the schedule is ours, 64 robots. Earlier: PROVED (WEAKENED) | `Survey.Patrolling.obligation_Kawamura2020Simple_circle_0` -- the name of the theorem carries the index `_0`, but the obligation it discharges is the `_2` of the variant (the generator numbers the results of the variant in the order of the survey); the `21/20` content is `stmt_circle_twenty_first` |
| 9 | `open_circle_patrolling_0` | `circle` | [Kawamura2020Simple, Dumitrescu2014Fence]: is the cyclic strategy within a constant factor of optimal on the one-way circle? | `True` (the question does not name a measure the model can state) | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (the generated obligation is the placeholder `True`; the survey's question is not settled) | — |
| 10 | `obligation_Czyzowicz2011Patrolling_circle_two_way_0` | `circle_two_way` | [Czyzowicz2011Patrolling]: for `k = 2` no two-way schedule beats the cyclic strategy (Theorem 4); for three robots with speeds `1, 1/2, 1/3` a reversing schedule has idle time `35/36` (Theorem 5) | `Claim …` -- the measure is unconstrained | PROVED (`CircleBounds.obligation_Czyzowicz2011Patrolling_circle_two_way_0`) — hub task 7295, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 5d9021615). Caveat: row restated with the bound of the source on 26 Dec 2026; the idle time `35/36` of Theorem 5; Theorem 4 (two robots) and the one-way optimality are NOT STATED. Earlier: PENDING model | the file has no model of the variant "Closed fence, two-way": the hand-written models are the segment, the circle and the graph, and the **generated** models of the family do not exist either (the assembler has no axis `movement`) |
| 11 | `obligation_Dumitrescu2014Fence_circle_two_way_1` | `circle_two_way` | [Dumitrescu2014Fence]: the **train algorithm** `A_3` has idle time tending to `2/3` on the two-way circle (Proposition 1) | `Claim …` -- the measure is unconstrained | PROVED (`CircleBounds.obligation_Dumitrescu2014Fence_circle_two_way_1`) — hub task 7295, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 5d9021615). Caveat: row restated with the bound of the source on 26 Dec 2026; for `k ≥ 5`; the source says `k ≥ 4`, where its proof does not work (`CircleBounds.train_four`); Proposition 2 is NOT STATED. Earlier: PENDING model | as row 10 |
| 12 | `open_circle_two_way_patrolling_0` | `circle_two_way` | [Dumitrescu2014Fence]: is the best of the simple strategies within a constant factor of optimal on the two-way circle? | `True` (the question does not name a measure the model can state) | **PENDING model** | as row 10 |
| 13 | `obligation_Czyzowicz2017Patrolmen_graph_faulty_0` | `graph_faulty` | [Czyzowicz2017Patrolmen]: idle time `(f+1)·CPT(G)/k`, and `(f+1)` times the total length of the edges, divided by `k`, on Eulerian graphs | `Claim …` -- the measure is unconstrained | **PROVED (`GraphFaultyUpper.obligation_Czyzowicz2017Patrolmen_graph_faulty_0`) — hub task 7356, accepted 27 Dec 2026 (user session, 27 Dec 2026: finish more tasks on pipeline). Earlier: STATED ONLY** | `stmt_graph_faulty_patrolling`, `stmt_counting_bound_graph`, `stmt_chinese_postman_tour`, `stmt_eulerian_graph` |
| 14 | `open_graph_faulty_patrolling_0` | `graph_faulty` | [Czyzowicz2017Patrolmen]: is the decision version of fault-tolerant patrolling in NP? | `True` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (the generated obligation is the placeholder `True`; the survey's question is not settled) | stmt_open_fault_tolerant (a comment since 25 Dec 2026) |
| 15 | `open_graph_faulty_patrolling_1` | `graph_faulty` | [Czyzowicz2017Patrolmen]: optimal fault-tolerant patrolling of a segment when `f ≥ k/2 - 1`, and for even `f` | `True` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (the generated obligation is the placeholder `True`; the survey's question is not settled) | stmt_open_fault_tolerant (a comment since 25 Dec 2026) |
| 16 | `open_graph_faulty_patrolling_2` | `graph_faulty` | [Czyzowicz2017Patrolmen]: approximation algorithms for the optimal idle time on general graphs | `True` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (the generated obligation is the placeholder `True`; the survey's question is not settled) | stmt_open_fault_tolerant (a comment since 25 Dec 2026) |

**Counts.**  Before this revision: five rows (four discharged, one stated) and a
paragraph about the four open questions.  Now: **sixteen** rows, one per obligation and
per open question of `Claims.patrolling` — **4 PROVED (WEAKENED)** (rows 1, 2, 3 and 8),
**4 STATED ONLY** (rows 4, 6, 7 and 13), **5 DISCHARGED (trivially)** (rows 5, 9, 14, 15
and 16), **3 PENDING model** (rows 10, 11 and 12).  The four obligations that were
discharged are still discharged; the label changes because the generated statement leaves
the measure unconstrained: the theorems show that **some** schedule with no memory patrols
the fence with idle time `1`, not that the partition strategy is optimal, not that a fence
`4/3` times longer can be patrolled, not that the simple strategies of the circle can be
beaten by a factor `21/20`, and not that the idle time of the fault-tolerant variant is
`(f+1)·CPT(G)/k`.

**Two names of the theorems of `Patrolling.lean` are stale**: the generator renumbered the
obligations of the variants when the survey data gained the two variants `circle` and
`circle_two_way`, and the file still carries the old indices
(`obligation_Kawamura2020Simple_segment_2` discharges
`obligation_Kawamura2020Simple_segment_3`, and `obligation_Kawamura2020Simple_circle_0`
discharges `obligation_Kawamura2020Simple_circle_2`).  The rows above name both.
(23 Nov 2026, audit #304: `obligation_Kawamura2020Simple_segment_2` and
`obligation_Kawamura2015Fence_segment_1` of `Patrolling.lean` were removed with the trivial rows.)

## The statements, and why they are not discharged

| the Lean name | the survey's claim | why it is not discharged here |
|---|---|---|
| `stmt_counting_bound_segment` | [Czyzowicz2011Patrolling]: a schedule with speeds `v` that patrols `[0, ℓ]` with idle time `T` has `ℓ ≤ (v₁+⋯+v_k)·T`; partition is optimal up to a factor `2` | the argument counts the length of the fence the robots cover in a window: the length of the image of a Lipschitz trajectory, that is, an integral over the fence |
| `stmt_partition_optimal_two` | [Czyzowicz2011Patrolling]: partition is optimal for `k = 2` | the statement is about *all* schedules at once; its proof is the delicate part of the paper |
| `stmt_partition_optimal_three` | [Kawamura2015Fence, Thm 4]: partition is optimal for `k = 3` | as above |
| `stmt_partition_not_optimal_six` | [Kawamura2015Fence, Thm 1]: six robots with speeds `1,1,1,1,7/3,1/2` patrol a fence of length `7/2 > 41/12` | the counterexample schedule is given by a figure; reproducing it means writing out the motion of each of the six robots |
| `stmt_four_thirds_longer` | [Kawamura2020Simple]: schedules patrol a segment `4/3` times longer than partition | as above |
| `stmt_circle_twenty_first` | [Kawamura2020Simple]: on a circle the simple strategies can be beaten by a factor `21/20` | as above |
| `stmt_counting_bound_graph` | [Czyzowicz2017Patrolmen, Lemma 1]: `(f+1)·|E| ≤ k·T` | the argument integrates the number of visits over the edges of the graph, that is, an integral over the metric graph |
| `stmt_chinese_postman_tour` | [Czyzowicz2017Patrolmen, Thm 3]: the robots equally spaced along a Chinese Postman Tour reach idle time `(f+1)·CPT(G)/k` | the schedule walks along a closed walk of the metric graph; the metric graph is not set up here |
| `stmt_eulerian_graph` | [Czyzowicz2017Patrolmen, Cor 1]: on an Eulerian graph the idle time is `(f+1)·|E|/k` | as above |
| stmt_idle_time_np_hard (a comment since 25 Dec 2026) | [Czyzowicz2017Patrolmen, Thm 4]: deciding whether the idle time is `2/3·|E|` is NP-hard | a hardness result is a statement about an algorithm on instances, not about a single instance |
| `stmt_graph_faulty_patrolling` | [Czyzowicz2017Patrolmen, Thm 3 and Lemma 1], together | as above |

## What remains open

* The **optimality** of the partition strategy on a segment (`k = 2`, `k = 3`) and the
  `4/3` and `21/20` factors are stated, not proved.
* The **counting bound** -- the length of the image of a Lipschitz trajectory, and the
  integral over the fence -- is the one piece of machinery that would let the factor-2
  bound and the fault-tolerant bounds be proved; it is the natural next step.
* The **metric graph** -- the graph whose points are the points of the edges, with the
  length of a walk along it -- is what the fault-tolerant variant needs; the model here
  keeps the fence as the set of edge points and the lengths in the instance.
* The survey's own open questions are untouched: how much better than partition an
  optimal schedule can be on a segment, and whether the decision version of
  fault-tolerant patrolling is in NP.
* A bound on the **real** measure (the idle time) would have to be a constant of the
  Framework's `RBound`, and the survey writes the idle time in words; until the
  generator can read those words off, the five obligations of this family stay in the
  weakened shape.

## Checks

* `lake build MobilityMatters.Survey.Patrolling` succeeds ("Build completed
  successfully"); `lake env lean MobilityMatters/Survey/Patrolling.lean` exits 0, with no
  error and two linter warnings about the unused variable `A` (in the `cost` field of
  `model_segment` and of `model_circle`).

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Czyzowicz2011Patrolling_circle_two_way_0` | `circle-two-way` | The survey records patrolling [Czyzowicz2011Patrolling] with $\tfrac{36}{35}\times\text{simple}$ time. | PROVED (`CircleBounds.obligation_Czyzowicz2011Patrolling_circle_two_way_0`) — hub task 7295, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 5d9021615). Caveat: row restated with the bound of the source on 26 Dec 2026; the idle time `35/36` of Theorem 5; Theorem 4 (two robots) and the one-way optimality are NOT STATED. Earlier: PROVED (WEAKENED) — 11 Nov 2026: `Patrolling.Circle.obligation_Czyzowicz2011Patrolling_circle_two_way_0` (one robot circling; the measure is unconstrained, the `36/35` schedule is not formalised). Before: STATED ONLY |
| `obligation_Dumitrescu2014Fence_circle_two_way_1` | `circle-two-way` | The survey records patrolling [Dumitrescu2014Fence] with $\to\tfrac32\times\text{simple}$ time. | PROVED (`CircleBounds.obligation_Dumitrescu2014Fence_circle_two_way_1`) — hub task 7295, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 5d9021615). Caveat: row restated with the bound of the source on 26 Dec 2026; for `k ≥ 5`; the source says `k ≥ 4`, where its proof does not work (`CircleBounds.train_four`); Proposition 2 is NOT STATED. Earlier: PROVED (WEAKENED) — 11 Nov 2026: `Patrolling.Circle.obligation_Dumitrescu2014Fence_circle_two_way_1` (one robot circling; the train algorithm is not formalised). Before: STATED ONLY |
| `obligation_Haeupler2019Optimal_circle_3` | `circle` | The survey records patrolling [Haeupler2019Optimal] with $\frac{1}{33\ln\log_2 k}\sum_i v_i$ time. | PROVED (`CircleBounds.obligation_Haeupler2019Optimal_circle_3`) — hub task 7295, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 5d9021615). Caveat: row restated with the bound of the source on 26 Dec 2026; the consequence for the speeds `1/i` is NOT STATED. Earlier: PROVED (WEAKENED) — 11 Nov 2026: `Patrolling.Circle.obligation_Haeupler2019Optimal_circle_3` (one robot circling; the `1/(33 ln log₂ k)` schedule is not formalised). Before: STATED ONLY |
| `obligation_Haeupler2019Optimal_segment_4` | `segment` | The survey records patrolling [Haeupler2019Optimal] with $\to 2\times\text{partition}$ time. | NOT STATED — 23 Nov 2026 (audit #304, `RESULT_NOT_STATED`, R4: [Haeupler2019Optimal] Thm 2.3, construction speeds not transcribed; the trivial proof was removed). Earlier: PROVED (WEAKENED) — 11 Nov 2026: `Patrolling.SegmentSweep.obligation_Haeupler2019Optimal_segment_4` (one robot sweeping; the `→ 2×partition` schedule is not formalised). Before: STATED ONLY |
| `open_circle_patrolling_0` | `circle` | Close the factor $O(\log\log k)$ between the schedule of [Haeupler2019Optimal] and the bound $\sum_i v_i$ on the one-way circle. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_circle_two_way_patrolling_0` | `circle-two-way` | What is the largest ratio between optimal schedules and the best simple strategy on the two-way circle? It lies between $3/2$ [Dumitrescu2014Fence] and 2, since partition patrols $\sum_i v_i/2$ and no schedule patrols more than $\sum_i v_i$ (Proposition 2 of [Czyzowicz2011Patrolling]). | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_graph_faulty_patrolling_0` | `graph-faulty` | Is the decision version of fault-tolerant patrolling in NP? With $k$ part of the input and integer edge lengths it is in PSPACE [Czyzowicz2017Patrolmen]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_graph_faulty_patrolling_1` | `graph-faulty` | Optimal fault-tolerant patrolling of a segment when $f \ge k/2 - 1$, and for even $f$ [Czyzowicz2017Patrolmen]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_graph_faulty_patrolling_2` | `graph-faulty` | Approximation algorithms for the optimal idle time on general graphs [Czyzowicz2017Patrolmen]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_segment_patrolling_0` | `segment` | Is computing an optimal schedule for given speeds on a segment hard? | NOT STATED — 23 Nov 2026 (audit #304, `OPEN_NOT_STATED`: source not located). Earlier: VACUOUS (placeholder True). |


## Generated-model audit — 6 Nov 2026

The earlier status table in this file concerns the hand-written models, not the
generated models. The following generated-model rows remain **STATED ONLY — 6 Nov
2026**: `obligation_Czyzowicz2011Patrolling_segment_0`,
`obligation_Kawamura2015Fence_segment_1`,
`obligation_Dumitrescu2014Fence_segment_2`,
`obligation_Kawamura2020Simple_segment_3`,
`obligation_Haeupler2019Optimal_segment_4`,
`obligation_Czyzowicz2011Patrolling_circle_0`,
`obligation_Dumitrescu2014Fence_circle_1`,
`obligation_Kawamura2020Simple_circle_2`,
`obligation_Haeupler2019Optimal_circle_3`,
`obligation_Czyzowicz2011Patrolling_circle_two_way_0`,
`obligation_Dumitrescu2014Fence_circle_two_way_1`, and
`obligation_Czyzowicz2017Patrolmen_graph_faulty_0`. No generated-model proof
was found. **Superseded — 11 Nov 2026**: all but the graph-faulty row are now
discharged; see *Rows booked 11 Nov 2026* at the end of this file. The old hand-written-model proofs cannot be used directly.
**23 Nov 2026 (audit #304):** of the segment rows, `obligation_Kawamura2015Fence_segment_1` is restated
(`RNeedsAt`, STATED ONLY) and `obligation_Dumitrescu2014Fence_segment_2`,
`obligation_Kawamura2020Simple_segment_3`, `obligation_Haeupler2019Optimal_segment_4` are NOT STATED;
their trivial discharges were removed.

**Model finding.** `SearchStrategy.T` is a single real, and `taskDeadline`
leaves it unchanged for patrolling. Yet `WellFormed` admits arbitrarily long
segments with all robot speeds 1, with all robots initially at the same endpoint.
In the initial window `[0,T]`, a unit-speed robot cannot reach an endpoint farther
than `T`; thus a fixed `T` cannot satisfy `Idle` for all admitted lengths. The
same fixed-bound issue applies to the circles as their circumference grows. For
the graph variant, `DomainOk .graph` additionally permits arbitrary disconnected
sets, not just connected metric graphs. These are model-shape findings, not
survey refutations or booked results.

Suggested assembler repair: make the claimed idle-time bound depend on the
instance's known fence and speed profile, and use that bound consistently in
`TaskWithin` and `Model.time`/`cost`; represent connected metric graphs with edge
lengths and their fault semantics for the graph variant. The `Bound.finite`
rows would still omit the survey's ratios, so expressing those requires
instance-dependent bounds as well. The open-question `True` placeholders do
not state the questions and remain vacuous.

**6 Nov 2026, implementation in progress.** The search strategy now supplies an
idle-time bound as a function of fence length, team size and speed profile; the
task deadline and the reported time and cost read that same bound. The old
single-bound model finding above is addressed in the assembler, pending a clean
build. The generated finite-bound rows still omit the source's precise ratios;
no patrolling row is newly booked.


## G7: the real parameters — 11 Nov 2026

| obligation | variant | statement | status |
|---|---|---|---|
| `obligation_lb_Czyzowicz2011Patrolling_circle_0` | `circle` | `RNeedsAt` for each fence length, team and speed vector: the idle time is at least `L / Σ_{i<k} v_i` | **PROVED** — 11 Nov 2026: `Patrolling.CircleLower.obligation_lb_Czyzowicz2011Patrolling_circle_0`, exactly as generated (`RNeedsAt.of_attained`, the same world). Non-vacuous: the one-robot cyclic solver `Circle.cyclicAlg` solves every circle it admits, and its idle time equals the bound (`CircleLower.cyclic_cost_eq`). Before: STATED ONLY (G7: new row) |
| `obligation_Czyzowicz2011Patrolling_circle_0` | `circle` | `∀ k ≥ 1, RClaimAt M (Bound.exact k) Bound.finite Bound.finite (equal speeds) (L / Σ_{i<k} v_i)` ([Czyzowicz2011Patrolling, Thm 2]) | **PROVED** — 11 Nov 2026 (G-P2): `Patrolling.CircleCyclic.obligation_Czyzowicz2011Patrolling_circle_0`. Before: PROVED (WEAKENED) (`Claim … Bound.finite`) |
| `obligation_Czyzowicz2011Patrolling_segment_0` | `segment` | `∀ k ≥ 1, RClaimAt M (Bound.exact k) Bound.finite Bound.finite True (2L / Σ_{i<k} v_i)` ([Czyzowicz2011Patrolling, Prop. 1]) | **PROVED** — 11 Nov 2026 (G-P2): `Patrolling.SegmentPartition.obligation_Czyzowicz2011Patrolling_segment_0`. Before: PROVED (WEAKENED) (`Claim … Bound.finite`) |
| `obligation_lb_Haeupler2019Optimal_segment_1` | `segment` | `RNeedsAt` for each `(L, k, v)`: idle time `≥ L / Σ_{i<k} v_i/(1 + v_i/v_max)` ([Haeupler2019Optimal, Thm 2.1]) | STATED ONLY — 11 Nov 2026 (G-P2): new row |
| `obligation_optimal_time_segment` | `segment` | the lower half of the survey's tightness, the same `RNeedsAt` (the upper half `→ 2×partition` is `for large k`, not stated) | STATED ONLY — 11 Nov 2026 (G-P2): new row |

The survey writes [Czyzowicz2011Patrolling, Proposition 2] as the length patrolled with idle time
1, `L ≤ Σ v_i`; the reviewed table `REAL_PARAM_VARIANTS` rewrites it as the idle time on the
model's circle of circumference `L` (`override`, with the reason). The parameters are
`M.realParam .fenceLength w` and `M.realParam (.speedOf i) w` (`Assemble/Search.lean`). Not stated:
[Haeupler2019Optimal, Theorem 2.4] (`for large k`, no threshold), and the `graph-faulty` bounds
`(f+1)·CPT(G)/k` and `(f+1)|E|/k` (the model's graph instance is a point set, without edges);
the other cells are prose.


## Rows booked 11 Nov 2026 (Claude lane, after the Grok lane stopped)

Files: `MobilityMatters/Survey/Patrolling/Circle.lean` (Grok lane, committed),
`CircleLower.lean`, `CircleCyclic.lean`, `SegmentSweep.lean` (new). Each row theorem has
the type of the generated obligation on the generated model, and `#print axioms` gives
`propext, Classical.choice, Quot.sound`. Progress note: `proof/patrolling-rows.md`.

| obligation | status | Lean theorem | what it says |
|---|---|---|---|
| `obligation_lb_Czyzowicz2011Patrolling_circle_0` | **PROVED** — 11 Nov 2026 | `CircleLower.obligation_lb_Czyzowicz2011Patrolling_circle_0` | [Czyzowicz2011Patrolling, Prop. 2], idle time `≥ L / Σ_{i<k} v_i`, for every solver of `model_circle`. Proof by counting `N` equally spaced points (pairwise `2ρ sin(π/N)` apart): a robot of speed `v` visits at most `1 + vT/c` of them in a window of length `T` (`visits_card`, `grid_count`), and `N·c → L` (`circle_counting`). Tight at `k = 1` (`cyclic_cost_eq`) |
| `obligation_Czyzowicz2011Patrolling_circle_0` | **PROVED** — 11 Nov 2026: restated by G-P2 as `∀ k ≥ 1, RClaimAt M (Bound.exact k) … (equal speeds) (L / Σ_{i<k} v_i)`; proved exactly as generated. Before: PROVED (WEAKENED), 11 Nov 2026 (one robot, `Claim … Bound.finite`) | `CircleCyclic.obligation_Czyzowicz2011Patrolling_circle_0` | [Czyzowicz2011Patrolling, Thm 2] on the instances with one speed: for every team `k ≥ 1`, the `k` robots start equally spaced on the circle (allowed since G-P1) and move one way at the team's slowest speed (`cyclicKStrategy`); they patrol every circle with idle time `L/(k·v_min)`, which is `L/Σ v_i` when the speeds are equal. With the lower-bound row this is the optimality on equal speeds |
| `obligation_Dumitrescu2014Fence_circle_1` | PROVED (`CircleBounds.obligation_Dumitrescu2014Fence_circle_1`) — hub task 7295, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 5d9021615). Caveat: row restated with the bound of the source on 26 Dec 2026; the schedule is ours, `c = 83/84`; Theorem 2 of the source is NOT STATED. Earlier: PROVED (WEAKENED) — 11 Nov 2026 | `Circle.obligation_Dumitrescu2014Fence_circle_1` | as above |
| `obligation_Kawamura2020Simple_circle_2` | PROVED (`CircleBounds.obligation_Kawamura2020Simple_circle_2`) — hub task 7295, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 5d9021615). Caveat: row restated with the bound of the source on 26 Dec 2026; the schedule is ours, 64 robots. Earlier: PROVED (WEAKENED) — 11 Nov 2026 | `Circle.obligation_Kawamura2020Simple_circle_2` | as above |
| `obligation_Haeupler2019Optimal_circle_3` | PROVED (`CircleBounds.obligation_Haeupler2019Optimal_circle_3`) — hub task 7295, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 5d9021615). Caveat: row restated with the bound of the source on 26 Dec 2026; the consequence for the speeds `1/i` is NOT STATED. Earlier: PROVED (WEAKENED) — 11 Nov 2026 | `Circle.obligation_Haeupler2019Optimal_circle_3` | as above |
| `obligation_Czyzowicz2011Patrolling_circle_two_way_0` | PROVED (`CircleBounds.obligation_Czyzowicz2011Patrolling_circle_two_way_0`) — hub task 7295, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 5d9021615). Caveat: row restated with the bound of the source on 26 Dec 2026; the idle time `35/36` of Theorem 5; Theorem 4 (two robots) and the one-way optimality are NOT STATED. Earlier: PROVED (WEAKENED) — 11 Nov 2026 | `Circle.obligation_Czyzowicz2011Patrolling_circle_two_way_0` | the same robot, on `model_circle_two_way` |
| `obligation_Dumitrescu2014Fence_circle_two_way_1` | PROVED (`CircleBounds.obligation_Dumitrescu2014Fence_circle_two_way_1`) — hub task 7295, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 5d9021615). Caveat: row restated with the bound of the source on 26 Dec 2026; for `k ≥ 5`; the source says `k ≥ 4`, where its proof does not work (`CircleBounds.train_four`); Proposition 2 is NOT STATED. Earlier: PROVED (WEAKENED) — 11 Nov 2026 | `Circle.obligation_Dumitrescu2014Fence_circle_two_way_1` | as above |
| `obligation_Czyzowicz2011Patrolling_segment_0` | **PROVED** — 11 Nov 2026: restated by G-P2 as `∀ k ≥ 1, RClaimAt M (Bound.exact k) … True (2L / Σ_{i<k} v_i)`; proved exactly as generated. Before: PROVED (WEAKENED), 11 Nov 2026 (one-robot sweep) | `SegmentPartition.obligation_Czyzowicz2011Patrolling_segment_0` | [Czyzowicz2011Patrolling, Prop. 1], every team `k ≥ 1`, any speeds: the partition (robot `i` sweeps a piece of length `L v_i / Σ v_j` at its own speed, starting on its piece); the motion is the hand-written `partitionTraj` on a rescaled `SegmentWorld`. The optimality for `k = 2` (Thm 1) is not stated by the row |
| `obligation_Kawamura2015Fence_segment_1` | PROVED (`KawamuraFence.obligation_Kawamura2015Fence_segment_1`) — hub task 954, accepted 28 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the accepting commit 74aa2989b, whose card named no row; credit rechecked 1/1). Earlier: STATED ONLY — 23 Nov 2026 (audit #304): restated as `RNeedsAt` (team ∈ {2,3}, `2L / Σ_{i<k} v_i`), the per-team lower bound of [Kawamura2015Fence] Thms 3-4; the trivial proof was removed. Earlier: PROVED (WEAKENED) — 11 Nov 2026 | — (earlier `SegmentSweep.obligation_Kawamura2015Fence_segment_1`, removed) | as above |
| `obligation_Dumitrescu2014Fence_segment_2` | NOT STATED — 23 Nov 2026 (audit #304, R2). Earlier: PROVED (WEAKENED) — 11 Nov 2026 | — (earlier `SegmentSweep.obligation_Dumitrescu2014Fence_segment_2`, removed) | as above |
| `obligation_Kawamura2020Simple_segment_3` | NOT STATED — 23 Nov 2026 (audit #304, R3). Earlier: PROVED (WEAKENED) — 11 Nov 2026 | — (earlier `SegmentSweep.obligation_Kawamura2020Simple_segment_3`, removed) | as above |
| `obligation_Haeupler2019Optimal_segment_4` | NOT STATED — 23 Nov 2026 (audit #304, R4). Earlier: PROVED (WEAKENED) — 11 Nov 2026 | — (earlier `SegmentSweep.obligation_Haeupler2019Optimal_segment_4`, removed) | as above |
| `obligation_lb_Haeupler2019Optimal_segment_1` | PROVED — 11 Nov 2026 | `HaeuplerLower.obligation_lb_Haeupler2019Optimal_segment_1` (`Survey/Patrolling/HaeuplerLower.lean`), exactly as generated, for every `(L, k, v)`: [Haeupler2019Optimal] Theorem 2.1 (`patrol_pure`: `L ≤ I·Σᵢ vᵢV/(vᵢ+V)` for any schedule of idle time `I`), by the right-border argument with a `Below` predicate and a single clamped time choice instead of the source's three cases; attained at the instance itself. Non-vacuity: the partition strategy (`SegmentPartition.part_solves`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Earlier: STATED ONLY — 11 Nov 2026 (G-P2): new row, `RNeedsAt` for each `(L, k, v)`: idle time `≥ L / Σ_{i<k} v_i/(1 + v_i/v_max)` | — | [Haeupler2019Optimal, Theorem 2.1]; the proof (space-time coverage with the fastest robot's turns) is not formalised. Non-vacuity is available: the partition solves every segment it admits (`SegmentPartition.part_solves`) |
| `obligation_optimal_time_segment` | PROVED — 11 Nov 2026 | `HaeuplerLower.obligation_optimal_time_segment` (`Survey/Patrolling/HaeuplerLower.lean`), exactly as generated, for every `(L, k, v)`: [Haeupler2019Optimal] Theorem 2.1 (`patrol_pure`: `L ≤ I·Σᵢ vᵢV/(vᵢ+V)` for any schedule of idle time `I`), by the right-border argument with a `Below` predicate and a single clamped time choice instead of the source's three cases; attained at the instance itself. Non-vacuity: the partition strategy (`SegmentPartition.part_solves`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Earlier: STATED ONLY — 11 Nov 2026 (G-P2): new row, the lower half of the survey's tightness (the same `RNeedsAt` as the row above); the upper half (`→ 2 × partition`, [Haeupler2019Optimal, Theorem 2.3], `for large k`) is not stated | — | as above |
| `obligation_Czyzowicz2017Patrolmen_graph_faulty_0` | PROVED (`GraphFaultyUpper.obligation_Czyzowicz2017Patrolmen_graph_faulty_0`) — hub task 7356, accepted 27 Dec 2026 (user session, 27 Dec 2026: finish more tasks on pipeline). Earlier: STATED ONLY — 2 Dec 2026 (hub task 102): restated over the metric model, [Czyzowicz2017Patrolmen] Theorem 3 upper half (p.933): for every team `k ≥ 2`, `RClaimAt` on `2 ≤ k ∧ f + 1 ≤ k` within `(f+1)·CPT(G)/k`, pinned `Q := MetricGraph.metricQuantities` at `model_graph_faulty` (`_at_model`). The fault budget `f` is a parameter of the instance (`Instance.f`, `f + 1 ≤ k`), not the survey's `f = 1`, as in Theorem 3 (every `f ≤ k − 1`); `2 ≤ k` is Theorem 3's own hypothesis ("k ≥ 2 robots", p.933; the paper states nothing for `k = 1`), so the restriction does not narrow the claim (coordinator 2b, 2 Dec 2026). Earlier: STATED ONLY — 11 Nov 2026, `Claim finite` over the fault-blind composed model (false for a model-shape reason; not booked) | — | `MetricGraph.tourStrategy` (task 57) is the intended witness; the weak `Claim finite` is not booked |
| `obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0` | PROVED (`GraphFaultyLower.obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0`) — hub task 7357, accepted 27 Dec 2026 (user session, 27 Dec 2026: finish more tasks on pipeline). Earlier: STATED ONLY — 2 Dec 2026 (hub task 102): new row, Theorem 3 lower half via Lemma 1 (p.932): `RNeedsAt` (`p = id`) on `2 ≤ k ∧ f + 1 ≤ k`, `(f+1)·|E|/k`, pinned at `Q := MetricGraph.metricQuantities` | — | Lemma 1 (every point needs `f+1` visitors per window) is not formalised |
| `obligation_optimal_time_graph_faulty` | PROVED (`GraphFaultyOptimal.obligation_optimal_time_graph_faulty`) — hub task 7362, accepted 27 Dec 2026 (user session, 27 Dec 2026: finish more tasks on pipeline). Earlier: STATED ONLY — 2 Dec 2026 (hub task 102): new row, Theorem 3 (both halves) ∧ Corollary 1 (p.934, Eulerian: `(f+1)|E|/k`), pinned at `Q := MetricGraph.metricQuantities`. The survey's `CPT(G)/|E| ≤ 2` is report-only (task 57 E4 (iv)); Theorem 4 (NP-hardness) report-only | — | as above |

**11 Nov 2026 (fix queue, G-P1/G-P2).** The patrolling models are assembled by
`assemblePatrol` (`Assemble/Search.lean`): the algorithm chooses each robot's start on the fence
(`PatrolAdmissible`, `alg.γ w r i 0 ∈ w.fence`, [Czyzowicz2011Patrolling, Defs 1–2]); the other
search families keep `assemble` and `Admissible` unchanged. The one-robot solvers of `Circle.lean`
and `SegmentSweep.lean` carry over through `Admissible.patrol`; every row above stays proved, with
the same theorem names, except the two rows that G-P2 restated (now plain **PROVED**). The
hand-written `Survey/Patrolling.lean` theorem for the old segment row is kept as
`obligation_Czyzowicz2011Patrolling_segment_0_weakened` (its model has one team and cannot state
the new row). Counts of the generated rows of the family: **3 PROVED** (circle `lb`, circle `0`,
segment `0`), **9 PROVED (WEAKENED)**, **3 STATED ONLY** (segment `lb_1`, segment optimality,
graph-faulty `0`), the open questions VACUOUS. **23 Nov 2026 (audit #304):** the four segment rows
`_1`-`_4` leave PROVED (WEAKENED): `_1` STATED ONLY (restated), `_2`-`_4` NOT STATED, and
`open_segment_patrolling_0` NOT STATED; so PROVED (WEAKENED) drops from 9 to 5 (the circle rows).

Not generated rows, proved as separate theorems (not booked):

* `CircleLower.lb_circle_two_way` — the same `L / Σ v_i` bound on `model_circle_two_way`
  (Proposition 2 holds in either direction; the generator emits no `lb` row for the variant).
* `CircleCyclic.cyclic_equal_speeds_optimal` — [Czyzowicz2011Patrolling, Thm 2 and Prop. 2],
  equal speeds, **both halves**, on trajectories: `k` robots of speed `v`, equally spaced and
  moving one way, have idle time `L/(kv)` (`cyclicK_idle`), and no `k` robots of speed `v`
  do better. (The upper half is now the row `circle_0` on `model_circle`.)
* `CircleCyclic.startup_lower`, `CircleCyclic.startup_gap_equal_speeds` — the diagnostic that
  motivated G-P1, now stated for strategies with the common start (`Admissible axes_circle`):
  such a strategy has idle time `≥ L/(π·v_i)` for some robot `i`, so with `k ≥ 4` robots of one
  speed it is **strictly above** `L/Σ v_i`.

### Generator fixes (status 11 Nov 2026: G-P1 and G-P2 **done** by the fix-queue lane; G-P3 open)

* G-P1 done: `PatrolAdmissible` / `assemblePatrol` in `Assemble/Search.lean`, emitted for the
  family by `generate_models.py` (`"model": "assemblePatrol"`); regenerated `Models.lean` differs
  only in the four `assemble` → `assemblePatrol` lines.
* G-P2 done: reviewed entries `("patrolling", "circle")` (result 0: Theorem 2 on equal speeds,
  `team_always`, `domain_lean`) and `("patrolling", "segment")` (result 0: Proposition 1;
  lower 1: Haeupler Theorem 2.1 with `H = Σ v_i/(1 + v_i/v_max)`; results 1–4 and lower 0 listed
  in `not_stated` with reasons) in `REAL_PARAM_VARIANTS`; two new reviewed-entry options in
  `real_param_bound` (`team_always`: quantify the team although the formula does not name it;
  `domain_lean`: a reviewed Lean domain with its reason). The two-way circle has no lower-bound
  record in the survey (Prop. 2 appears there only in the open question), so none is emitted;
  the circle's optimality record is `near`, not `tight`, so none is emitted there either.
* G-P3 open (not small): see below.

Original requests, for the record:

* **G-P1 (start positions).** `Admissible` asks `γ w r i 0 = w.start` for every robot. In
  [Czyzowicz2011Patrolling, Defs 1–2] (and [Kawamura2015Fence], [Dumitrescu2014Fence]) a
  traversal algorithm chooses its trajectories, starting positions included, and the idle
  time quantifies every window `[K, K+T]`, `K ≥ 0`. Fix: for the family `patrolling`, replace
  the start conjunct by `alg.γ w r i 0 ∈ w.fence` (e.g. `startOk family w p := match family
  with | .patrolling => p ∈ w.fence | _ => p = w.start`). Without it the cyclic idle time
  `L/(kv)` and the partition idle time `2L/Σ v_i` are not attainable for `k ≥ 4`
  (`startup_gap_equal_speeds`). The lower-bound row is unaffected (its proof never reads
  the start), and the one-robot solvers still satisfy the relaxed condition.
* **G-P2 (the upper bounds are not generated).** After G-P1, emit, on `model_circle`,
  `∀ k ≥ 1, RClaimAt M (Bound.exact k) Bound.finite Bound.finite
  (fun w => ∀ i < M.team w, M.realParam (.speedOf i) w = M.realParam (.speedOf 0) w)
  (fun w => M.realParam .fenceLength w / ∑ i ∈ range (M.team w), M.realParam (.speedOf i) w)`
  ([Czyzowicz2011Patrolling, Thm 2] with equal speeds; with the `lb` row this is the
  optimality row, both halves), and on `model_segment` the partition bound
  `∀ k ≥ 1, RClaimAt M (Bound.exact k) Bound.finite Bound.finite (fun _ => True)
  (fun w => 2 * L / ∑ i ∈ range (M.team w), v_i)` ([Czyzowicz2011Patrolling, Prop. 1]).
  The `lb` row for `circle_two_way` (and the segment, `L / Σ v_i`, Prop. 2 "for any
  environment") can be emitted as well; the circle two-way proof exists
  (`lb_circle_two_way`). Once G-P1 lands, the circle equal-speed `RClaimAt` is
  `cyclicK_idle` plus the admissibility boilerplate of `Circle.lean`.
* **G-P3 (graph-faulty), CLOSED — 2 Dec 2026 (hub task 102, ruling of 2 Dec 2026).** The variant is
  routed by `generate_models.VARIANT_MODELS` to `Assemble/Patrolling/MetricGraph.lean`
  (`model_graph_faulty_metric`, task 57): finite connected simple graphs with positive edge lengths,
  `f + 1` distinct visitors in every window ([Czyzowicz2017Patrolmen] §1.1 p.927), `|E|`, `CPT(G)` and
  the Eulerian class in `MetricGraph.metricQuantities`; the rows are emitted by
  `formalize.METRIC_PATROL_ROWS` with `(Q : MetricPatrolQuantities M)` and pinned by `ROW_BINDINGS`.
  Scope: simple graphs only (no loops or parallel edges). Report-only: Theorem 4 (NP-hardness) and the
  survey's `CPT(G)/|E| ≤ 2`. The shared search assembler and the Framework were not changed.
* **G-P3 (graph-faulty), as of 11 Nov 2026 (superseded).** Precise scope: (1) a metric-graph domain
  in `Assemble/Search.lean` (vertices in the plane, edges as segments with lengths, the fence
  the union of the edges, connectedness), with `DomainOk .graph` requiring it; (2) two real
  parameters `cpt` (the length of a shortest closed walk covering every edge) and `edgeLength`
  (`|E|`) in `RealParam` and `searchParam`, which needs `RealParam` (Framework) and the
  instance to carry them; (3) the crash semantics of [Czyzowicz2017Patrolmen] (`f + 1` distinct
  robots in every window; the current `GraphPatrols` lives only in the hand-written model);
  (4) reviewed-table entries for result 0 (`(f+1)·CPT(G)/k`) and lower 0 (`(f+1)|E|/k`, its
  preconditions `k ≥ 2`, `f ≤ k-1`). Each touches the shared search assembler and the
  Framework, so it is not done in this lane.
* **G-P3 (graph-faulty), as first written.** `DomainOk .graph` is any point set and `fenceBound` reads only
  `(len, team, speeds)`, so `obligation_Czyzowicz2017Patrolmen_graph_faulty_0` is false for a
  model-shape reason. Needs connected metric graphs with edge lengths (and `CPT(G)`, `|E|` as
  real parameters).

## Audit against the sources — 23 Nov 2026 (hub task 304, segment)

Audit hub task 304 (19-23 Nov 2026): model FAITHFUL (MODEL_NOTES). R0 [Czyzowicz2011Patrolling] Prop. 1, 2L/Σv, PROVED (SegmentPartition); Thm 1 (k = 2) is R1. R1 [Kawamura2015Fence] Thms 3-4, partition optimal for k = 2, 3: restated RNeedsAt (team ∈ {2,3}, 2L/Σv), STATED ONLY. R2 [Dumitrescu2014Fence] Thm 3, R3 [Kawamura2020Simple] 4/3, R4 [Haeupler2019Optimal] Thm 2.3: NOT STATED (construction speeds not transcribed). LB [Kawamura2015Fence] Thm 1 (k = 6): no declaration (possible proof task). LB [Haeupler2019Optimal] Thm 2.1 and the lower half of the optimality: PROVED (HaeuplerLower); the strict '< 2 × partition' and Lemma 2.2 NOT STATED. Open question (complexity of optimal schedules): NOT STATED, source not located.
