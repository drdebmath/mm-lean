# Cheap rows: triage and proofs (11 Nov 2026)

Lane: find and prove the cheapest unproved rows across all families except `dispersion`,
`gathering`, `exploration-recolourable` and `map-construction`.

## 0. Status

* **Round 2 (11 Nov 2026, §7): 7 more rows PROVED**, as generated, in the generated models —
  evacuation `lb_Bampas2019Speeds_line_f2f_0`, `lb_Chrobak2015GroupSearch_line_f2f_1`,
  `optimal_time_line_f2f` (`EvacuationRows/LineF2FLower.lean`, a finite form of [Bampas2019Speeds]
  Lemma 3.3 through the face-to-face cone lemma); moving-target-search
  `lb_Coleman2022Line_line_one_toward_speed_0`, `optimal_time_line_one_toward_speed`,
  `lb_Coleman2022Line_line_one_toward_none_0`, `optimal_time_line_one_toward_none`
  (`MovingTargetSearch/TowardSpeedLower.lean`, [Coleman2022Line] Theorem 9 without `lim inf`).
  Defect queue items 12a and 16 added.

Round 1:

* **Booked:** 2 rows, both PROVED (WEAKENED) — `dynamic-exploration`
  `obligation_Mandal2023Live_ring_1`, `obligation_Das2022Landmark_ring_2`.
* **Not booked, defect found:** 6 `moving-target-search` rows (three lower bounds `1 + 1/u`,
  three optimality rows) are true **for a degenerate reason** as restated today; checked in Lean,
  queued as item 12.
* **Defects queued** (`proof/defect-queue-2026-11-11.md`, items 12–15): the moving-target
  degeneracy; the missing setting of the two dynamic-ring rows; a correction to item 11
  (broadcast: "small cases" cannot work, the 3-ring is solved by two agents); two open questions
  answered by the shape.
* **Finding of the sweep:** among the 545 STATED ONLY rows of the families in scope, no row is
  identical to, or weaker than, a proved row of the same model except the two booked above
  and the ones already recorded as degenerate or false by the shape.  No optimality row has both
  halves proved.  The cheap rows were already harvested by the earlier lanes; what remains needs
  an algorithm, a lower-bound construction, or a model change.

## 1. Method

1. Rows and classes as `site/build_progress.family_rows` reads them (the last status of each row
   in `verify/survey/<family>*.md`); statements from `Formalization/Claims.lean`.  Script in the
   session scratchpad (`rows.py`, `pairs.py`, `status.py`, `lbs.py`, `vac.py`; not kept).
2. For each STATED ONLY row (545 in scope: 527 `obligation_*` of which 115 lower bounds and
   121 optimality rows, and 18 real `open_*` rows; the `True` placeholders are VACUOUS and not
   counted), list the rows of the **same variant** (same `assumptions_*`) that are PROVED or
   restricted, and compare the statements (269 rows have a sibling that is PROVED, restricted
   or VACUOUS; 74 rows in 15 families have a PROVED or restricted one).
3. For each candidate, read the tracker's status and reason, then the model.
4. Also checked: VACUOUS rows with a real statement whose model now has a solver (4 rows; none
   upgradable: `optimal_agents_static` excludes the small teams by the family, the other three
   have no solver), and restricted rows whose qualifier might be lifted by a small lemma (58
   rows; none cheap — they lack a time bound the generator dropped, or need a general team).

## 2. Ranked candidates (cheapest first)

| rank | family | row(s) | material in the library | verdict |
|---|---|---|---|---|
| 1 | dynamic-exploration | `Mandal2023Live_ring_1`, `Das2022Landmark_ring_2` (`Claim M (≤ 3) finite finite finite`) | `RingCoverageRows.DiLuna2020Dynamic_ring_0` (`Claim M (≤ 2) … (≤ 3N − 6)`), same `model_ring` | **PROVED (WEAKENED)**: the model gives the bound `N`, which the sources do not assume (§3) |
| 2 | moving-target-search | `lb_*_toward_none_0` ×3, `optimal_time_*_toward_none` ×3 | upper halves proved (`toward_none_upper`) | **degenerate as restated** (§4); not booked; defect 12 |
| 3 | exploration-luminous | `open_ring_fsync_stop_exploration_luminous_0` | `Ooshita2022Ring_ring_fsync_stop_0` | the generated `Question` is the negation of a proved row: shape; defect 15 |
| 4 | oblivious-exploration | `open_ring_oblivious_exploration_0` | `lb_Lamani2010Ring_ring_1` (`QuestionOn True` = `Question`) | answered on the 12-ring, the question is about odd `n`: shape; defect 15 |
| 5 | broadcast-agents | `lb_Das2026Broadcast_dynamic_ring_0` (restricted: SUB-FAMILY `n ≥ 5`) | `ring_below_three`, `ring_lower_n_ge_five` | queue item 11's "small cases" fix is impossible (two agents solve the 3-ring); the fix is the instance class `5 ≤ size`; defect 14 |
| 6 | exploration-luminous | `optimal_colours_torus_fsync_perpetual_chirality` (`ColourComplexityIs M 2`) | c112 (upper), `lb_…_chirality_1` (three one-colour robots fail) | the lower half quantifies over **every** team; only the team three is proved; already recorded; not cheap |
| 7 | exploration-luminous | grid `chirality_phi2` rows (6) | `GridStopOneRobot`, `GridTwoChiralityRows`, φ = 2 transfer | the variant is assembled on the generic `GraphRobots` assembler, not `LuminousGridVariants`; the transfers do not apply; needs a solver in that model first |
| 8 | evacuation | `lb_Bampas2019Speeds_line_f2f_0`, `lb_Chrobak2015GroupSearch_line_f2f_1`, `optimal_time_line_f2f` (`RNeeds 9`) | upper `9` proved | the face-to-face lower bound needs [Bampas2019Speeds] Thm 3.11 (two robots: first discovery is cheap, evacuation is not); hard |
| 9 | evacuation | `Pattanayak2018TwoExits_two_exits_f2f_0`, `optimal_time_two_exits_f2f` | lower `1 + π/2` proved | needs the algorithm, and the model admits every separation (tracker: not expected for small `d`) |
| 10 | black-hole-search | `Flocchini2012PingPong_tokens_map_0` = `optimal_time_tokens_map` (identical statements) | agents optimality proved | needs an `O(n log n)` token algorithm with a map |
| 11 | uniform-deployment-graphs | `Shibata2022Almost_dynamic_ring_almost_1{,_moves}` | `_0` proved (`O(n log k)`) | `_1` is stated over a **different** model (`…_knows_k`), so `_0` does not imply it |
| 12 | exploration | `lb_Diks2004Tree_trees_stop_0` (`Ω(log log log n)`, degree 3) | solver in the class (`trees_stop_degree_three_solver`) | needs Diks's construction (two trees from the robot's behaviour on long paths); not cheap |
| 13 | patrolling | `lb_Haeupler2019Optimal_segment_1`, `optimal_time_segment` | partition solver | the space–time coverage bound of Theorem 2.1; not cheap |
| 14 | mutual-visibility, uniform-circle-formation | constant time lower bounds (`lb_Sharma2021Constant_lights_async_time_1`, `lb_Feletti2024Optimal_opaque_lights_0`) | — | easy argument (a start not yet in the goal), but no solver of every team in the model: would be `…_vacuous` only; not done |
| 15 | leader-election-plane | `lb_Dieudonne2013Geoleader_disoriented_0` (`QuestionOn (team = 2)`) | — | no model of the variant yet (tracker: PENDING model) |
| — | the rest (≈ 500 rows) | | | need the source's algorithm or lower-bound construction, or a model that does not exist (NO MODEL, no coins, no pebbles, no whiteboards); see each tracker's reason |

## 3. Booked: the two three-agent dynamic-ring rows

File `MobilityMatters/Survey/DynamicExploration/ThreeAgentRows.lean`.

* `claim_three_of_two`: `Claim M (≤ 2) finite finite t → Claim M (≤ 3) finite finite finite`.
* `Mandal2023Live_ring_1`, `Das2022Landmark_ring_2`: the generated rows over `model_ring`, from
  `RingCoverageRows.DiLuna2020Dynamic_ring_0` (two agents, known bound `N = n + 3 + boundSlack`,
  every start, orientation, deletion schedule and arbitration).

Booked **PROVED (WEAKENED)**: the witness reads `N`, which [Mandal2023Live] and
[Das2022Landmark] do not give their agents (they have identifiers instead, which the model does
not give).  So the proof is in a model with more capability than the sources.  Defect 13 asks for
the sources' setting.  Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## 4. Not booked: the `toward`/`none` lower bounds are degenerate as restated

File `MobilityMatters/Survey/MovingTargetSearch/TowardNoneDegenerate.lean`.

* `optTime_le_of_captured`: on the line, a target moving toward the origin is never captured
  before `d/(1+u)` (robot `0` starts at the origin with unit speed; `|d − ut| ≤ t`).
* `one_le_cost`: so every claimed ratio of a solving strategy is at least `1`.
* `degenerate_lb`: for every strategy and `ε > 0`, the instance `d = 1`, `u = 1/ε` has
  `1 + 1/u − ε = 1 ≤ cost`.  This is the restated row, for every line variant with direction
  `toward`.
* `lb_*_toward_none_0_degenerate` (3) and `optimal_time_*_toward_none_degenerate` (3): the six
  rows as generated, the optimality rows with the proved upper halves
  (`Rows.obligation_*_toward_none_0`).

These are evidence for the defect, not results: the statement holds for the zigzag of
`toward_none_lb_false` as well, so it does not say that waiting is optimal.  Fix (item 12):
choose the speed before the slack, `∃ u₀ > 0, ∀ ε > 0, ∃ w, u w = u₀ ∧ 1 + 1/u₀ − ε ≤ cost`.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## 5. Files, imports, builds

New files (mine):

* `MobilityMatters/Survey/DynamicExploration/ThreeAgentRows.lean`
* `MobilityMatters/Survey/MovingTargetSearch/TowardNoneDegenerate.lean`
* this report

Imports to add to `MobilityMatters.lean` (not edited, by instruction):

```
import MobilityMatters.Survey.DynamicExploration.ThreeAgentRows
import MobilityMatters.Survey.MovingTargetSearch.TowardNoneDegenerate
```

Builds (`LEAN_NUM_THREADS=2`):

```
lake build MobilityMatters.Survey.DynamicExploration.ThreeAgentRows            # exit 0
lake build MobilityMatters.Survey.MovingTargetSearch.TowardNoneDegenerate     # exit 0
lake build MobilityMatters.Survey.MovingTargetSearch.TowardNoneDegenerate \
  MobilityMatters.Survey.DynamicExploration.ThreeAgentRows                     # exit 0 (final, 9082 jobs)
```

No `sorry`, no `native_decide`; `#print axioms` on every row theorem: `propext`,
`Classical.choice`, `Quot.sound`.  No warning in the two new files.

Trackers changed (my rows only): `verify/survey/dynamic-exploration.md` (the two rows, status
table), `verify/survey/moving-target-search.md` (rows 56, 57, 65, 66, 69, 70: note added, still
STATED ONLY).

## 6. What remains

* The six moving-target rows, once restated (item 12), need [Coleman2022Line] Theorem 18 in the
  `MovingTarget` engine (the first-departure adversary); the causality condition `CommOk` gives
  the common trajectory before the first meeting, which is the start of that proof.
* The two dynamic-ring rows need a model with identifiers and no bound (item 13), then the
  three-agent algorithms.
* The constant time lower bounds (rank 14) are easy once a solver of every team exists in their
  models.

## 7. Round 2 (11 Nov 2026): the real-work items, in ranked order

### 7.1 Rank 8 — face-to-face line evacuation, lower bound `9` (3 rows)

Rows: `evacuation` `obligation_lb_Bampas2019Speeds_line_f2f_0`,
`obligation_lb_Chrobak2015GroupSearch_line_f2f_1` (both `RNeeds M 9`), and
`obligation_optimal_time_line_f2f` (`RClaim … (exact 9) ∧ RNeeds M 9`), over `model_line_f2f`
(any team, exits `|x| ≥ 1`, the claimed ratio `T` is the real cost, the deadline of an exit `x`
is `T·|x|`; every robot must reach the exit by it).

**Source.**  [Bampas2019Speeds] §3.2, Lemma 3.3 and Corollary 3.4 (any number of unit-speed
robots communicating by meeting: `τ ≥ (1+3w)/(w−w²) ≥ 9`, `w` the progress speed).  The
argument of [Chrobak2015GroupSearch] Thm 3 / Cor 1 treats only `tan α ≠ 1/3`; Bampas et al.
close it.  Their proof uses `lim sup`s (progress speed, `τ`); the model fixes one ratio `T`
for all exits `|x| ≥ 1`, so a finite version suffices.

**Lemma plan** (file `Survey/EvacuationRows/LineF2FLower.lean`).

1. *Iteration* (pure reals).  For `8 < c < 9` and `δ = (9−c)/36`:
   `(θ+δ)(c−2−cθ) ≤ 1+θ` for `θ ≥ 0` (`key_ineq`; completing the square,
   `−(c−3)² + 4c − 4cδ(c−2) = (9−c)(11c−c²−9)/9 > 0`).  If a relation `R h d` ("some robot is
   at distance `d` at time `h`") satisfies `d ≤ h` and the *step* below, then starting from
   any robot at the time `H = (c−1)^{N+1}`, after `n` steps a robot is at distance
   `≥ nδ·h` at a time `h ≥ (c−1)^{N+1−n}`; with `Nδ > 1` this contradicts `d ≤ h`
   (`iterate_false`).
2. *Step* (Bampas Lemma 3.3, one instance of it).  Reference run `a`: exit at `X > H`, so
   nothing is found before `H`.  If robot `i` is at `p`, `|p| = d`, at time `s ≤ H` in run `a`,
   put the exit `q` on the other side at distance `m = (s+d)/(c−1) ≥ 1` (run `b`).  Its
   deadline is `T·m < c·m = s + d + m`.  By the cone lemma (`Cone.agree_or_cone`) either robot
   `i` moves as in run `a` up to `s` — then it cannot reach `q` in time from `p` unless it was
   already at `q` at a time `≤ s − d − m` — or it diverged at `D ≤ s` inside the light cone of
   `q`'s first discovery `F_b`, which gives `F_b ≤ s − d − m`; the discoverer was at `q` at
   `F_b` in run `a` too (`Cone.agree_before`).  Either way a robot is at distance `m` at a time
   `≤ s − d − m` in run `a` (`step`).  The new ratio `m/h'` is at least
   `(1+θ)/(c−2−cθ) ≥ θ + δ` (`θ = d/s`), which is `key_ineq`.
3. *First discovery is attained* (closed hitting set of finitely many unit-speed
   trajectories), needed for `F_b`.
4. *Glue*: the instances `lineInst k x` (the standard line instance with hidden point and
   exit set `{(x,0)}`), their well-formedness and common shape, and the runs' facts from
   `Admissible` (start, speed, on the line, `CommOk .f2f` ⇒ `F2FCausal`), and `Solves` ⇒ every
   robot at `(x,0)` by `T·|x|`.  If `T < 9`, take `c = (max T 8 + 9)/2`: contradiction.  The
   cost is the constant `T` (`expect_const`), so `RNeeds 9` holds attained; optimality adds
   the declared-cost-9 solver of `Native.F2F` (non-vacuity: the same solver).

**Status (11 Nov 2026): PROVED, 3 rows** (`LEAN_NUM_THREADS=2 lake build
MobilityMatters.Survey.EvacuationRows.LineF2FLower`, exit 0; axioms `propext`,
`Classical.choice`, `Quot.sound`).
* `LineF2FLower.lb_Bampas2019Speeds_line_f2f_0`, `LineF2FLower.lb_Chrobak2015GroupSearch_line_f2f_1`
  (one proof, `lower_nine`, the attained `RNeeds 9`: every solver declares `T ≥ 9`,
  `nine_le_T`);
* `LineF2FLower.optimal_time_line_f2f` (upper half: `Native.F2F.solver 2`, declared cost `9`).
* Non-vacuity: `Native.F2F.nativeModelLineF2Fupper9` (every team `k ≥ 2`) in the same model.
* Lemma groups as planned: `key_ineq`, `iterate_false` (§1); `dist_on_line`, `contOn`,
  `first_hit` (§2); `LineRuns`, `coord_le`, `step`, `nine_le` (§3); `lineInst`, `runsOf`,
  `nine_le_T`, `lower_nine` (§4).  The model's goal asks every robot to reach the exit by
  `T·|x|` (not together, not to stay); the bound holds already for it.
* Tracker: `verify/survey/evacuation-line.md` rows 3–5.

### 7.2 Next by ratio: one robot, target toward the origin, speed known (2 rows)

Ranks 9–13 of §2 were re-assessed first: rank 9 (`two_exits_f2f` upper) is not expected to hold
for small separations (tracker row 70), rank 10 (black-hole tokens with a map) and rank 12
(Diks's trees) need whole algorithms or constructions, rank 13 (Haeupler's space–time
coverage) and the `line-sr` bound `3+2√2` ([Czyzowicz2021GroupEvacuation] Lemmas 26, 29: two
coupled `lim sup` rates) are larger than the item below, which reuses the method of §7.1.

Rows: `moving-target-search` `obligation_lb_Coleman2022Line_line_one_toward_speed_0`
(`RNeedsAt`, per speed `u`: `1 + 1/u` for `u ≥ 1/3`, `(3−u)²/(1+u)²` below) and
`obligation_optimal_time_line_one_toward_speed` (its upper half is the proved
`toward_speed_zigzag_upper`).

**Source.**  [Coleman2022Line] Theorem 9 (NoDistance/Toward): `β = lim inf t/|X(t)|`, a target
placed at the edge of the cone, `CR ≥ 1 + (1+β)²/((1+βv)(β−1))`, minimised over `β`.  The
`lim inf` is replaced by a backward iteration, as in §7.1.

**Lemma plan** (file `Survey/MovingTargetSearch/TowardSpeedLower.lean`).

1. *Step* (pure, one trajectory `x`, speed `v` known).  If every target `(σ, d)`,
   `1 ≤ d ≤ Dmax`, is met at `τ` with `(1+v)τ < ρd` (`σx(τ) + vτ = d`), and the robot is at
   `σx(s) = D` at time `s`, then the target on the other side at `d' = k(s+D)`,
   `k = 1/(ρ'−1)`, `ρ < ρ' < f(v)`, cannot be met after `s` (it would need
   `(1+v)τ ≥ s + D + d' = ρ'd'`), so it was met at `τ < s` at `D' = d' − vτ` on the other
   side, with `D + D' ≤ s − τ`.
2. *Gain*.  For `v < 1`, `D'/τ ≥ θ + δ` when `D ≥ θs`, because
   `Q(θ) = k(1+θ)² + θ² − (1−v)θ − v ≥ δ > 0` on `θ ≥ 0`: for `v ≥ 1/3` since `k > v` (that is
   `ρ' < 1 + 1/v`) makes every coefficient positive (`δ = k − v`); for `v < 1/3` since the
   discriminant `(1+v)² − 8k(1−v)` is negative exactly when `ρ' < (3−v)²/(1+v)²`
   (`δ = (8k(1−v) − (1+v)²)/(4(k+1))`).  For `v ≥ 1` the step itself is contradictory
   (`(v−1)τ ≥ d' + D − s` against `(1+v)τ < ρ'd'`).
3. *Iteration*: times shrink at most by `min(k/(1+v), 1)` per step (`τ ≥ d'/(1+v)`); after
   `N > 1/δ` steps the ratio exceeds `1`.
4. *Glue* (as `AlpernLower.away_lower_alpern`): a reference target far away, `first_meeting`
   gives the common trajectory; the instances `(side, d)` at the speed `u` of `w₀`.

**Status (11 Nov 2026): PROVED, 2 rows** (`LEAN_NUM_THREADS=2 lake build
MobilityMatters.Survey.MovingTargetSearch.TowardSpeedLower`, exit 0, no warning in the file;
axioms `propext`, `Classical.choice`, `Quot.sound`).
* `TowardSpeedLower.obligation_lb_Coleman2022Line_line_one_toward_speed_0`,
  `TowardSpeedLower.obligation_optimal_time_line_one_toward_speed` (upper half
  `Rows.obligation_Coleman2022Line_line_one_toward_speed_0`).
* Lemma groups as planned: constants and `toward_Q_ge`, `kk_gt_v`, `disc_neg` (§1); `toward_pure`
  (step, `v ≥ 1` contradiction, invariant, §2); `toward_speed_lower` (glue, §3).
* `toward_speed_lower` is stated for every one-robot toward variant in which the robot does not
  know the distance; it also covers `line-one-toward-none` per speed (all instances look the same
  there).  Once item 12 of the defect queue is applied (`∃ u₀` before `∀ ε`), the restated
  `lb_Coleman2022Line_line_one_toward_none_0` follows from it with any `u₀ ≥ 1/3` (where the
  bound is `1 + 1/u₀`); the two-robot `toward_none` rows need the two-robot step.
* Tracker: `verify/survey/moving-target-search.md` rows 51–52.
* Added: `TowardSpeedLower.toward_none_one_fixed`, the corrected reading of the one-robot
  `toward_none` lower bound (defect queue item 12a); not booked (the current row is the degenerate
  one).

### 7.3 Rank 9 re-examined: `two-exits-f2f` upper `1 + π/2` (2 rows) — not proved, source question

The arXiv version of [Pattanayak2018TwoExits] (Theorem 4) has face-to-face lower bounds that exceed
`1 + π/2` for separations `d ≤ 2π/3` (`1 + √3`, `3`), while the generated row asks for `1 + π/2` at
every separation the model admits.  The survey's bounds come from the full version, supplied by the
catalogue owner.  Recorded as defect queue item 16 with the question; no Lean.

### 7.4 Remaining ranked items (not started, with estimates)

* `line-sr` lower bound `3 + 2√2` (evacuation 2 rows; also `moving-target-search`
  `lb_Czyzowicz2021GroupEvacuation_line_two_sr_away_speed_0`): [Czyzowicz2021GroupEvacuation]
  Theorem 14 uses two `lim sup` rates (sender and receiver) and Lemmas 26 and 29 of the appendix;
  a finite version needs a two-dimensional iteration (sender far: f2f-type step; receiver far:
  only "found by the sender by `s`").  Estimate 600–900 lines.
* Haeupler Theorem 2.1 (patrolling 2 rows): the right-border space–time argument with Claim 4.1.
  Estimate 600+ lines; needs the model's `Idle` and the fence geometry.
* Black-hole tokens with a map (2 identical rows), Diks's trees (1 row): whole algorithm or
  construction; estimates 1000+ lines each.
* The two-robot `toward_none` rows (after item 12): a two-robot version of `toward_pure` through
  the face-to-face/sender cones; estimate 300–400 lines.

* `Czyzowicz2015Wireless_triangle_two_wireless_0`, `Georgiou2026Triangle_triangle_two_wireless_1`,
  `Czyzowicz2015Wireless_triangle_boundary_many_wireless_0` (start-offset bound `x + 3/2`):
  **claimed by iiti lane** (11 Nov 2026) — done: PROVED (`EvacuationRows.TriangleBoundarySplit`).
* `Czyzowicz2015Wireless_square_boundary_two_wireless_0` (`1 + x + √(1+(1−2x)²)`):
  **claimed by iiti lane** (11 Nov 2026) — done: PROVED (`EvacuationRows.SquareBoundarySplit`).
* `Czyzowicz2021Byzantine_line_byzantine_0` (`9` for every team `n ≥ 3`, `team_always`):
  **claimed by iiti lane** (11 Nov 2026) — done: PROVED (`LinearSearch.Proofs.teamStrategy`).
* `lb_Czyzowicz2015Wireless_triangle_boundary_many_wireless_0`, `optimal_time_triangle_boundary_many_wireless`,
  `lb_Georgiou2026Triangle_triangle_two_wireless_0` (new, reviewed restatement),
  `optimal_time_triangle_two_wireless`: **claimed by iiti lane** (11 Nov 2026) — done: PROVED
  (`EvacuationRows.TriangleBoundarySplit.lower_startBound`).
* `lb_Czyzowicz2015Wireless_square_boundary_two_wireless_0`, `optimal_time_square_boundary_two_wireless`:
  examined (the source's case analysis has a gap, `proof/linear-search-rows.md`); later taken
  by the iiti lane, see below.
* `Kao1996Randomized_line_randomized_0` (`4.5912`, the SmartCow strategy with a finite phase
  grid): **claimed by iiti lane** (11 Nov 2026) — done: PROVED (`LinearSearch.SmartCow`).
* `Kao1996Randomized_rays_randomized_0` (restated as an infimum, per number of rays):
  **claimed by iiti lane** (11 Nov 2026) — done: PROVED (`LinearSearch.SmartCowRays`).
* `lb_Czyzowicz2015Wireless_square_boundary_two_wireless_0`, `optimal_time_square_boundary_two_wireless`:
  **claimed by iiti lane** (11 Nov 2026, repair of the source's case analysis) — done: PROVED
  (`EvacuationRows.SquareBoundaryLower`).
* `lb_Kao1996Randomized_line_randomized_0`, `optimal_time_line_randomized`: **claimed by iiti lane**
  (11 Nov 2026) — done: PROVED (`LinearSearch.KaoLower`).
* `Czyzowicz2021NearMajority_line_crash_0` (`7.437`): examined by the iiti lane (11 Nov 2026), not
  started: scoped at 2–3 sessions (`proof/linear-search-rows.md`); free for either lane.

### 7.5 After the fix lane applied item 12 (commit `ee75c328`): 2 more rows PROVED

The restated `toward_none` rows now read the speed before `ε` — the form of
`toward_none_one_fixed`.  So, exactly as generated:
* `TowardSpeedLower.obligation_lb_Coleman2022Line_line_one_toward_none_0` (`u₀ = 1`);
* `TowardSpeedLower.obligation_optimal_time_line_one_toward_none` (upper half: the waiting robot,
  `Rows.obligation_Coleman2022Line_line_one_toward_none_0`).
Build of `TowardSpeedLower`, `TowardNoneDegenerate`, `LineF2FLower` together: exit 0, axioms
`propext`, `Classical.choice`, `Quot.sound`.  Tracker: `verify/survey/moving-target-search.md`
(rows of the 11 Nov table for `line-one-toward-none`).  The two-robot `toward_none` rows
(`f2f`, `sr`) remain STATED ONLY.

## 8. Round 3 (11 Nov 2026)

### 8.1 `line-sr`, the lower bound `3 + 2√2` (2 rows) — lemma plan

Rows: `evacuation` `obligation_lb_Czyzowicz2021GroupEvacuation_line_sr_0` (`RNeeds (3+2√2)`) and
`obligation_optimal_time_line_sr` (its upper half is the proved
`LineRows.Czyzowicz2021GroupEvacuation_line_sr_0`), over `model_line_sr` (two robots, the
strategy chooses the senders; a sender transmits instantly to a **non-sender** only, so with
zero or two senders the model is face-to-face, and with one it is the source's).

**Source.**  [Czyzowicz2021GroupEvacuation] Theorem 14: `CR ≥ 1 + max(A, B)` with
`A = (1+µS)(1+µR)/(µR(1−µS))` (Lemma 26: the sender far on one side forces the other side's
exit to be found earlier; found by the receiver) and `B = (1+µR)/µS` (Lemma 29: the receiver far
forces the other side's exit to be found by the sender), the other branches giving `≥ 9`;
`min max = 2 + 2√2`.  The `µ` are `lim sup`s; replaced by a two-type backward iteration.

**Does the f2f iteration generalise?**  Yes, with types.  Call a robot *F* when it learns only
face to face (it is a sender, or there is no sender) and *N* otherwise (the receiver of a
one-sender strategy; its partner is then *F*).  From a robot at distance `d` at time `s` of the
far-exit run, put the exit at `m = (s+d)/(c−1)` on the other side:
* *F* robot: as in §7.1 (cone of the discovery, now proved directly from the sender's channel):
  a robot (of either type) was at distance `m` at a time `≤ s − d − m`;
* *N* robot: if it moved as in the far run up to `s`, it was itself at the exit at a time
  `≤ s − d − m`; otherwise the exit was found by time `s` (any robot may tell it instantly), by
  itself (time `≤ s − d − m` again) or by its *F* partner (time `≤ s` only).
With `φ(θ) = (1+θ)/(c−2−cθ)` (ratio after a "`≤ s − d − m`" step) and `ψ(θ) = (1+θ)/(c−1)`
(after the "`≤ s`" step), the transitions are `F(a) → F/N(φ a)`, `N(b) → N(φ b)`,
`N(b) → F(ψ b)`.  Potential `P(F, a) = a`, `P(N, b) = ψ(b) − κ`: every transition raises it by a
fixed `δ* > 0` because
* `φ(θ) − θ ≥ 1/8` for `5 ≤ c ≤ 6` (as `key_ineq`),
* `ψ(φ(θ)) − θ ≥ δ₂ = −(c²−6c+1)/(4c(c−2)) > 0` — the fixed points of `ψ∘φ` solve
  `cθ² − (c−1)θ + 1 = 0`, whose discriminant `c² − 6c + 1` is negative **exactly when
  `c < 3 + 2√2`**,
* `N → F` gains `κ = δ₂/2` by construction.
`P ≤ 1` (ratios `≤ 1`), so after `N > (1+κ)/δ*` steps: contradiction.  Times shrink at most by
`c − 1` per step, as before.

**Lemma groups** (file `Survey/EvacuationRows/LineSRLower.lean`):
1. numeric: `phi_gain`, `psiphi_gain` (the two inequalities in linear form);
2. `SRRuns` (runs per exit; start, speed, line, solve; `weak` causality: a divergence needs a
   discovery by then in one of the runs; `fcausal` for *F* robots: the discoverer met it, in its
   own run; `partner`: the partner of an *N* robot is *F*); `first_hit`, `agree_before`,
   `f_cone` (the cone at the first divergence of an *F* robot, by a limit `ε → 0`);
3. `stepF`, `stepN` and the potential iteration `iterate_sr`; `ratio_ge` (`T ≥ 3+2√2`);
4. glue to `model_line_sr` (reuse `lineInst`, `CommOk .sr` ⇒ `weak`, `fcausal`), rows.
* Group 1 done (build exit 0): `phi_gain` (`(θ+1/8)(c−2−cθ) ≤ 1+θ`, `5 ≤ c ≤ 6`), `dl2`,
  `disc_neg`, `dl2_pos`, `psiphi_gain` (exact identity: `4c·(…) = (c−1)((2cθ−(c−1))² + 4c²δ₂θ)`),
  `gain_lemma` (the common linear step).
* Group 2 done (build exit 0): `SRRuns` (generic team `k`), `coord_le`, `agree_min` (runs agree up
  to the first discoveries, from `weak`), `f_cone` (the cone of an *F* robot at its first
  divergence, by a direct limit: the witness found the exit in its own run), `step` (the three
  outcomes above).  Next: the potential iteration, then the glue.
* Group 3 done: `ratio_ge` (the potential iteration; `θ`, `u`, `m` kept opaque, no `nlinarith`
  in the step), and the glue: `lineInst_wf_sr`, `runsOfSR` (*F* = no sender can transmit to it;
  `weak` from `CommOk.found`, `fcausal` from `CommOk .sr` — a sender-to-non-sender channel is
  excluded for an *F* robot; `partner` by `Fin 2`), `ratio_T`, `lower_sr`.
* **Status (11 Nov 2026): PROVED, 2 rows** — `LineSRLower.lb_Czyzowicz2021GroupEvacuation_line_sr_0`,
  `LineSRLower.optimal_time_line_sr` (upper half `LineRows.senderReceiverAlgo`, declared cost
  exactly `3 + 2√2`).  `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.EvacuationRows.LineSRLower`:
  exit 0, no warning in the file, axioms `propext`, `Classical.choice`, `Quot.sound`.  Built while
  another lane had uncommitted edits in `Claims.lean` (only `two_speeds`) and
  `LinearSearch.lean`; the `line_sr` statements are unchanged.  Trackers:
  `evacuation-line.md` rows 14–15, `evacuation-tracker.md` row 31.
* Also reaches: the moving-target row `lb_Czyzowicz2021GroupEvacuation_line_two_sr_away_speed_0`
  (`3 + 2√2` at `u = 0`) needs the same iteration in the `MovingTarget` engine (not done).

### 8.2 Patrolling, [Haeupler2019Optimal] Theorem 2.1 (2 rows) — lemma plan

Rows: `patrolling` `obligation_lb_Haeupler2019Optimal_segment_1` and `obligation_optimal_time_segment`
(the same `RNeedsAt`: idle time `≥ L / Σ_{i<k} vᵢ/(1 + vᵢ/V)`, `V = max vᵢ`).  The model's cost is
the strategy's `fenceBound(L, k, v)`, which depends only on the parameters, so the row is: every
strategy whose idle time is `I` on the segment of length `L` has `L ≤ I·Σᵢ vᵢV/(vᵢ+V)`.

**Source**: the right-border argument (Claim 4.1 and the three cases of Figure 2).  Simplified:
* *Below*`(A, t, x)`: every robot of `A` stays at `≤ x` during `[t−I, t]` (no maximum needed).
* *Speed*: `Below(A, t, x)` ⇒ `Below(A, t', x + V|t'−t|)`.
* *New robot*: if `Below(A, t, x)` and `x < L`, the point `y = min(x+η, L)` is visited during
  `[t−I, t]` (idle time) by a robot `a ∉ A` at some `τ`.
* *Clamp* (replaces the three cases): with `e = t − τ ∈ [0, I]` and
  `s = clamp(e, Iv/(v+V), IV/(v+V))`, the time `t' = τ + s` has `|t' − t| ≤ Iv/(v+V)` and every
  `τ' ∈ [t'−I, t']` is within `IV/(v+V)` of `τ`; so `Below(A ∪ {a}, t', y + I·vV/(v+V))`.
* *Induction* on `j ≤ k`: `Below(A, t, x)` with `x ≤ jη + Σ_{i∈A} I vᵢV/(vᵢ+V)`, `|A| = j` or
  `x ≥ L`, `t ∈ [K − jI, K + jI]`; at `j = k`, `A` is every robot and the point `L` is visited, so
  `L ≤ x`; `η → 0`.
* *Glue*: `assemblePatrol` of `axes_segment`: positions on `segmentPlane L` (first coordinate),
  `SpeedOk .distinct` (robot `i` has speed `≤ vᵢ`), `Solves` = `Idle … fenceBound`.
File: `Survey/Patrolling/HaeuplerLower.lean`.
* Group 1 done (build exit 0): `Below`, `patrol_pure` — [Haeupler2019Optimal] Theorem 2.1 for
  positions on a line, by the clamp (one case instead of three) and an induction over the robots
  added; ~200 lines.  Next: the glue to `model_segment`.
* Group 2 done: `coord_le_dist`, `idle_ge` (the model's `Solves` is the two-way movement and
  `Idle … fenceBound`; robots re-indexed by `Fin.cast` to the instance's team; `V = ⨆ vᵢ`), rows.
* **Status (11 Nov 2026): PROVED, 2 rows** — `HaeuplerLower.obligation_lb_Haeupler2019Optimal_segment_1`,
  `HaeuplerLower.obligation_optimal_time_segment` (the same proposition).
  `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.Patrolling.HaeuplerLower`: exit 0, no
  warning in the file, axioms `propext`, `Classical.choice`, `Quot.sound`.  Tracker:
  `verify/survey/patrolling.md` (11 Nov table).  The source's three cases of Figure 2 are replaced by
  the clamp `s = clamp(t − τ, Iv/(v+V), IV/(v+V))`, and the argmin of the right border by the
  `Below` predicate with a slack `η → 0`; the whole proof is ~300 lines.

## 9. Round 4 (11 Nov 2026): non-search families only

The `iiti` lane now owns evacuation, linear search, moving target and patrolling.  Re-ranking of
the remaining items of §2 for the other families, against the current trackers:

| item | rows | verdict |
|---|---|---|
| rendezvous `lb_Dessmark2006Deterministic_labelled_trees_0` (`Ω(n + log λ)` on trees) | 1 | **chosen**: the generated `NeedsOmegaTimeT` is a worst-case `Ω`; the `n` term is forced by the start distance on long paths (the source's "bottleneck: distance"), in the generated engine, and a same-model solver exists (`LabelBits.…_labelled_trees_0_finite_time`); ~300 lines |
| gathering-oblivious-graphs `lb_Navarra2025Oblivious_ring_rr_0` (`∀ k ≥ 3`) | 1 | impossibility is short (start: `k−1` robots on a node, one on its neighbour; three cases on the rule's answer at the two-node view: *toward* → an explicit round-robin order that alternates sides forever, *stay* → frozen, *away* → the last move before gathering would have to be *toward*); but `QuestionOnT.Met` needs, for every `k ≥ 3`, a rule that gathers some start under **every** round-robin order — the source's algorithm (Theorem V.1); without it the row is only VACUOUS.  Not started |
| exploration `lb_Diks2004Tree_trees_stop_0` | 1 | Diks's construction (or our own `Ω(log log n)` unfolding of `proof/trees-known-n.md` §4.3, free group of rank 3, axes, plugs): 1000+ lines |
| black-hole tokens (map) rows | 2–4 | need a token protocol in the engine |
| black-hole `emerging-ring-async`, `dynamic-*`, `byzantine-*` | — | no model (assembler) |
| exploration-luminous grid rows (generic engine), torus `ColourComplexityIs` | — | need a solver in the generic engine / an every-team colour bound |
| uniform deployment `Shibata2022Almost_*_1` | 2 | the source's Algorithms 3–6 |
| mutual visibility / uniform circle formation constant time bounds | — | vacuous without a solver of every team |

### 9.1 `rendezvous` `lb_Dessmark2006Deterministic_labelled_trees_0` — lemma plan

Statement: `NeedsOmegaTimeT model_labelled_trees (fun w => n + ⌊log₂ λ⌋ + 1)` over
`GraphAgentsArbitraryLabels.assemble axes_labelled_trees` (synchronous rounds, adversarial start
and startup delays, time from the later start, worst case over executions).
* *Path instance* `pairPath m`: the path port graph of `Dispersion.PathInstance` on `m + 2` nodes,
  two agents at the two ends, labels `1, 2` (`λ = 1`), admitted.
* *Motion*: in the engine an agent stays or follows a port; on the path every port moves by at most
  one node (`pnbr`), so `|pos(t+1) − pos t| ≤ 1`.
* *The synchronous execution* of any program (all agents active every round, empty whiteboards):
  admitted (`IsFSync`, `NoFaults`, boards `0`), delay `0`.
* *Bound*: if `t` is a uniform time bound, the agents meet at some `r ≤ t` in that execution, so
  `m + 1 ≤ 2r ≤ 2t`; hence `instanceTime ≥ (m+1)/2` and `n + ⌊log₂ λ⌋ + 1 = m + 3 ≤ 2·time + 2`.
* *Teams other than two*: a solver must solve every admitted instance, and an admitted instance of
  another team is not solved (the rendezvous task asks for two agents), so such an algorithm does
  not satisfy the hypothesis.
File: `Survey/Rendezvous/TreeDistanceLower.lean`.
* **Status (11 Nov 2026): PROVED, 1 row** — `TreeDistanceLower.lb_Dessmark2006Deterministic_labelled_trees_0`.
  Lemma groups: `pairPath`, `pairPath_ok`, `pairPath_minLabel` (instance); `pnbr_close`,
  `move_cases` (motion); `syncConf`, `syncExec`, `sync_close` (the synchronous run); the row (with
  `instanceTime_spec` of the engine).  `LEAN_NUM_THREADS=2 lake build
  MobilityMatters.Survey.Rendezvous.TreeDistanceLower`: exit 0, no warning in the file, axioms
  `propext`, `Classical.choice`, `Quot.sound`.  Tracker `verify/survey/rendezvous.md` row 24;
  defect queue item 17 (the generated `Ω` reading is met by the `n` term alone).

### 9.2 Stopped after §9.1 (11 Nov 2026)

The next items by ratio give no counted row at moderate cost: the Navarra round-robin
impossibility (`lb_Navarra2025Oblivious_ring_rr_0`) is short (plan in the §9 table), but its
non-vacuity witness `QuestionOnT.Met` needs, for every `k ≥ 3`, a rule that gathers some start
under every round-robin order; the last move before gathering is a lone robot joining `k − 1`
robots on an adjacent node, and whether that robot moves first depends on the adversary's order
unless the configuration was reached by its own move — which needs the source's Algorithm
GATHERRING (tasks T1–T5).  Without it the row could only be booked VACUOUS.  The ring row
`lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0` (`d·(⌊log₂ λ⌋+1)`) would follow from
the method of §9.1 only at `λ = 1`, where the bound degenerates to the trivial distance bound; not
booked (defect 17).  Diks's tree bound, the black-hole token protocols and the generic-engine grid
rows remain 1000+-line items.

## 10. Investments (11 Nov 2026)

Every remaining block of STATED ONLY rows in this lane's families (exploration on graphs and
trees, black hole search, uniform deployment, broadcast, decontamination, rendezvous,
gathering-oblivious-graphs, and the other non-search families outside dispersion, gathering,
recolourable exploration and map construction).  For each block: the one piece of work that
would unlock it, the rows it would move, an estimate in sessions (one session ≈ 600–900
checked Lean lines), and rows per session.  **E** marks the items that need an engine or
generator change; they are proposed in `proof/defect-queue-2026-11-11.md` (items 18–27) with
the same figure, and are not this lane's to do.  Counts are from the trackers of
11 Nov 2026 (`site/build_progress.family_rows`, last line wins).  `mutual-visibility` (35) and
`uniform-circle-formation` (19) are left out: the fix lane is regenerating them.

### 10.1 Ranking (rows per session, highest first)

| # | block (rows STATED ONLY) | the one piece of work | rows moved | sessions | rows/session | E? |
|---|---|---|---|---|---|---|
| 1 | treasure-hunt `finite`, `infinite-degrees`, `labelled`, `advice`, `pebbles` (6; the six results are **one proposition**, `Proofs.the_six_results_are_one_obligation`) | the model's programs have a fixed number of states, so the proposition (one uniform finite-state program finds the treasure in every finite graph) is false by Rollik/Fraigniaud traps; give the model programs with unbounded memory (or a program per `n`), then one DFS with unbounded memory | 6 (booked WEAKENED: the time bounds are unread) | 1 engine + 3 | 1.5 | **E** (item 18) |
| 2 | gathering-oblivious-graphs `ring-rr`, `ring-rr-distinct` (8) | the start class of Theorem III.2 in the generator (the `ClaimT` rows quantify over every start, the ungatherable ones included), then the source's GATHERRING (T1–T5) for every `k` under every round-robin order | 8 | 1 generator + 5 | 1.3 | **E** (item 19) |
| 3 | gathering-oblivious-graphs `complete-rr`, `complete-fsync-strong` (5) | the complete graph as a value of `network` (frames: the permutations fixing the robot's node) | 2–5 | 1 engine + 2 | 1.0 | **E** (item 20) |
| 4 | exploration-luminous `triangular-fsync-perpetual-chirality-phi2` (3: the result, the one-robot bound, the agent optimality) | **no engine change**: the one-robot impossibility (the adversary's rotations make the view of a robot whose `φ`-ball is complete frame-independent, so it can be sent back to the node it came from: it never reaches the nodes three hops from the border), and a two-robot sweep (the pair's axis and the common chirality give the pair a compass; up and down the columns, shift at the border) | 3 | 4 | 0.75 | — |
| 5 | rendezvous `anonymous` and `anonymous-trees`, `async-anonymous` (6) | exclusion of the symmetric starts the survey excludes (`proof/rendezvous` S11), then [Czyzowicz2012Forget] `O(log n)` memory | 6 | 1 engine + 7 | 0.75 | **E** (item 21) |
| 6 | exploration-luminous `ring-fsync-perpetual-crash` (4 + the open question) | a crash-tolerant algorithm for `f = 1`; **check first**: the model's start gives every robot the same initial light (`initLight`), and the 3-robot designated starts on a ring with `φ = 1` all contain two robots with identical views — whether the source's start is representable is a model question | 2–4 | 4–5 | 0.5–0.8 | model check |
| 7 | uniform-deployment-graphs `Shibata2022Almost_dynamic_ring_almost_1` (+ `_moves`) (2) | Theorem 5's algorithm (a minor agent that turns back); the source's proof is a sketch | 2 | 3 | 0.67 | — |
| 8 | leader-election-amoebots (17 not instantiated, 5 others) | instantiate the 17 obligations over the existing models (generator), then one source algorithm at a time | 17 statable; ~3 per source | 1 generator + 4 per source | 0.6 | **E** (item 22) |
| 9 | black-hole-search `tokens` (4) and `tokens-map` (2) | a port of the 3-token protocol of [Balamohan2016Tokens] (`Δ + 2` agents): its row, and the non-vacuity of `lb_…_tokens_0` | 2–3 | 5 | 0.5 | — |
| 10 | convergence (7: four results, three colour optimalities with a trivial lower half) | the centre-of-gravity convergence of [Cohen2005Gravitational] (ASYNC, unlimited visibility) | 2 | 4 | 0.5 | — |
| 11 | ring-deployment `oriented` (3) | the [Flocchini2008Deployment] protocol (oriented circle, `d` known, distinct starts) | 2 | 4 | 0.5 | — |
| 12 | gathering-oblivious-graphs `lb_Navarra2025Oblivious_ring_rr_0`, `…_distinct_0` without the generator change (2) | the short impossibility, plus `QuestionOnT.Met` for every `k ≥ 3` (a rule that gathers one start under every round-robin order, i.e. most of GATHERRING) | 2 | 5 | 0.4 | — |
| 13 | collaborative-exploration `Disser2020General_tree_n_agents_0` (1) | an `O(D²)` algorithm with `k = n` | 1 | 2.5 | 0.4 | — |
| 14 | exploration / BHS / dynamic-exploration with `1-interval` dynamics (exploration 11, BHS 7, dynamic-exploration 4) | the `1-interval` dynamics axis in `GraphAgents` (snapshots chosen by the adversary, connected in every round) | ~6 provable soon after | 2 engine + 12 | 0.4 | **E** (item 23) |
| 15 | exploration `pebbles`, `one-pebble`, `memoryless-pebbles`, `directed-pebble*` (8) | the markers axis (pebbles as a measure) | ~4 | 2 engine + 8 | 0.4 | **E** (item 24) |
| 16 | exploration `designer-labels`, `designer-ports` (10) | the advice axis (designer's labels and ports) | ~4 | 2 engine + 8 | 0.4 | **E** (item 25) |
| 17 | rendezvous `labelled-rings-simultaneous` lower bound + its optimality (2) | the behaviour-code argument of [Dessmark2006Deterministic] Theorem 3.1 in the engine | 2 | 4 | 0.5 | — |
| 18 | rendezvous `optimal_time_labelled_trees` (1) | the source's `O(n + log λ)` tree algorithm (the lower half is row 24) | 1 | 3 | 0.33 | — |
| 19 | exploration `lb_Diks2004Tree_trees_stop_0` (1) | Diks's construction, or our `Ω(log log n)` unfolding (`proof/trees-known-n.md` §4.3) | 1 | 4 | 0.25 | — |
| 20 | online-exploration (18, no model; constants truncated to `1`) | the models of the variants, and the constants | 18 statable | 3 engine + per source | 0.3 | **E** (item 26) |
| 21 | scattering (13, false by shape: no coins), decontamination (9: home base, pathwidth), treasure-hunt `dynamic` (2) | a randomized engine; a home base and pathwidth in the decontamination model; dynamics in treasure hunt | 24 statable | ≥ 3 engine each | ≤ 0.3 | **E** (item 27) |
| 22 | the plane families (pattern formation 21, shape formation 13, coating 9, centralised transformations 8, flocking, separation, circle formation, …) | one source algorithm each, in continuous geometry | 1–3 per source | 4–6 per source | ≤ 0.4 | — |

Top ten by rows per session: items 1–10 above.  The top item that needs **no** engine or
generator change is **item 4, the triangular grid with common chirality and `φ = 2`**
(0.75 rows/session); item 6 ranks with it only at its upper estimate and starts with a model
question (the initial lights), so it is not chosen.

### 10.2 Item 4 — lemma plan (triangular grid, chirality, `φ = 2`)

Model: `Survey.ExplorationLuminous.Models.model_triangular_fsync_perpetual_chirality_phi2`,
the `triModel` of `Assemble/GraphRobots.lean` (FSYNC, frames: the six rotations chosen per
robot and per round, `φ = 2` hop view in axial coordinates, designated start, towers allowed,
`K` internal states — `M-mem` — and the sides `a, b` passed to `compute` — `M-n`).
Rows: `obligation_Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0`
(`Claim`, `≤ 2` robots, `≤ 2` colours), `obligation_lb_…_chirality_phi2_0`
(`QuestionOn`, `≤ 1` robot), `obligation_optimal_agents_…_chirality_phi2`
(`AgentComplexityIs 2`).

* **Group A — geometry.**  The grid in axial coordinates; the *complete* nodes: every lattice
  point within hexagonal norm `φ` of the node is a node of the grid; at a complete node the
  grid distance to a node within norm `φ` is the norm (`dist_eq_hexNorm_of_complete`).
  The *deep* nodes: every neighbour is complete.  For `a, b ≥ 9` there are two deep nodes.
* **Group B — rotations.**  A rotation preserves the norm ball; for two unit vectors `u, v`
  there is a rotation `f` with `f.bwd u = v` (`exists_rot_bwd`).
* **Group C — the frozen view.**  One robot on a complete node: its view does not depend on
  its frame (`triView_complete_eq`), so the program's action does not either.
* **Group D — the bouncing run.**  For one robot: the run whose frame, at a complete node,
  sends the robot back to the node it came from (or, at the start, to a fixed neighbour);
  it is FSYNC, rotations only, no faults, from the designated start.  Invariant: the robot
  never enters a node from a complete node except the node it came from, so it never visits a
  deep node other than its start.  Hence the goal fails (a deep node not visited).
  Zero robots: no node is visited.
* **Group E — the lower-bound rows** (`QuestionOn`, both triangular variants; the
  no-chirality one, `φ = 1`, stays VACUOUS until a solver exists there).
* **Group F — the pair algorithm** (`K` states for the phase, 2 colours for the roles): the
  pair starts on `(0,0)`, `(0,1)` (a corner: degrees two and four tell the roles apart), the
  head is the robot of colour 1; up the column, at the top shift to the next column (by
  `(1,0)` if that node exists, else `(1,−1)`), down, shift, …; at the last column reverse the
  horizontal direction.  Equivariance: the global move does not depend on the frames.
* **Group G — coverage and periodicity** of the unique global trajectory, every `a, b ≥ 3`.
* **Group H — the rows**: the `Claim`, the agent optimality (upper half from F–G, lower from
  D–E).  The `Claim` is booked PROVED (WEAKENED) if it uses internal states (`M-mem`).

File: `MobilityMatters/Survey/ExplorationLuminous/TriangularOneRobot.lean` (groups A–E), then
`TriangularPair.lean` (F–H).
* **Progress (11 Nov 2026).**  Groups A–B done in `Survey/ExplorationLuminous/TriangularOneRobot.lean`:
  `hexNorm_add_le`, `hexNorm_le_dist`, `Complete`, `split_two`, `dist_le_iff` (at a complete
  node, grid distance `≤ φ ≤ 2` iff hexagonal norm `≤ φ`), `complete_of_bounds`;
  `unit_eq_rot`, `triRot_six`, `exists_rot` (rotations act transitively on the unit vectors),
  `fwd_injective`.  `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.ExplorationLuminous.TriangularOneRobot`: exit 0.
* **Progress (11 Nov 2026), groups C–D.**  `visible_eq`, `look_frozen` (the view of a lone robot
  on a complete node does not depend on its frame); `move_cases`, `move_unit`, `move_target`
  (the engine's move); `Deep`, `east`, `frameFor`, `idAct`, `target`, `chosen`, `bounce` (the
  bouncing run, with the node the robot came from), `bounce_inv` (the invariant: a deep node
  the robot stands on or came from is its start or the start's eastern neighbour),
  `bounce_avoids`.  Build exit 0, no warning in the file.
* **Progress (11 Nov 2026), groups E (deep nodes), G (one robot), H (rows).**
  `deep_of_bounds`, `grid11`, `exists_deep_avoiding` (three deep nodes of the `11 × 11`
  grid); `not_task_one` (no program of at most one robot meets the perpetual goal on
  `grid11`, for every variant with a designated start, FSYNC, no faults and
  `1 ≤ φ ≤ 2`; zero robots visit nothing; one robot runs `bounce`); the rows
  `lb_Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0_vacuous` and
  `lb_Das2025Triangular_triangular_fsync_perpetual_0_vacuous`, **PROVED (VACUOUS)**: the
  class is inhabited, but no algorithm of either model is yet known to meet the goal.
  `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.ExplorationLuminous.TriangularOneRobot`:
  exit 0, no warning in the file (≈ 660 lines); `#print axioms` on both rows: `propext`,
  `Classical.choice`, `Quot.sound`.  Tracker: `verify/survey/exploration-luminous.md`, the two
  rows of the last table (the earlier tables of that file still say "PENDING model" for the
  triangular variants: stale, the model exists since the `triangular` value of `network`).
* **Remaining for item 4**: groups F–H of the plan (the two-robot sweep, its equivariance,
  coverage and periodicity for every `a, b ≥ 3`, and the rows), ≈ 3 sessions.  When the
  solver lands, the chirality-`φ = 2` lower bound becomes counted (renamed without
  `_vacuous`), the `Claim` row is proved, and `optimal_agents_…_chirality_phi2` follows:
  3 rows.  The no-chirality lower bound stays VACUOUS (its solver is the survey's open
  question).

### 10.3 Item 4, groups F–H (12 Nov 2026) — refined plan

**Simulation first** (`search/triangular/sweep.py`): an exact Python model of the engine
(egocentric φ-hop views by graph distance, a fresh random rotation per robot per round, FSYNC)
running the program below.  For every `3 ≤ a, b ≤ 16` and three random frame sequences: the run
equals the abstract run `nextG` from round 1, the configuration of round 1 recurs at round
`1 + 2a(b − 1)`, and every node is visited in rounds `1 … 2a(b − 1)` (`bad: 0`, 6.7 s).

**The program** (`pairProgram`: 2 robots, 1 colour, 9 internal states — `M-mem`):
* start (designated): robot 0 on `(0,0)`, robot 1 on `(0,1)`; round 0: a robot is the *upper*
  one iff the node opposite its partner is visible (it is for `(0,1)`: `(0,2)` exists, `b ≥ 3`;
  not for the corner); mode *up, right*; no move.
* afterwards a robot recovers its frame from its partner (the partner's global direction is
  `(0,−1)` for the upper robot, `(0,1)` for the lower; a rotation is determined by the image of
  one unit vector), reads the existence of eight nodes around the pair (all within distance 2
  of it, through the partner), and both robots compute the same `plan`: up/down the column;
  at the end shift to the next column (two candidate vectors, the first that exists); at the
  last column reverse the horizontal direction without moving.
* **Abstract run** `nextG` on `(x, y, up, right)` (lower robot at axial `(x, y)`): every pass
  (one column) takes exactly `b − 1` rounds and ends at the start of the next pass with the
  vertical direction flipped; the pass starts are `0, 1, …, a−1, a−1, …, 0` with directions
  `R…R, L…L`, so after `2a` passes the run is back at its start: period `2a(b − 1)`.

Lemma groups: **F1** abstract (`Ex`, `plan`, `nextG`, validity, passes, macro sequence,
periodicity, coverage); **F2** the program and its frame facts (`fwd_neg`, rotation uniqueness,
the partner's name, the visible queries); **F3** the step lemma (one engine round of the
program equals one step of `nextG`, for every pair of rotations) and round 0; **G** the
program solves every grid; **H** the rows.  File: `Survey/ExplorationLuminous/TriangularPair.lean`.
* **Progress (12 Nov 2026), group F1 done** in `Survey/ExplorationLuminous/TriangularPair.lean`:
  `Ex`, `exists_node_iff` (a node exists at axial `(X, Y)` iff `0 ≤ X < a`, `0 ≤ Y + ⌊X/2⌋ < b`),
  `plan`, `plan_congr` (the plan reads eight vectors), `plan_move`, `GS`, `nextG`, `Valid`,
  `valid_next`, `S`, `turnX`, `run_up`, `run_down`, `turn_up`, `turn_down`, `pass` (a pass of
  `b − 1` rounds), `macX`/`macH`/`macU`, `turn_mac`, `turn_mac_last`, `run_mac` (the start of
  the `m`-th pass), `run_period` and `run_periodic` (period `2a(b − 1)`), `pass_covers`,
  `covers` (every node in the first period).  Build exit 0, no warning in the file.
* **Progress (12 Nov 2026), group F2 done**: `fwd_neg`, `iterate_unit_inj` (by `decide`),
  `rot_unique` (a rotation is determined by the name of one unit vector), `other`,
  `colours_ne_zero_iff` and `partnerDir_eq` (the partner is the only robot seen at distance
  one), `visible_query` (a node next to the robot or its partner is seen iff it exists),
  `move_zero`.  Build exit 0, no warning.
* **Progress (12 Nov 2026), group F3 done**: `PS`, `code` (the nine states), `gOf`, `offOf`,
  `logic`, `pairProgram`, `pairAlg`, `upperOf`, `Corr`, `diff_other`, `adj_other`,
  `queries_near`, `logic_some`, **`step_corr`** (one engine round of the program, under any
  rotations, is one step of `nextG`), **`round0_corr`** (round 0 sets the roles and does not
  move).  Build exit 0, no warning.
* **Progress (12 Nov 2026), groups G–H done — item 4 finished.**  `G0_valid`, **`pair_solves`**
  (in every run the environment allows — any rotations, FSYNC, no fault — every node of every
  triangular grid `a, b ≥ 3` is visited in infinitely many rounds: the run is the abstract run
  from round 1 by `round0_corr`/`step_corr`, periodic by `run_periodic`, covering by `covers`),
  `pairAlg_admissible`, and the rows:
  - `TriangularPair.Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0` — **PROVED
    (WEAKENED)**: the generated `Claim` exactly, but the witness uses nine internal states
    (`M-mem`, defect queue item 28);
  - `TriangularPair.optimal_agents_triangular_fsync_perpetual_chirality_phi2` — **PROVED
    (WEAKENED)**, same reason for the upper half;
  - `TriangularOneRobot.lb_Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0`
    (renamed from `…_vacuous`) — **PROVED** (non-vacuity: `pair_solves`).
  `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.ExplorationLuminous.TriangularPair`:
  exit 0 (rebuilds `TriangularOneRobot` too), no warning in either file; `#print axioms` on the
  four row theorems: `propext`, `Classical.choice`, `Quot.sound`.  `TriangularPair.lean`:
  ≈ 830 lines.  The no-chirality lower bound stays PROVED (VACUOUS).

### 10.4 Re-ranking after the ring block (fix-queue lane, 12 Nov 2026)

Items 2 and 19 (rings under round robin) are done (six rows, `RingRRClass`).  Proved rows per session, from the candidates of §10.1 and items 18–27 (WEAKENED rows count zero):
1. **Complete graph, `Cicerone2021Gathering_complete_fsync_strong_0`** (row 31): `A_clique` on the class, `O(log k)` rounds; no engine change (the `complete` network exists); 1 row / ~1.5 sessions = **0.67**.  Its `Ω(log k)` on the class (row 33) is the survey's open question and is not counted.  **Done the same day** (one session): `CompleteClique.obligation_Cicerone2021Gathering_complete_fsync_strong_0`, at most `log₂ k + 2` epochs.  Next: item 2.
2. **NearMajority** (`evacuation-tracker` row 75, `RClaim … (atMost 7.438)`, `k = 3`, one crash): the source's strategy with `q = 1.518949` and its ratio analysis; 1 row / ~2 sessions = 0.5.
3. **Rendezvous of anonymous agents** (6 rows, item 21): nominally 0.75, but the rows come from four sources and [Czyzowicz2012Forget]'s log-space algorithm is long; after the assembler change (feasible starts, unbounded memory) about 0.4–0.5.
4. **Leader election in amoebots** (item 22): instantiation is not the blocker — three assembler changes (edge flags read back, oblivious leaders read from shapes, the variants' readings), then ~4 sessions per source for ~3 rows: about 0.4.
5. **Treasure hunt** (item 18): 1 engine + 3 sessions for 6 rows, all booked WEAKENED (time bounds unread): 0 proved rows; worth doing only as a WEAKENED batch.

## 11. Round 7 (12 Nov 2026): the item-28 audit, and the next investment

**Audit.**  `proof/luminous-internal-state-audit.md` (read-only; summary under item 28 of the
defect queue): no light-variant row booked PROVED as a result rests on memory beyond the light;
over the generic graph engine only the non-vacuity witness of
`lb_Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0` does.

**Re-ranking of the no-engine items of §10.1** after reading their models:

| item | finding | verdict |
|---|---|---|
| 7, uniform deployment, Shibata Theorem 5 (2 rows) | `model_dynamic_ring_almost_knows_k` gives agents `alg.states 0 k` states on every ring: memory independent of `n`, while the source uses `O(k log n)` bits | **blocked**: defect queue item 29 |
| 6, crash-tolerant ring exploration (4 rows) | one initial light for all robots; the solver would need internal states (item 28) | **blocked**: model questions |
| 10, convergence (2 rows) | no model yet (`PENDING model`) | **engine** |
| 13, collaborative `Disser2020General_tree_n_agents_0` (1 row) | agents do carry labels (in the light) and one unbounded register, but phase-wise BFS needs the explored map in the registers, assignments to frontier ports, and the tree bookkeeping | ~5 sessions: **0.2** |
| 9, black-hole tokens (2–3 rows) | port of the `Δ + 2`-agent asynchronous token protocol on arbitrary graphs | ~6–8 sessions: **0.3–0.4**, high risk |
| 17, rendezvous `lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0` (1 row) | the behaviour-code argument of Theorem 3.1 fits the generated engine (the instance is ours: a ring with consistent ports, two labels); proved with `d` **and** `λ` growing together, it is the source's product bound, not one term (cf. defect 17) | ~3 sessions: **0.33**, low risk — **chosen** |
| 12, Navarra (2 rows) | GATHERRING for every `k` | ~5 sessions: 0.4, high risk |
| 19, Diks (1 row) | | 0.25 |

### 11.1 `lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0` — lemma plan

Statement: `NeedsOmegaTimeT model_labelled_rings_simultaneous (fun w => startDistance w *
(⌊log₂ λ⌋ + 1))` (generated engine `GraphAgents`, labelled agents, simultaneous start,
synchronous rounds, unoriented ring as the instance's port numbering chooses).

* **Instance** `codeRing N a b`: the ring of `n = 64 N·2^N`-ish nodes (large enough that nothing
  wraps before the horizon), **consistent ports** (port 0 is clockwise at every node), two
  agents at distance `d = 4N` with labels `a, b ∈ [2^{2N}, 2^{2N+1})`; admitted.
* **Solo run** (group 1): with consistent ports a lone agent's view depends only on its own
  state, light and entry port, so its states and moves are a function of its label alone:
  `solo ℓ t` (state) and `disp ℓ t ∈ ℤ` (displacement).  In the synchronous run of the
  instance, before the agents meet, agent `i` is at `start i + disp (label i) t`, in state
  `solo (label i) t`.
* **Codes** (group 2): blocks of `h = d/4` rounds; `code ℓ i = ⌊disp ℓ (i h) / h⌋` for
  `i ≤ y`; consecutive values differ by at most one, so at most `3^y` codes; with `y = N`,
  `3^N < 2^{2N}` labels in the range, so two labels share a code (pigeonhole).
* **No meeting** (group 3): two labels with the same code stay less than `3h < d` apart in
  displacement up to round `y h`, so the agents at distance `d` do not meet before round
  `y h = N d / 4`.
* **The row** (group 4): `instanceTime ≥ N d / 4`, while `f w = d (⌊log₂ λ⌋ + 1) = 4N(2N + 1)`;
  so `f w ≤ 16 · time + 16`, and `f w ≥ N` for every `N`; non-vacuity: the existing
  `LabelBits` solver.
File: `Survey/Rendezvous/RingCodeLower.lean`.
* **Progress (12 Nov 2026), group 1 done** in `Survey/Rendezvous/RingCodeLower.lean`
  (≈ 190 lines): `rnbr`, `succ_ne_pred`, `ringPG` (the ring of `m + 3` nodes with consistent
  ports, `rev` the same at every node), `ring_adj_iff` (compatibility with Mathlib's
  `cycleGraph`), `ring_isRing`, `dist_add_le`, `codeRing m d a b` (agents on `0` and `d`, labels
  `a`, `b`), `codeRing_ok` (admitted for distinct positive labels), `codeRing_minLabel`
  (`= min a b`), `codeRing_startDistance` (`1 ≤ startDistance ≤ d` for `1 ≤ d < m + 3`).
  `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.Rendezvous.RingCodeLower`: exit 0, no
  warning.  Note: `Fin`'s ring structure and ℕ-casts are scoped in this Mathlib
  (`open Fin.NatCast Fin.CommRing`).
* **Next (groups 2–4, ~2 sessions)**: the solo run (a lone agent's view on `ringPG` is
  `⟨entry, 2, fun q => 1 − q, own light, none, 0, 1⟩`, position-free; `syncConf` agrees with
  the solo runs while the agents are apart), the codes and the pigeonhole (`3^N < 4^N` labels in
  `[2^{2N}, 2^{2N+1})`), the no-meeting lemma (`|x_a − x_b| < 3h ≤ d` up to round `N h`), and the
  row (`instanceTime_spec` on the synchronous execution, as in `TreeDistanceLower`; non-vacuity:
  `LabelBits.obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0_finite_time`).
* **Progress (12 Nov 2026, round 8), group 2 done**: `soloView`, `dispOf`, `light0`, `solo`,
  `X` (the solo displacement), `X_step`, `X_lip` (at most one node per round), `env0`,
  `syncConf` (the synchronous run of a program on `codeRing`), `startPos`, `lab`,
  **`look_alone`** (an agent alone sees `soloView` of its light), **`move_disp`** (a move is
  `+ dispOf act`), **`sync_solo`** (while the agents are apart, agent `i` is at
  `startPos i + X (label i) t`, with the solo light and state).  Build exit 0.
* **Progress, group 3 done**: `quot_close`, `same_quot_close`, `blk`, `code`, `code_mem`,
  **`exists_same_code`** (two distinct labels in `[4^N, 2·4^N)` share a code: `3^N < 4^N`),
  `blk_eq_of_code`, **`close_of_code`** (same code ⇒ `|X a t − X b t| < 3h` for `t ≤ N h`).
  Build exit 0, no warning.
* **Progress, group 4 done — the row is PROVED (12 Nov 2026).**  `no_eq` (an integer cast into
  `Fin (8N + 3)` vanishes only on multiples of `8N + 3`: `CharP.intCast_eq_zero_iff`), **`apart`**
  (agents whose labels share a code are on different nodes up to round `N²`, by strong induction
  with `sync_solo`), `ringK`, `ringK_ok` (a ring for any team: a solver has a team of two),
  **`lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0`** (the generated
  `NeedsOmegaTimeT`, constant `12`: `d = 4N`, `⌊log₂ λ⌋ = 2N`, time `≥ N² + 1`), and
  `…_solver` (non-vacuity: the `LabelBits` walker, same model).
  `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.Rendezvous.RingCodeLower`: exit 0, no
  warning (≈ 690 lines); `#print axioms` on both: `propext`, `Classical.choice`, `Quot.sound`.
  Tracker `verify/survey/rendezvous.md` row 26: **PROVED — 12 Nov 2026** (parsed `proved`).
  The row is proved along the diagonal `d = 4N`, `log₂ λ = 2N`, so both factors of the source's
  product grow together; a uniform "for every `d` and every `λ`" statement would be stronger
  than the generated one.
* **Follow-up candidate (not started)**: the same code argument on a long path (agents far from
  the ends see the same as on the ring) gives the `log λ` term of the tree row
  `lb_Dessmark2006Deterministic_labelled_trees_0` (`Ω(n + log λ)`), now PROVED (WEAKENED)
  because only the `n` term is exercised (defect 17): instances with `n` and `λ` growing
  together would exercise the sum.  ~1 session.  The optimality row
  `optimal_time_labelled_rings_simultaneous` still needs the source's `O(d log λ)` algorithm.

## 12. Round 8 (12 Nov 2026): re-ranking across all families

Counted in rows that would read **PROVED** (a WEAKENED or SUB-FAMILY booking is "restricted" on
the site and is not counted).  Stated rows on 12 Nov 2026: 608 (exploration-luminous 61,
dispersion 58, gathering 46, exploration 36, mutual-visibility 35, leader-election-amoebots 22,
evacuation 22, pattern-formation 21, black-hole-search 21, …).  One session ≈ 600–900 Lean lines.

| # | item (rows) | the work | sessions | PROVED rows/session | engine? |
|---|---|---|---|---|---|
| 1 | rendezvous `labelled-rings-simultaneous`: rows 6 (`O(d log λ)`) and 27 (`Θ`, lower half = row 26, proved) | an `O(d log λ)` ring algorithm over the generated engine (two interleaved schedules, as [Dessmark2006Deterministic] §3.1, in fixed-length halves); the solo-run lemma of `LabelBits`; a "line view" of a degree-2 port graph | 4 | **0.5** | no — **chosen** |
| 2 | gathering-oblivious-graphs `hypercube-rr` (4: result, two lower bounds, `Θ`) | a hypercube engine as item 20's (`Fin d → Bool`, frames `z ↦ p ⊕ π z`), the source class in the tables, Theorem 1 (VET), Lemma 1 (distance), then AH (eight tasks T1–T8, special moves on `Q_3`) | 1 engine + 7 | 0.5 (0.5 for the first block: `lb_0`) | **E** (new) |
| 3 | rendezvous `labelled-trees`: row 5 (SUB-FAMILY → PROVED) and row 25 | Rendezvous-in-Trees: DFS with a stack in the register, the map, the central node or edge, Extend-Labels on the central edge with delay (`start := .delay`) | 5–6 | 0.35 | no |
| 4 | rendezvous `anonymous`, `anonymous-trees`, `async-anonymous` (6) | the S11 exclusion (item 21), then [Czyzowicz2012Forget] / the tree algorithms; re-estimated (log-space rendezvous is long) | 1 engine + 12 | 0.45 | **E** (item 21) |
| 5 | leader-election-amoebots (17 instantiable) | the generator instantiates them (item 22); then one source at a time (erosion-type algorithms) | 1 + ~6 per source | 0.4 | **E** (item 22) |
| 6 | exploration-luminous over the generic graph engine (`grid-fsync-stop-chirality-phi2` 6, `grid-fsync-perpetual` 3, eight `grid-async-*` ~28) | waits for the item-28 answer (`memory = .both`); then a bridge from the grid rule tables to `GraphRobots` and one algorithm per variant | 2 + 3 per variant | 0.3–0.5 | blocked on 28 |
| 7 | exploration-luminous `Datta2013Local_ring_oblivious_fsync_stop_0` (1) | the source's start (a block of five robots) instead of the tower start of `RingStopFourOblivious` | 3 | 0.33 | no |
| 8 | evacuation `Chuangpishit2020Triangles_{triangle,square}_two_f2f_0` (2) | Equal-Travel with Detour; the square is rational up to square roots (`nlinarith` certificates, as `NearMajorityCerts`) | 6 | 0.33 | no |
| 9 | black-hole-search `tokens`, `tokens-map` (2–3) | the `Δ + 2`-agent token protocol of [Balamohan2016Tokens] | 7 | 0.35 | no |
| 10 | treasure-hunt (6, item 18) | programs with unbounded memory; the rows land WEAKENED (time bounds unread), so **0 PROVED** rows unless the costs are read too | 1 engine + 3 | 0 | **E** (item 18) |

Not ranked: dispersion's memory rows (item 1, done), its 55 vacuous `open_*` rows (open questions),
gathering and mutual-visibility (plane algorithms, ≥ 4 sessions per source), the `NO MODEL`
families (online exploration, scattering, decontamination: items 26–27).

### 12.1 Item 1 — lemma plan (`Survey/Rendezvous/RingUpper.lean`)

Row 6: `ClaimT model_labelled_rings_simultaneous finite finite finite
(Bound.bigO (fun w => startDistance w * (⌊log₂ λ⌋ + 1)))`; row 27 = row 6 ∧ row 26.

* **The schedule** (pure arithmetic; group 1).  Class `κ ℓ = size (size ℓ)` (`size ℓ < 2^κ ≤
  2 size ℓ + 1`, monotone).  Stage `s` = half A (sub-phases `p = 0..s` of length `4·2^p`; a
  class-`κ` agent makes one excursion of radius `2^p` in `p = s − κ`, else stays) then half B
  (length `4·2^s`; if `s ≥ κ`: `2^κ` blocks of radius `2^{s−κ}`, an excursion in block `i` iff
  `testBit ℓ i`; else stays).  Every boundary of a stage, of a half and of a sub-phase of A is
  label-independent.  An excursion of radius `r`: `r` steps `+`, `2r` steps `−`, `r` steps `+`.
  The displacement `X ℓ t ∈ ℤ`, `|X ℓ (t+1) − X ℓ t| ≤ 1`.
* **The meeting window** (group 1).  For distinct labels and `d ≥ 1`: a stage `s* ≤ κ_min +
  ⌈log₂ d⌉ + 1`, a window `[t₀, t₀ + 4r)` with `r ≥ d` inside stage `s*`, where one agent's
  displacement is the excursion and the other's is `0` (different classes: half A, sub-phase
  `s* − κ_min`; same class: half B, the first bit where the labels differ).  End of stage `s*`
  `≤ 48 · d · (⌊log₂ λ⌋ + 1)`.
* **The line view** (group 2): on a ring port graph (every degree 2), the straight walk
  `S : ℤ → V` through the start (`S 1` behind port `0`); the agent's state `(t, plusPort)` keeps
  "`plusPort` leads to `S (X t + 1)`, the other port to `S (X t − 1)`"; a node at distance `d`
  is `S d` or `S (−d)` (a shortest path is straight).
* **The program and the run** (group 3): register = `2t + plusPort`; the solo-run lemma (as
  `LabelBits.run_eq`): until the meeting each agent is at `S_i (X ℓ_i t)`.
* **The row** (group 4): meeting by the window's end; `time ≤ 48 d (⌊log₂ λ⌋ + 1)`; `ClaimT`
  with the `bigO` constant; row 27 from row 26.
* **Done (12 Nov 2026, same round)**: groups 1–4 in `Survey/Rendezvous/RingUpper.lean` (≈ 1170
  lines, no warning): `window`, `T_window_le` (constant `192`), `Φ`/`walk_Φ`, `rProgram`,
  `solo_iter`, `r_run_eq`, `r_solves`, `r_time_le`, `upper`.  **Row 27 PROVED**
  (`obligation_optimal_time_labelled_rings_simultaneous` = `upper` ∧ `RingCodeLower`), **row 6
  PROVED** after one generator change: row 6 was a `Claim`, whose time bound is read on every
  world, the non-ring two-agent port graphs included; `CLAIM_ON_ADMITTED` emits it as
  `ClaimT M Bound.finite`, as row 27's upper half already was (defect queue item 30 proposes the
  same for the other 65 `Claim` rows with a non-finite bound).  Two rows in about one session,
  above the estimate.

### 12.2 Item 2 (hypercube round robin), first block — 12 Nov 2026

* **Engine** `Assemble/ObliviousHypercubeGathering.lean` (as item 20's complete graphs): words
  `Fin d → Bool`, `d ≥ 1`; frames `z ↦ p ⊕ π z` (`π` a permutation of the coordinates, the
  adversary's at every activation: exactly the automorphisms of `Q_d` sending the frame's origin to
  the robot's node); view capped by the multiplicity axis; the rule answers a coordinate to flip.
  `Network.hypercube` added; `scripts/generate_models.py` routes `hypercube-rr` (`VARIANT_MODELS`),
  and the routed engines' `teamAt` theorem is now `rfl`.  `model_hypercube_rr` exists; no Claims
  statement changed.
* **Row 20 PROVED** (`Survey/GatheringObliviousGraphs/Hypercube.lean`): Theorem 1 on `Q₃`, by two
  local lemmas checked by `decide` (an answer other than "onto the other node" never lands there in
  the canonical frame; one move never lands on a non-adjacent node) and the six-step orbit of the
  hidden tower.  Row 21 PROVED (VACUOUS).
* **Next block** (rows 19, 21, 22): the source class in `SOURCE_CLASSES`/`INSTANCE_CLASS`
  (dimension at least `3`, none of the three unsolvable shapes), then algorithm AH (T1–T8, special
  moves on `Q₃`, `O(1)` epochs per dimension); Lemma 1 (distance) for row 21.  Estimate unchanged:
  ~6–7 sessions for the three rows.

### 12.3 Round 9 (12 Nov 2026): item 30's second batch, the hypercube class, and the choice

* **Old shapes**: the 13 rows of `ThetaBound` / `ThetaBoundTime` / `ClaimOn` are emitted in the
  admitted-instance shapes (`OLD_SHAPES`); no booking changed (defect queue, item 30 second batch).
* **Hypercube class**: `Models.solvableStart_hypercube_rr` (`d ≥ 3`, start not in `U_H`) in
  `SOURCE_CLASSES`, rows 19, 21, 22 restricted to it (`INSTANCE_CLASS`).  Rows 19 and 22 are no
  longer false as generated; row 21 left PROVED (VACUOUS) for STATED ONLY (the class makes it
  non-vacuous in principle).  Of `U_H`, `P₂` is proved unsolvable (row 20); `P₃` and the full
  cube are the source's (not needed for rows 19/22: the class is the source's own).  A Lean
  proof of the full-cube shape would be a fixed 72-round orbit on `Q₃` (9 robots, a tower moving
  round a Gray cycle), ~0.5 session; `P₃` needs a search over rules, ~2 sessions.
* **Choice for the next investment: labelled trees (rows 5 and 25)**, not `A_H`.  Both are about
  0.35–0.4 rows per session (trees: 2 rows, 5–6 sessions; `A_H`: 3 rows, 6–7 sessions plus a
  faithful simulation of eight tasks first), and the tree algorithm is short and low-risk while
  `A_H` is long and unchecked (the source's transitions table, special moves on `Q₃`).
* **Simulation of Rendezvous-in-Trees** (`search/rendezvous-trees/sim.py`), in the model's
  semantics (start delay chosen by the adversary, a dormant agent can be met, time from the
  later start; DFS by the basic walk, centre, Extend-Labels on the central edge):
  **no failure** — 20 000 random trials with up to 30 nodes and labels up to 300, and
  10 281 024 exhaustive small cases (300 random trees of 2–6 nodes, every pair of starts,
  labels 1–9, delays 0–25); every run meets within `3n + 2⌊log₂ λ⌋ + 6` rounds of the later start.
* **Lean plan (not started)**, `Survey/Rendezvous/TreeUpper.lean`: (1) the basic walk on a tree
  is an Euler tour back at the start after `2(n−1)` moves (reuse `ChooseNextTree`); (2) from the
  recorded depth sequence of the tour the agent computes the centre and the port path to it (two
  tour positions are one node iff they have the same depth and nothing shallower lies between;
  distances by depths), and this agrees with the tree; (3) Extend-Labels on the central edge
  under any delay (port `Dessmark2006Deterministic.theorem2_1` from the paper's `K₂` model to the
  engine); (4) the run and the bound `3n + 2⌊log₂ λ⌋ + 6`, row 5 as `ClaimT` and row 25 with
  row 24.  ~5–6 sessions.

### 12.4 Rendezvous in trees (rows 5, 25) — progress, 12 Nov 2026

* **Model finding**: `model_labelled_trees` has `timing = sync`, so `Timing.predicate` is `IsFSync`
  and every admitted run is simultaneous (`execDelay = 0`); `start = delay` adds no constraint.
  The rows are proved as generated in that model; the source's delays are not exercised.  The
  label phase is therefore run in lockstep from a common round (`3L/2`) instead of Extend-Labels.
* **Groups 1–3 done** (`Survey/Rendezvous/TreeUpper.lean`): `tourLen_eq` (the basic-walk tour has
  `2(n − 1)` steps: darts in bijection with a period, handshake, `n − 1` edges); `stk_spec` (the
  DFS stack is the non-backtracking address of the current node); `dist_addr`
  (`dist = |a| + |b| − 2 lcp(a, b)`, from `TreePolylog.dist_wend` and reversed walks),
  `addr_unique`, `addr_eq_nil`; `centre_adj` (two centre nodes are adjacent: the neighbour of `x`
  towards `y` would have a smaller eccentricity) and `centre_two` (no three).  Build exit 0.
* **Group 4 done**: `detect` (for `1 ≤ t ≤ L`: empty stack and exit port `0` iff `t = L`),
  `cover` (every node is the end of the address at some `t < L`), the plan on the recorded
  addresses (`eccL`, `cands`, `target`, `otherPort`) and `plan_spec` (the target is a centre node;
  `otherPort = none` iff the centre is that node alone, else its port to the other centre node).
* **Groups 5, 6a done**: `code_differ` (two distinct labels' codes differ before
  `2 size(min) + 2`); the agent (`TS`, `tDecide`, `tStep`) and the tour phase `dfs_iter`
  (for `t ≤ L` the solo run is at the `t`-th node of the walk, its stack is `stk t`, its record
  the addresses so far).
* **Groups 6b, 7, 8 done**: the plan round (`plan_round`), the walk to the target (`path_iter`), the
  wait (`wait_iter`), the label phase (`k2_iter`, by the parity of the crossings `cnt`), and the
  whole solo run from round `k0 = L + 1 + L/2` (`solo_after`: at a centre node, alone, or
  alternating with the other centre node).
* **Group 9 done**: `solo_meet` — two solo runs from distinct starts with distinct labels are on
  one node by round `k0(2(n − 1)) + 2 size(λ) + 2 = 3(n − 1) + 2⌊log₂ λ⌋ + 5`
  (centre one node: both there at `k0`; centre an edge: the first differing code symbol).
* **Groups 10, 11 done — rows 5 and 25 PROVED (12 Nov 2026)**: the program in the engine
  (`tProgram`, the solo-run correspondence `t_run_eq`, `t_solves`, `t_timeBound`), `t_time_le`
  (`time ≤ 3 (n + ⌊log₂ λ⌋ + 1)`), `upper` (`ClaimT`), row 5 and row 25 (with row 24).
  `Survey/Rendezvous/TreeUpper.lean`, ~1720 lines, no warning; standard axioms.  About two
  sessions, under the 5–6 estimated (the tree theory of `TreePolylog`/`TreeLog` carried most of
  it).  The start delay of the source is not exercised (defect queue item 31).

### 12.5 Defect 31 (start delay under `sync`) — done, 12 Nov 2026

Engine `Assemble/GraphAgentsDelay.lean` (separate builder, axis-guarded route in
`scripts/generate_models.py` for rendezvous with `timing = sync`, `start = delay`: `labelled`,
`labelled-trees`, `labelled-infinite-trees`, `infinite-degrees`, `anonymous`).  `TreeUpper`
re-proved under any delay with the source's Extend-Labels (`ext`, `ext_differ`; meeting by the
earlier agent's tour when the delay is at least the tour, by the crossing parity `parQ` up to the
first differing symbol otherwise; time from the later start `≤ 4 (n + ⌊log₂ λ⌋ + 1)`).  Rows 5
and 25: PROVED (WEAKENED) → PROVED.  Row 24 carried (`needsOmegaTimeT_D`).  Row 16 re-proved by
the tree algorithm.  Rows 1 and 7 drop to WEAKENED (simultaneous start only): the label-bit
program needs aligned blocks.  Details and the before/after table: `proof/defect-queue-2026-11-11.md`,
"Item 31 — done".

### 12.6 Round 10 (12 Nov 2026): `Survey/TreasureHunt.lean` removed; A_H simulated — a flaw in the source

* **(b) `Survey/TreasureHunt.lean`** was dead code: committed once (91a99604, 23 Oct 2026) as an
  unfinished draft with a `sorry` (`adviceAgent_run`) and three compile errors, never imported, no
  declaration used anywhere; the family's models are the generated `TreasureHunt/Models.lean` and
  `Proofs.lean`.  Removed from the tree (not committed); note at the top of
  `verify/survey/treasure-hunt.md`.  No status changes.
* **(c) §12 item 2, algorithm A_H** ([Cicerone2025Gathering] §5, rows 19, 21, 22 of
  gathering-oblivious-graphs): simulated first (`search/hypercube-ah/`, README there), in the
  engine's semantics, with Figure 6 (Task T1) read off the figure at 600 dpi.
  **Finding: the algorithm as printed does not gather from admitted starts.**  In class 4.4 (a path
  `a – u – v – b` of four occupied nodes) the printed move sends a robot on an inner node to the
  other inner node; the reversal of the path is an automorphism, so robots on both inner nodes move,
  and with robots on both they swap for ever.  Exhaustively, five robots suffice, from the admitted
  start `K_{1,3}` with two robots on one leaf (`exhaust.py 5 source`).  T2–T8 never fail in the
  simulation.  **Fix**: in class 4.4 an inner robot moves to its own end of the path (the
  transition graph of Figure 6 is unchanged).  With it: no reachable non-gathering cycle on `Q_3`
  (≤ 6 robots), `Q_4` (5 robots), `Q_5` (4 robots), exhaustively; 0 failures in 4150 random runs on
  `Q_4`–`Q_6` with up to 30 robots; worst 14 epochs at `d = 6`.  Second gap: Figure 6 has no class
  for a full sub-cube `Q_3` inside `Q_d`, `d ≥ 4` (admitted: only the full `Q_d` is in `U_H`); read
  as T8.  CPU: about 7 minutes in all.
* **Consequence for the rows.**  Theorem 4's "if" direction (every start outside `U_H` is
  gatherable in `O(d)` epochs) is not refuted: the corrected algorithm passes every check.  Rows 19
  and 22 can be proved by the corrected algorithm (the claim is about the problem, not the
  source's procedure) and row 21 then has its non-vacuity witness.  Statuses unchanged (STATED ONLY).
* **Lean plan** (`Survey/GatheringObliviousGraphs/HypercubeAH.lean`, ~7–9 sessions; 3 rows, so
  ~0.35–0.4 rows per session, as ranked):
  1. words `Fin d → Bool`, the automorphisms `x ↦ π x ⊕ m` as an `Equiv` group, the minimum
     bounding sub-cube (`free` coordinates), and equivariance of every set the algorithm uses;
  2. `ahDests : Finset word → word → Finset word` (T1 table with the fix; T2–T8 of §5.2),
     defined equivariantly; the rule answers, in its frame, a coordinate whose flip lies in
     `ahDests` of the view; lemma: the real destination lies in `ahDests` of the real configuration;
  3. T1 on `Q_3`, for every team: the classes form a DAG apart from self-loops, and **a mover never
     lands on a mover node of the same class** (finite facts by `decide` over the 48 automorphisms
     and 256 subsets), so within one epoch the class changes; ≤ 10 epochs once `b ≤ 3`;
  4. T2–T8: a potential per dimension (the source's Lemmas 3–11 made precise: `|L2|` never
     increases in T2, T4 moves no robot back across the cut, T5.* empty one node per epoch), `O(1)`
     epochs per dimension;
  5. rows 19 and 22 (`O(log n)` epochs, `⌊log₂ 2^d⌋ = d`), row 21 by Lemma 1 (two robots at
     antipodal nodes, distance `d`, need `⌈d/2⌉` epochs) with row 19's solver as the witness.

### 12.7 Round 11 (12 Nov 2026): the A_H note for the authors; light-only triangular exploration

* **A_H**: one page for the authors, `proof/cicerone2025-hypercube-findings.md` (the class-4.4
  loop with the exact five-robot run, the fix and the checks, the missing full sub-cube `Q_3`).
  Correction: the five-robot start is the star `K_{1,3}` with centre `(1,0,0)` and **two robots on
  the leaf** `(0,0,0)` (not at the centre, as §12.6 first said; fixed there).  The Lean proof of
  A_H is parked (7–9 sessions for 3 rows).
* **Triangular grid, chirality, `φ = 2`** (rows `Das2025Triangular_…_phi2_0`, `optimal_agents_…`,
  and the witness of `lb_…_phi2_0`).  [Das2025Triangular] §5 gives AV222RL as an idea only; our
  reconstruction (`search/triangular/AV222.md`, `av222.py`): leader L, follower F, distance 1/2
  for AV123RL's R/L, an FF signal at a column end, LL for the stretch after a turn and at the
  start; light only, rules relative to the partner's direction.  Simulated in the engine model
  (`sweep.py`) on every grid `3 ≤ a, b ≤ 16`: no failure; period `2a(b − 1) + (a − 1)`.
* **Lean plan** (`Survey/ExplorationLuminous/TriangularLights.lean`, reusing `TriangularPair`'s
  views, frames and `step_corr` pattern):
  1. `ruleRel c c' k u E` — the rule relative to the partner's unit direction `u`; equivariance:
     for an oriented frame `f`, `ruleRel c c' k (f.fwd u) (E ∘ f.bwd) = (c', f.fwd move)`;
  2. the abstract run `nextL` on states (column, the two rows, the two colours), the same
     `ruleRel` with global vectors; validity (both robots on the grid, one column, 1–2 rows apart);
  3. pass lemmas (travel, signal, turn, in-place turn, stretch) and the macro run: the start
     recurs after `2a(b − 1) + (a − 1)` rounds, every node visited in a period;
  4. `step_corr`: one round of the program is one step of `nextL` under any rotations (partner at
     distance 1 or 2; every query within distance 1 of the robot or of an adjacent partner);
  5. the rows with a one-state, two-colour algorithm; then item 28 (`states = 1` for every light
     access) in the same batch, `TriangularPair` restated as a fact about the old engine or
     retired.
* **Progress, 12 Nov 2026** (`TriangularLights.lean`, compiles, no `sorry`): A (`ruleRel`,
  `ruleRel_fwd`), B (`nextL`, the one-round lemmas `next_travel`, `next_signal`, `next_turn1`,
  `next_swap1`, `next_turnFF`, `next_revFF`, `next_stretch`; passes `pass1`, `pass2`, `passLL`;
  `Reach`, the sweeps `sweep_right`/`sweep_left`, `cycle`; `cover`, `iterate_period`; the shape
  invariant `Form`/`Inv`, `inv_run`).  Next: D (views at distance 1–2, the program, `step_corr`,
  the solver), E (rows, item 28).
* **Done, 12 Nov 2026**: D and E as planned (`logicL_eq`, `step_corrL`, `light_solves`, the two
  rows), then item 28 in the same batch (`states = 1` in the five admissibility conditions of
  `Assemble/GraphRobots.lean`; `TriangularPair`'s nine-state rows retired).  Rows
  `Das2025Triangular_…_chirality_phi2_0` and `optimal_agents_…_chirality_phi2`: PROVED (WEAKENED)
  → PROVED; `lb_…_phi2_0` stays PROVED with the light-only witness.  Count 462 → 464.  Full build,
  audit clean (60 501 theorems).  `TriangularLights.lean`: about 1 200 lines.

### 12.8 Round 12 (12 Nov 2026): re-ranking after item 28; item 32; the triangle witness

* Re-rank (rows per session, estimates deflated 2–3×): (1) the eight terminating grid variants on
  the generic engine — ~3/session for the first block, **blocked by item 32** (new: the terminating
  goal reads a stopped state, and there is one state since item 28; proposed fix: eventually
  constant configuration, as `oblivious-exploration`); (2) triangular no-chirality `lb_0`
  non-vacuity by a three-robot solver, ~1–2; (3) A_H, ~1; (4) crash ring `f = 1`, ~0.5–1;
  (5) rendezvous rows 1 and 7, 0 PROVED rows.
* The survey's `triangular-fsync-perpetual` records AV123RL (2 robots, 3 colours, `φ = 1`, robots
  that **keep** their chirality, a designated adjacent start, sides ≥ 4) and asks: "Is there a proof
  … with `φ = 1` for self-inconsistent robots, or with two colours?"  The model's frames are
  self-inconsistent with mirrors, so its result row is that open question.
* The triangle witness: `search/triangular/TRI3.md`, `tri3.py`; simulated, no failure on
  `3 ≤ a, b ≤ 16`.  Lean next (`TriangularTriangle.lean`).
* **Progress, 12 Nov 2026** (`TriangularTriangle.lean`, compiles, no `sorry`): A (`rule3`, by role,
  from `t`, `c` and the colours of `B`, `C`; `rule3_fwd` for all twelve frames, `fwd_add_any`), B
  (role-indexed `RS`, `nextR`; one-round lemmas `next_check`, `next_go`, `next_end`, the four
  turns; `pass` (a column, `2(b − 1)` rounds, all turn cases), `sweep_right`, `turnaround`,
  `sweep_left`, `cycle` (exact, period `per a b = 2(a − 1) · 2(b − 1)`), `cover`,
  `iterate_period`).  Next: the shape invariant, the engine (views at `φ = 1`, roles from colours,
  the start round by the count of partners whose opposite node is missing: 2, 1, 0), the solver,
  the row `lb_…_triangular_fsync_perpetual_0` with its witness.
* **Done, 12 Nov 2026**: `TriangularTriangle.lean` (about 1 200 lines, no `sorry`): the engine part
  (`logic3`, the views at `φ = 1`, `step_corr3` with roles read from colours, the first round by
  frame-invariant counting `count_frame`, `round0_corr3`), `tri_solves`, `triAlg_admissible`.
  Row `lb_Das2025Triangular_triangular_fsync_perpetual_0`: PROVED (VACUOUS) → **PROVED**.

### 12.9 Round 13 (12 Nov 2026): item 32 done (−3); item 33 found; the grid block waits

* Item 32 applied (termination read on the configuration).  `ring-oblivious-async-stop`'s three
  rows were PROVED from the stopped-state reading (a shape-of-model artefact) and are now STATED
  ONLY: 465 → 462.  Their honest re-proof is [Datta2013Local] Theorem 3.1 (SSYNC case analysis).
* Item 33 (proposed): the generic grid engine's frames are symmetries of the finite grid, so its
  robots know their coordinates (with `M-n`, the sides too); ten grid variants, no booked row.
  The grid block waits for the decision.  [Nagahama2022Grid] Algorithm 1 (k = 2, ℓ = 2, φ = 2,
  chirality) is given as pictures R1–R10 and starts from two different colours, which the
  designated start of the engine cannot express (one `initLight`).

### 12.10 Round 14 (12 Nov 2026): item 33 done; the grid block

* Item 33: `Assemble/GridEgo.lean` (egocentric grid engine: displacements through a frame of the
  square; four rotations under chirality, eight symmetries otherwise; per-robot start lights where
  the reviewed table `GRID_EGO_VARIANTS` of `generate_models.py` records that the source's
  designated start fixes the colours, with the source's sentence).  The ten generic grid variants
  route to it; no booked row was over them (the only use: the `True` placeholder
  `open_grid_async_stop_exploration_luminous_0`); `LuminousGrid*`, `ObliviousGridFull` untouched.
* [Nagahama2022Grid] Algorithm 1, simulated (`search/grid-ego/README.md`): R1–R10 work on every
  grid of the paper's range up to 16 × 16, deterministically; outside the range the 2 × 2 grid has
  no working start — two rules added for it (R11, R12), every grid `1 ≤ a, b ≤ 16` explored.
* Lean plan (`Survey/ExplorationLuminous/GridNagahama.lean`): the program literally as the rule
  table (first enabled rule over the four rotations); the view of a robot is determined by its
  clipped distances to the four walls and the partner's offset and colour (finite data), so every
  matching is decided by `decide` on a finite table; the abstract run (east/west passes, turns,
  end) as in `TriangularLights`; then `lb_0` (one robot, as `TriangularOneRobot`).
* **Progress, 12 Nov 2026** (`GridNagahama.lean`, compiles, no `sorry`): the rule table (R1–R12)
  and the decision `outcomes`; the reduction to finite data (`outcomes_clip`: wall distances
  clipped at 2, the partner's offset in the diamond); the situations of the run decided by
  `decide` (`sit_*`); the abstract run `stepA` and its steps (`stepA_east`, `_endE`, `_endE_last`,
  `_T1`, `_west`, `_wend`, `_wend_last`, `_T2`, `_Tw`); `iter_east`, `iter_west`, `to_west`,
  `two_rows`, `rows`, `cover_main` (every node, `b ≥ 3`).  Next: the end (eventually constant),
  the narrow grids (`b ≤ 2`, by their own situations), the engine (frames permute the rotations
  of the guards: membership lemma; the view's cells), the solver, `lb_0`, the rows.
* **Done, 12 Nov 2026: three rows PROVED** (455 → 458 on the progress page).
  `GridNagahama.lean` (the table, the abstract run on every grid `a, b ≥ 1`: `runA`; determinism in
  every clipped situation: `det_all`, 2268 cases by `decide`; the frame lemma `head_frame`),
  `GridNagahamaRun.lean` (the view read as cells: `localCell_eq`; the program `nProgram`, two
  robots, two colours, one state; one round: `robot_step`, `step_corr`; the solver `n_solves`; row
  `Nagahama2022Grid_grid_fsync_stop_chirality_phi2_0`), `GridOneRobot.lean` (the bouncing argument
  on the `9 × 9` grid, rotations only, any number of colours and states: `not_explores_one`,
  `not_task_one`; rows `lb_Bramas2023Chirality_grid_fsync_stop_chirality_phi2_0`,
  `optimal_agents_grid_fsync_stop_chirality_phi2`).  Full build, axiom audit (0 non-standard),
  `gen.py models --check`, `formalize` identical, script and site tests: all pass.
* Next candidates on the egocentric engine, by ratio: (a) the one-robot rows of the ASYNC variants
  (`lb_Bramas2023Chirality_grid_async_stop_chirality_phi2_0`, `_async_stop_phi2_0`,
  `_async_perpetual_chirality_phi2_0`): `not_explores_one` applies once an FSYNC run is shown to be
  an admitted ASYNC run (`Execution.isFairTrace`; the zero-robot case needs an idle async
  execution), but with no ASYNC solver in the model they book only as VACUOUS; (b) `_1` (three
  oblivious robots, Section 4.2.3) and `lb_1`/`optimal_colours` (two robots with one colour cannot,
  [Bramas2023Chirality] Theorem 2): a second rule table with three robots, and an impossibility
  for two identical oblivious robots — each a block of the size of this one.
