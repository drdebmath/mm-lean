# `moving-target-search` — the model of the family, and the state of its obligations

**Family:** `moving-target-search` of *Mobility Matters* (the survey's model
`search-in-geometric-domains`; data `problems/search-evacuation/moving-target-search.json`).
**Obligations:** the 71 generated (44 before 11 Nov 2026) by `scripts/formalize.py` in the namespace
`Claims.moving_target_search` (`MobilityMatters/Formalization/Claims.lean`): 65 obligations
and 6 open questions, over 28 variants.
**Lean files (new, 5 Nov 2026):**

* `MobilityMatters/Assemble/MovingTarget.lean` — the **assembler** of the family (namespace
  `MobilityMatters.Assemble.MovingTarget`);
* `MobilityMatters/Survey/MovingTargetSearch/Models.lean` — **generated** by
  `scripts/generate_models.py`: the 28 models `model_<variant>` and the 28 checks
  `model_<variant>_assumptions` (all proved by `decide`);
* `MobilityMatters/Survey/MovingTargetSearch/Proofs.lean` — the proofs (namespace
  `MobilityMatters.Survey.MovingTargetSearch.Proofs`, the rows in its sub-namespace `Rows`).

**Checked with:** `lake build MobilityMatters.Survey.MovingTargetSearch.Proofs` (exit 0,
no warning in the three files) and `lake build MobilityMatters` (exit 0; the new modules are
not imported by `MobilityMatters.lean` yet). `#print axioms` on each of the 42 theorems of
`Proofs.Rows` reports only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`,
`native_decide`, `admit` or `maxHeartbeats`.

## 0. Summary

| status | rows | which |
|---|---|---|
| `PROVED` (over the generated model) | 30 | the 9 rows of the three "toward, `d` known" variants; since 11 Nov 2026 (G7) the 7 upper ratios `1+1/u`, `(3+u)/(1+u)` / `1+1/u`, `(3-u)/(1-u)` (§5), the 7 lower bounds `(3-u)/(1-u)` of the away variants and the 2 optimalities of the "away, `d` and `u` known" variants; since 11 Nov 2026 the 3 toward lower bounds `(3+u)/(1+u)` / `1+1/u` and the 2 optimalities of the "toward, `d` and `u` known" variants |
| `PROVED (GENERATOR LOST THE BOUND)` | 2 | the two result rows whose ratio the reviewed table does not state (§5) |
| `VACUOUS` | 6 | the six open questions, generated as the placeholder `True` |
| `STATED ONLY` | 33 | the two lower bounds "at least `m`"; since 11 Nov 2026 the 18 result rows whose restored ratio is not proved (their old capture proofs kept as `_weakened`) and the 18 new lower-bound and optimality rows not proved (§5) |

Before this round the family had **no model** (`STATUS.md`: "models generated: 0;
UNTRACKED: 44"): the assembler of the model `search-in-geometric-domains` hides a *static*
point and has neither the axis `direction` nor the axis `knowledge`.

## 1. The model (`Assemble/MovingTarget.lean`)

The family has its own assembler, routed in `scripts/generate_models.py` (assembler kind
`movingtarget`, table `MOVINGTARGET_AXES`, level-0 values `LEVEL0["movingtarget"]`, one entry
in `FAMILIES`, one branch in `computed_assumptions`). It is kept apart from
`Assemble/Search.lean` so that the four families that assembler serves are untouched; it
reuses its components (`Communication`, `Learns` — i.e. `Search.FaceToFace`,
`Search.SenderReceiver`, `Search.Wireless` — `rayPoint`, `starPlane`, `dist_line`) and
`Search.EqualSpeeds`. The regeneration changes only
`Survey/MovingTargetSearch/Models.lean` (new) and `verify/survey/00-models.md`;
`generate_models.py --check` reports every generated file up to date. All 28 variants get a
model.

* **Axes:** `domain` (`rays`, `line`), `robots` (`any`, `one`, `two`), `direction`
  (`unknown`, `away`, `toward`), `knowledge` (`none`, `speed`, `distance`, `full`),
  `communication` (`f2f`, `sr`, `wireless`), and the values every variant records for
  `faults` (`none`), `speeds` (`equal`) and `algorithm` (`deterministic`). The assumptions
  written down: the communication when the team is not one robot; the direction, faults,
  knowledge, robots and speeds always; the domain when it is the line; never the algorithm —
  exactly the survey's lists (the 28 `decide` checks).
* **Instance:** team `k`, number of rays `m` (`2` on the line), the target's ray, whether it
  moves toward the origin, its distance `d ≥ 1` and speed `u ≥ 0` (`u < 1` away). The target
  is at `rayPoint m ray (d ± u t)`; on the line a target moving toward the origin crosses it
  and goes on along the other side (as in [Coleman2022Line], where the waiting robot meets
  it at the origin).
* **Strategy:** the trajectory of every robot in every instance, the senders, and the
  **ratio it claims in each instance**, `T w`.
* **Admissible:** robots start at the origin, move at unit speed (`Search.EqualSpeeds`), stay
  in the star, and are **causal**: in two instances that look the same to the robots (same
  team, same `m`, and the same `d`/`u` when the variant tells them), the position of a robot
  may differ at time `s` only if some robot met the target in one of them at `v ≤ s` and the
  news reached it through the communication model.
* **Solves:** every robot stands on the target at some `t ≥ 0` with
  `t ≤ T w · optTime w`, where `optTime w = d/(1-u)` (away) or `d/(1+u)` (toward) is the
  time of robots that know the target's initial position — the survey's normaliser.
* **Measures:** `cost = T w` (the claimed per-instance ratio); `time = ⌈T w⌉₊`;
  `edges = m`; `agents = k`; `admits alg w ⇔ w.k = alg.k`.

**Does the measure measure?** Yes. A solving strategy's claimed ratio bounds its actual
capture time in every instance, so `RClaim … (RBound.atMost r)` says that some strategy
captures every target within `r` times the optimal time, and `RNeeds M r` (supremum reading)
says that no strategy captures every target within a uniform ratio below `r` (a strategy may
always claim its actual first-capture ratio). `RBound.exact 3` (the optimality rows) reads
"`T ≡ 3` and every target is captured within `3·opt`", i.e. the upper half of the
optimality. The per-instance `T` is what lets the finite claims of the variants whose ratio
depends on `u` (and on `d` when nothing is known) hold at all; a single constant ratio per
strategy would refute them by the shape of the model.

**Not captured by the model (caveats):**

1. communication is learned **directly** from the robot that met the target (no relay
   through a third robot) — no restriction for one or two robots, which is all the family
   has;
2. a target moving toward the origin on `m ≥ 3` rays leaves the star at the origin — no
   variant of the survey has one;
3. the survey's statement allows `u = 0` for a target moving toward the origin, and the
   model does too: the lower bound `3` is attained at the static target (`u = 0`, `d = 1`);
   the source's proof uses `u = ε/3`. With `u > 0` required, the same argument gives
   `(3+u)/(1+u) → 3` (not formalised);
4. `time = ⌈T⌉₊` is a natural-number shadow of the ratio, used only by the two rows
   "at least `m`".

## 2. The obligations, one row each

Legend for the theorems: all are in `MobilityMatters.Survey.MovingTargetSearch.Proofs.Rows`
and carry the name of the obligation. The generic theorems they instantiate are in
`MobilityMatters.Survey.MovingTargetSearch.Proofs`.

| # | variant | obligation | statement (in words) | status |
|---|---|---|---|---|
| 1 | `line-one-away-speed` | `obligation_Alpern2003Theory_line_one_away_speed_0` | one robot captures every target moving away at a known speed (survey ratio `(3+u)²/(1-u)²`, unreadable, so only capture) | PROVED — 11 Nov 2026: the restored ratio `(3+u)²/(1-u)²` exactly (`Rows.obligation_Alpern2003Theory_line_one_away_speed_0` in `Strategies.lean`, `away_speed_zigzag_upper`: the non-adaptive zigzag with excursion `k` out to `q^k` on the side `(-1)^k`, `q = 2(1+u)/(1-u)`; the target escaped excursion `k-2`, so `E_k ≤ ((3+u)²/(1-u)² - 1) d`). Before: STATED ONLY (G7; old proof `_weakened`). |
| 2 | `line-one-away-speed` | `open_line_one_away_speed_moving_target_search_0` | open question: tight bounds when the robot does not know whether the target moves toward or away | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`; `Rows.open_line_one_away_speed_moving_target_search_0`) |
| 3 | `line-one-away-full` | `obligation_Coleman2022Line_line_one_away_full_0` | one robot knowing `d` and `u` captures a target moving away (survey ratio `(3-u)/(1-u)`) | PROVED — 11 Nov 2026 (G7): the survey's ratio is restored (`RClaimAt`, `Model.realParam`) and proved exactly (`Rows.obligation_Coleman2022Line_line_one_away_full_0`, `away_full_upper (turn at `d/(1-u)`)`). Before: PROVED (GENERATOR LOST THE BOUND). |
| 4 | `line-one-toward-full` | `obligation_Coleman2022Line_line_one_toward_full_0` | one robot knowing `d` and `u` captures a target moving toward the origin (survey ratio `(3+u)/(1+u)` / `1+1/u`) | PROVED — 11 Nov 2026 (G7): the survey's ratio is restored (`RClaimAt`, `Model.realParam`) and proved exactly (`Rows.obligation_Coleman2022Line_line_one_toward_full_0`, `toward_full_upper (turn at `d/(1+u)` for `u ≤ 1`, wait for `u > 1`)`). Before: PROVED (GENERATOR LOST THE BOUND). |
| 5 | `line-one-toward-speed` | `obligation_Coleman2022Line_line_one_toward_speed_0` | one robot knowing `u` captures a target moving toward the origin (survey ratio `1+1/u` / `(3-u)²/(1+u)²`) | PROVED — 11 Nov 2026 (session 2): the restored ratio exactly, `1+1/u` for `u ≥ 1/3`, `(3-u)²/(1+u)²` below (`Rows.obligation_Coleman2022Line_line_one_toward_speed_0` in `Strategies.lean`, `toward_speed_zigzag_upper`: the zigzag with expansion `2(1-u)/(1+u)`; a target that crosses the origin before the robot's excursion on its side is met by the end of the robot's excursion on the other side; waiting for `u ≥ 1/3`). Before: STATED ONLY (G7; old proof `_weakened`). |
| 6 | `line-one-away-distance` | `obligation_Coleman2022Line_line_one_away_distance_0` | one robot knowing `d` captures a target moving away (survey ratio `5` / `1+16 log²(1/(1-u))/(1-u)⁴`) | PROVED — 11 Nov 2026 (session 2): the restored ratio exactly, `5` for `u ≤ 1/2`, `1 + 16 log₂²(1/(1-u))/(1-u)⁴` above (`Rows.obligation_Coleman2022Line_line_one_away_distance_0` in `Strategies.lean`, `away_distance_guess_upper`: [Coleman2022Line, Algorithm 5] with `f_j = 2^j` — round `i` guesses the speed `1 - 2^{-2^i}`; ratio `≤ 1 + τ_{i+1}`, `τ_1 = 4`, `1 + τ_{i+1} ≤ (5/4)·2^i·2^{2^{i+1}} ≤ (5/2) log₂M·M⁴`). Before: STATED ONLY (G7; old proof `_weakened`). |
| 7 | `line-one-away-distance` | `obligation_Coleman2024Linear_line_one_away_distance_1` | same variant, the improved ratio `9` / `56.18 (1-u)^{-4+…}` | PROVED (`ColemanAway.Rows.obligation_Coleman2024Linear_line_one_away_distance_1`) — 15 Nov 2026: hub task 6, accepted 15 Nov 2026 on the user's instruction (accepting commit pending); the theorem states the generated row over the generated model, axioms propext, Classical.choice, Quot.sound. Before: STATED ONLY — 11 Nov 2026 (G7): the survey's ratio is restored in the real parameters (`RClaimAt`, see §5); the capture strategy does not meet it. The old proof… |
| 8 | `line-one-away-distance` | `open_line_one_away_distance_moving_target_search_0` | open question: the lower-order terms of the exponent | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`; `Rows.open_line_one_away_distance_moving_target_search_0`) |
| 9 | `line-one-toward-distance` | `obligation_Coleman2022Line_line_one_toward_distance_0` | `RClaim … (RBound.atMost 3)`: one robot knowing `d` captures every target moving toward the origin within `3·opt` | PROVED (`Rows.obligation_Coleman2022Line_line_one_toward_distance_0`, by `toward_distance_upper`: walk for time `d` to one side, then turn [Coleman2022Line, Thm 14]) |
| 10 | `line-one-toward-distance` | `obligation_lb_Coleman2022Line_line_one_toward_distance_0` | `RNeedsAt … (0 < u) … 3`: on moving targets (u > 0; [Coleman2022Line] §1.1, Thm 14), no strategy captures every such target within a ratio below `3` | PROVED (`RowsTowardDistanceMoving.obligation_lb_Coleman2022Line_line_one_toward_distance_0`) — hub task 7358, accepted 27 Dec 2026 (user session, 27 Dec 2026: finish more tasks on pipeline). Earlier: STATED ONLY — 2 Dec 2026 (hub task 283, item 3; `MOVING_LOWER`): the former proof (`toward_lower`, attained at the static target `u = 0`, `d = 1`) is outside C22's model, which has v > 0; a follow-up proves the row from Thm 14 (`v = ε/3`). Before: PROVED by `toward_lower`. |
| 11 | `line-one-toward-distance` | `obligation_optimal_time_line_one_toward_distance` | `RClaim … (RBound.exact 3) ∧ RNeedsAt … (0 < u) … 3` | PROVED (`RowsTowardDistanceMoving.obligation_optimal_time_line_one_toward_distance`) — hub task 7358, accepted 27 Dec 2026 (user session, 27 Dec 2026: finish more tasks on pipeline). Earlier: STATED ONLY — 2 Dec 2026 (hub task 283): upper half proved by `toward_distance_upper`; lower half as row 10. Before: PROVED (`Rows.obligation_optimal_time_line_one_toward_distance`). |
| 12 | `line-one-away-none` | `obligation_Coleman2022Line_line_one_away_none_0` | one robot knowing nothing captures a target moving away (survey bound grows with `d` and `1/(1-u)`) | PROVED (`AwayNoneBounds.coleman2022_away_none_upper`) — hub task 7300, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 3836c2f69); restated with the source's ratio for `M ≥ 5/4`. Caveat: the printed bound is false for `M ≤ 8/7` (`coleman2022_fails_small`) and open for `8/7 < M < 5/4`; the witness is Algorithm 2 of [Coleman2024Linear], not the paper's algorithm. Earlier: proved (GENERATOR LOST THE BOUND: only capture is stated) (`Rows.obligation_Coleman2022Line_line_one_away_none_0`, `away_claim_finite`)— 11 Nov 2026 (G7): unchanged; the ratio is not stated, by the reviewed reason of `REAL_PARAM_VARIANTS` (see §5). |
| 13 | `line-one-away-none` | `obligation_Coleman2024Linear_line_one_away_none_1` | same variant, the improved bound in `E = d/(1-u)` | PROVED (`ColemanAway.Rows.obligation_Coleman2024Linear_line_one_away_none_1`) — 15 Nov 2026: hub task 6, accepted 15 Nov 2026 on the user's instruction (accepting commit pending); the theorem states the generated row over the generated model, axioms propext, Classical.choice, Quot.sound. Before: STATED ONLY — 11 Nov 2026 (G7): the survey's ratio is restored in the real parameters (`RClaimAt`, see §5); the capture strategy does not meet it. The old proof… |
| 14 | `line-one-away-none` | `open_line_one_away_none_moving_target_search_0` | open question: tight bounds when neither `d` nor `u` is known | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`; `Rows.open_line_one_away_none_moving_target_search_0`) |
| 15 | `line-one-toward-none` | `obligation_Coleman2022Line_line_one_toward_none_0` | one robot knowing nothing captures a target moving toward the origin (survey ratio `1+1/u`) | PROVED — 11 Nov 2026 (G7): the survey's ratio is restored (`RClaimAt`, `Model.realParam`) and proved exactly (`Rows.obligation_Coleman2022Line_line_one_toward_none_0`, `toward_none_upper (waiting at the origin, ratio exactly `1+1/u` on `u > 0`)`). Before: PROVED (GENERATOR LOST THE BOUND). |
| 16 | `line-two-f2f-away-full` | `obligation_Jawhar2026Linear_line_two_f2f_away_full_0` | two face-to-face robots knowing `d`, `u` capture a target moving away (survey ratio `(3-u)/(1-u)`) | PROVED — 11 Nov 2026 (G7): the survey's ratio is restored (`RClaimAt`, `Model.realParam`) and proved exactly (`Rows.obligation_Jawhar2026Linear_line_two_f2f_away_full_0`, `away_full_upper`). Before: PROVED (GENERATOR LOST THE BOUND). |
| 17 | `line-two-f2f-toward-full` | `obligation_Jawhar2026Linear_line_two_f2f_toward_full_0` | two face-to-face robots knowing `d`, `u` capture a target moving toward the origin | PROVED — 11 Nov 2026 (G7): the survey's ratio is restored (`RClaimAt`, `Model.realParam`) and proved exactly (`Rows.obligation_Jawhar2026Linear_line_two_f2f_toward_full_0`, `toward_full_upper`). Before: PROVED (GENERATOR LOST THE BOUND). |
| 18 | `line-two-f2f-away-speed` | `obligation_Jawhar2026Linear_line_two_f2f_away_speed_0` | two face-to-face robots knowing `u` capture a target moving away (survey ratio `(3+u)²/(1-u)²`) | PROVED — 11 Nov 2026: the restored ratio `(3+u)²/(1-u)²` exactly (`Rows.obligation_Jawhar2026Linear_line_two_f2f_away_speed_0` in `Strategies.lean`, `away_speed_fetch_upper`: [Jawhar2026Linear, Algorithm 5] — walk apart at `(3u+1)/(3+u)`, the finder fetches the other robot, capture at `(3+u)²/(1-u)²·d/(1-u)`; adaptive, face-to-face causality by `lineTwo_admissible`). Before: STATED ONLY (G7; old proof `_weakened`). |
| 19 | `line-two-f2f-away-speed` | `open_line_two_f2f_away_speed_moving_target_search_0` | open question: is `(3+u)²/(1-u)²` optimal for two face-to-face robots? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`; `Rows.open_line_two_f2f_away_speed_moving_target_search_0`) |
| 20 | `line-two-f2f-toward-speed` | `obligation_Jawhar2026Linear_line_two_f2f_toward_speed_0` | two face-to-face robots knowing `u` capture a target moving toward the origin | PROVED — 11 Nov 2026: exactly `(3-u)²/(1+u)²` for `u < 1/3`, `1+1/u` above (`Rows.obligation_Jawhar2026Linear_line_two_f2f_toward_speed_0` in `Strategies.lean`, `toward_speed_fetch_upper`: the walk-apart-and-fetch strategy with the signed speed `-u` [Jawhar2026Linear, Algorithm 7], waiting at the origin for `u ≥ 1/3` [Algorithm 3]). Before: STATED ONLY (G7; old proof `_weakened`). |
| 21 | `line-two-f2f-away-distance` | `obligation_Jawhar2026Linear_line_two_f2f_away_distance_0` | two face-to-face robots knowing `d` capture a target moving away (survey `O(M⁸ log² M)`) | PROVED — 11 Nov 2026: `∃ C`, ratio `≤ C·max 1 (M⁸ log² M)`, `M = 1/(1-u)`, with `C = 256·81` (`Rows.obligation_Jawhar2026Linear_line_two_f2f_away_distance_0` in `Strategies.lean`, `away_distance_excursion_upper`): not the source's algorithm — mirrored excursions of lengths `d·2^(2^k)`, both robots back at the origin at the end of the first excursion in which the target was met, then both run it down; ratio `a_K² - 1 ≤ 256 M⁴`. Before: STATED ONLY (G7; old proof `_weakened`). |
| 22 | `line-two-f2f-toward-distance` | `obligation_Jawhar2026Linear_line_two_f2f_toward_distance_0` | `RClaim … (RBound.atMost 3)` for two face-to-face robots knowing `d` | PROVED (`Rows.obligation_Jawhar2026Linear_line_two_f2f_toward_distance_0`, `toward_distance_upper`: both robots walk together [Jawhar2026Linear, Thm 4.3]) |
| 23 | `line-two-f2f-toward-distance` | `obligation_lb_Jawhar2026Linear_line_two_f2f_toward_distance_0` | `RNeeds 3` for two face-to-face robots | PROVED (`Rows.obligation_lb_Jawhar2026Linear_line_two_f2f_toward_distance_0`, `toward_lower`; solver: row 22) |
| 24 | `line-two-f2f-toward-distance` | `obligation_optimal_time_line_two_f2f_toward_distance` | `RClaim … (RBound.exact 3) ∧ RNeeds 3` | PROVED (`Rows.obligation_optimal_time_line_two_f2f_toward_distance`) |
| 25 | `line-two-f2f-away-none` | `obligation_Jawhar2026Linear_line_two_f2f_away_none_0` | two face-to-face robots knowing nothing capture a target moving away | PROVED (`AwayNoneBounds.jawhar2026_away_none_upper`) — hub task 7300, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 3836c2f69); restated with the source's ratio on every instance. Caveat: logarithms to base 2, from the paper's proof; the witness is Algorithm 2 of [Coleman2024Linear] with both robots together, not the paper's Algorithm 10. Earlier: proved (GENERATOR LOST THE BOUND: only capture is stated) (`Rows.obligation_Jawhar2026Linear_line_two_f2f_away_none_0`, `away_claim_finite`)— 11 Nov 2026 (G7): unchanged; the ratio is not stated, by the reviewed reason of `REAL_PARAM_VARIANTS` (see §5). |
| 26 | `line-two-f2f-toward-none` | `obligation_Jawhar2026Linear_line_two_f2f_toward_none_0` | two face-to-face robots knowing nothing capture a target moving toward the origin | PROVED — 11 Nov 2026 (G7): the survey's ratio is restored (`RClaimAt`, `Model.realParam`) and proved exactly (`Rows.obligation_Jawhar2026Linear_line_two_f2f_toward_none_0`, `toward_none_upper`). Before: PROVED (GENERATOR LOST THE BOUND). |
| 27 | `line-two-sr-away-speed` | `obligation_Jawhar2025Linear_line_two_sr_away_speed_0` | a sender and a receiver knowing `u` capture a target moving away (survey ratio `(√(u²-2u+2)+1)/(√(u²-2u+2)-1)`) | PROVED — 11 Nov 2026: exactly `(√(u²-2u+2)+1)/(√(u²-2u+2)-1)` (`Rows.obligation_Jawhar2025Linear_line_two_sr_away_speed_0` in `Strategies.lean`, `away_speed_sr_upper`: [Jawhar2025Linear, Algorithm 3, Theorem 4] — sender at `√(u²-2u+2)-(1-u)`, receiver at unit speed; the sender that meets the target tells the receiver, the receiver that meets it fetches the sender; both cases capture at `d(q+1)²/(1-u)³`). Before: STATED ONLY (G7; old proof `_weakened`). |
| 28 | `line-two-sr-away-speed` | `open_line_two_sr_away_speed_moving_target_search_0` | open question: is that ratio optimal for a sender and a receiver? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`; `Rows.open_line_two_sr_away_speed_moving_target_search_0`) |
| 29 | `line-two-sr-toward-speed` | `obligation_Jawhar2025Linear_line_two_sr_toward_speed_0` | a sender and a receiver knowing `u` capture a target moving toward the origin | PROVED — 11 Nov 2026: exactly `(√(u²+2u+2)+1)/(√(u²+2u+2)-1)` for `u ≤ 1/3`, `1+1/u` above (`Rows.obligation_Jawhar2025Linear_line_two_sr_toward_speed_0` in `Strategies.lean`, `toward_speed_sr_upper`: [Jawhar2025Linear, Algorithm 1, Theorem 1] with the signed speed `-u`, waiting [Theorem 3] for `u > 1/3`). Before: STATED ONLY (G7; old proof `_weakened`). |
| 30 | `line-two-sr-away-distance` | `obligation_Jawhar2025Linear_line_two_sr_away_distance_0` | a sender and a receiver knowing `d` capture a target moving away (survey `1+O(M^{10/3} log M)`) | PROVED (`RowsLineTwoSrAwayDistance.obligation_Jawhar2025Linear_line_two_sr_away_distance_0`) — hub task 776, accepted 23 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 11 Nov 2026 (G7): the survey's ratio is restored in the real parameters (`RClaimAt`, see §5); the capture strategy does not meet it. The old proof is kept as `Rows.obligation_Jawhar2025Linear_line_two_sr_away_distance_0_weakened` (statement `Claim … Bound.finite`). Before: PROVED (GENERATOR LOST THE BOUND). |
| 31 | `line-two-sr-toward-distance` | `obligation_Jawhar2025Linear_line_two_sr_toward_distance_0` | `RClaim … (RBound.atMost 3)` for a sender and a receiver knowing `d` | PROVED (`Rows.obligation_Jawhar2025Linear_line_two_sr_toward_distance_0`, `toward_distance_upper`) |
| 32 | `line-two-sr-toward-distance` | `obligation_lb_Jawhar2025Linear_line_two_sr_toward_distance_0` | `RNeeds 3` for a sender and a receiver | PROVED (`Rows.obligation_lb_Jawhar2025Linear_line_two_sr_toward_distance_0`, `toward_lower`; solver: row 31) |
| 33 | `line-two-sr-toward-distance` | `obligation_optimal_time_line_two_sr_toward_distance` | `RClaim … (RBound.exact 3) ∧ RNeeds 3` | PROVED (`Rows.obligation_optimal_time_line_two_sr_toward_distance`) |
| 34 | `line-two-sr-away-none` | `obligation_Jawhar2025Linear_line_two_sr_away_none_0` | a sender and a receiver knowing nothing capture a target moving away | PROVED — 11 Nov 2026: `∃ C`, ratio `≤ 1 + C·max 1 (N^(16/3) log N (log log N)^(3/2))`, `N = max(d, 1/(1-u))`, with `C = 625·27⁴` (`Rows.obligation_Jawhar2025Linear_line_two_sr_away_none_0` in `Strategies.lean`, `away_none_excursion_upper`): not the source's algorithm — mirrored excursions of lengths `2^(2^k)`, as in row 21; ratio `≤ 625 N⁴`. Before: STATED ONLY (G7; old proof `_weakened`). |
| 35 | `line-two-sr-toward-none` | `obligation_Jawhar2025Linear_line_two_sr_toward_none_0` | a sender and a receiver knowing nothing capture a target moving toward the origin | PROVED — 11 Nov 2026 (G7): the survey's ratio is restored (`RClaimAt`, `Model.realParam`) and proved exactly (`Rows.obligation_Jawhar2025Linear_line_two_sr_toward_none_0`, `toward_none_upper`). Before: PROVED (GENERATOR LOST THE BOUND). |
| 36 | `rays-two-f2f-away-speed` | `obligation_Jawhar2026Capturing_rays_two_f2f_away_speed_0` | two face-to-face robots on `m` rays knowing `u` capture a target moving away | PROVED — 11 Nov 2026 (session 4): exactly the survey's `1 + (m+2)^((m+2)/2)(1+u)^(m/2)/(m^(m/2)(1-u)^((m+2)/2))` for every even `m` (`RaysTwo.Rows.obligation_Jawhar2026Capturing_rays_two_f2f_away_speed_0` in `RaysTwo.lean`, `rays_speed_upper`): [Jawhar2026Capturing, Algorithm 1, Theorem 2.1] as paired excursions — at excursion `j` robot `i` goes out on ray `(2j+i) mod m` to `q^j`, `q = (n+1)(1+u)/(n(1-u))`, `n = m/2`; at the end of the first excursion on the target's ray that reaches it, both meet at the origin and run it down; the previous visit `n` excursions earlier missed, so the ratio is `≤ 1 + 2n q^(n+1)/(1+u)`, which is the survey's formula. Before: STATED ONLY — 11 Nov 2026 (G7): the survey's ratio is restored in the real parameters (`RClaimAt`, see §5); the capture strategy does not meet it. The old proof is kept as `Rows.obligation_Jawhar2026Capturing_rays_two_f2f_away_speed_0_weakened` (statement `Claim … Bound.finite`). Before: PROVED (GENERATOR LOST THE BOUND). |
| 37 | `rays-two-f2f-away-distance` | `obligation_Jawhar2026Capturing_rays_two_f2f_away_distance_0` | the same, `d` known | PROVED — 11 Nov 2026 (session 4): `∃ C : ℕ → ℝ`, ratio `≤ 1 + C(m)·max 1 (M^(2^((m+2)/2)) log² M)` for even `m`, `C(m) = 16^(2^⌈m/2⌉)·3^(2^(⌈m/2⌉+1))` (`RaysTwo.Rows.obligation_Jawhar2026Capturing_rays_two_f2f_away_distance_0`, `rays_distance_upper`): not the source's algorithm — paired excursions on the `m` rays with ends `d(a_j - 2)`, `a_j = 2^(2^j)`; ratio `≤ 16^(2^(m/2)) M^(2^(m/2+1))`. Before: STATED ONLY — 11 Nov 2026 **11 Nov 2026 (fix queue, `o_const_of` of `REAL_PARAM_VARIANTS` in `scripts/formalize.py`):** the O-constant now depends on the number of rays: `∃ C : ℕ → ℝ, RClaimAt … C (M.edges w) * max 1 (…)` (one algorithm for every `m`, the constant read at the instance's `m`). The old `∃ C : ℝ` (chosen before `m`) was false for large `m`: the source's proof of Theorem 2.2 ends with `CR ≤ 1 + u^{2^{(m+2)/2}}·4^{r+m/2}` (a hidden factor `4^{m/2}`) and two robots on `m` rays need the ratio `m` (Lemma 4.1), while at `u = 0`, `d = 1` the bracket is `≤ 1` (`proof/moving-target-strategies.md`, finding on the rays rows). Still STATED ONLY. Earlier: STATED ONLY — 11 Nov 2026 (G7): the survey's ratio is restored in the real parameters (`RClaimAt`, see §5); the capture strategy does not meet it. The old proof is kept as `Rows.obligation_Jawhar2026Capturing_rays_two_f2f_away_distance_0_weakened` (statement `Claim … Bound.finite`). Before: PROVED (GENERATOR LOST THE BOUND). |
| 38 | `rays-two-f2f-away-none` | `obligation_Jawhar2026Capturing_rays_two_f2f_away_none_0` | the same, nothing known | PROVED — 11 Nov 2026 (session 4): `∃ C : ℕ → ℝ`, ratio `≤ 1 + C(m)·max 1 (N^(2^((m+4)/2)) log² N log log N)` for even `m` (`RaysTwo.Rows.obligation_Jawhar2026Capturing_rays_two_f2f_away_none_0`, `rays_none_even_upper`): paired excursions with ends `a_j - 2`; ratio `≤ 1 + 25^(2^(m/2)) N^(2^(m/2+1))`. Before: STATED ONLY — 11 Nov 2026 **11 Nov 2026 (fix queue, `o_const_of` of `REAL_PARAM_VARIANTS` in `scripts/formalize.py`):** the O-constant now depends on the number of rays: `∃ C : ℕ → ℝ, RClaimAt … C (M.edges w) * max 1 (…)` (one algorithm for every `m`, the constant read at the instance's `m`). The old `∃ C : ℝ` (chosen before `m`) was false for large `m`: the source's proof of Theorem 2.2 ends with `CR ≤ 1 + u^{2^{(m+2)/2}}·4^{r+m/2}` (a hidden factor `4^{m/2}`) and two robots on `m` rays need the ratio `m` (Lemma 4.1), while at `u = 0`, `d = 1` the bracket is `≤ 1` (`proof/moving-target-strategies.md`, finding on the rays rows). Still STATED ONLY. Earlier: STATED ONLY — 11 Nov 2026 (G7): the survey's ratio is restored in the real parameters (`RClaimAt`, see §5); the capture strategy does not meet it. The old proof is kept as `Rows.obligation_Jawhar2026Capturing_rays_two_f2f_away_none_0_weakened` (statement `Claim … Bound.finite`). Before: PROVED (GENERATOR LOST THE BOUND). |
| 39 | `rays-two-sr-away-speed` | `obligation_Jawhar2026Capturing_rays_two_sr_away_speed_0` | a sender and a receiver on `m` rays knowing `u` capture a target moving away | STATED ONLY — hub task 288 (25 Nov 2026), amended verdict: the advertised ratio is stated for odd `m`, and the source's analysis does not establish it ([Jawhar2026Capturing], Theorem 3.2, §3.1, p. 8). The source's Algorithm 4 does not meet the stated ratio: for `m = 3`, `u = 0`, `a = 2` (the paper's choice) a target on ray 1 just beyond `a^(j-2)` is missed by the receiver at excursion `j-2` and found by the sender at excursion `j`; the receiver turns back and the capture ratio is `3 + E_j/d → 11` (e.g. `j = 7`: `350/32 ≈ 10.94`), above the stated `10`; the proof of Theorem 3.2 drops the `1` of `(d + 2t₁ - E_j)/d` and the general analysis gives `1 + 2/(1-u) + 2n Q^(n+1)/(1-u)`, `m = 2n+1`, `Q = (n+1)(1+u)/(n(1-u))`, larger than the survey's `2/(1-u) + 2n(1+u²)Q^(n+1)/((1+u)(1-u))` for every `u`. No lower bound refutes the statement (known: `4+2√2` at `m = 3`), so it stays STATED ONLY (`proof/moving-target-strategies.md`, session 4). Before: STATED ONLY — 11 Nov 2026 (G7): the survey's ratio is restored in the real parameters (`RClaimAt`, see §5); the capture strategy does not meet it. The old proof is kept as `Rows.obligation_Jawhar2026Capturing_rays_two_sr_away_speed_0_weakened` (statement `Claim … Bound.finite`). Before: PROVED (GENERATOR LOST THE BOUND). |
| 40 | `rays-two-sr-away-speed` | `obligation_lb_Jawhar2026Capturing_rays_two_sr_away_speed_0` | for every admitted number `m` of rays, the worst-case real competitive ratio is at least `m`; a static target at distance 1 witnesses the bound (speed `u` known) | PROVED — 25 Nov 2026 (hub task 288): `RaysLowerM.Rows.obligation_lb_Jawhar2026Capturing_rays_two_sr_away_speed_0` in `RaysLowerM.lean`, now through `rays_two_lower_real` (`RNeedsAt.of_attained` of `rays_two_lower_attained`): the `RNeedsAt` reading of Lemma 4.1 on the real ratio. Originally proved 11 Nov 2026 (session 4) over the old ceiling statement (`rays_two_lower`, any knowledge and communication): the `m` static targets at distance `1`, one per ray, look the same to the robots; in the run of the ray met last, the robots stand on the point of every ray, and both on the last one at the capture; a robot visiting `j` such points needs `2j - 1` (crossing lemma), so the capture takes `≥ m` while `opt = 1`. Before: PROVED (`Rows.obligation_lb_Jawhar2026Capturing_rays_two_sr_away_speed_0`) — hub task 288, accepted 25 Nov 2026 (coordinator acceptance 25 Nov 2026 after independent review (indep-288.md)). Earlier: STATED ONLY — 6 Nov 2026 (see §3, item 1). The generated statement changed (the one-instance defect, `PER_INSTANCE_UNIFORM`): before it asked for one instance, which the instance with the fewest rays met (the ratio is at least one), and its hypothesis ranged over the instances of another team. Before: STATED ONLY. |
| 41 | `rays-two-sr-away-speed` | `open_rays_two_sr_away_speed_moving_target_search_0` | open question: for even `m ≥ 4`, can a sender and a receiver beat two face-to-face robots? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`; `Rows.open_rays_two_sr_away_speed_moving_target_search_0`) |
| 42 | `rays-two-sr-away-distance` | `obligation_Jawhar2026Capturing_rays_two_sr_away_distance_0` | a sender and a receiver on `m` rays knowing `d` capture a target moving away | PROVED (`RowsRaysTwoSrAwayDistance.obligation_Jawhar2026Capturing_rays_two_sr_away_distance_0`) — exact bound statement; caveat: by a different strategy, not the source's Algorithm 5 — hub task 6092, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY — hub task 288 (25 Nov 2026), amended verdict: the row matches the advertised odd-`m` bound, and the source's analysis does not establish it ([Jawhar2026Capturing], Theorem 3.4, §3.3, p. 10). Paired excursions with doubly exponential depths give `O_m(M^(2^((m+3)/2)))` for odd `m` (the exponent of the f2f rows with `⌈m/2⌉` excursions per cycle), not the survey's `M^(2^((m+1)/2)+1) log² M`; with growth `a_{j+1} = a_j^α` the best exponent of this class is `min_α α^(h+1)/(α-1)`, `h = (m+1)/2` (`6.75 > 5` at `m = 3`, `9.48 > 9` at `m = 5`). The source's proof of Theorem 3.4 places the capture `(m-1)/2` rounds after the last missed round `r`, one round short of the `(m+1)/2` rounds a cycle takes (for even `m` the same scheme is given the exponent `2^((m+2)/2)` with `m/2` rounds per cycle). Neither proved nor refuted (`proof/moving-target-strategies.md`, session 4). Before: STATED ONLY — 11 Nov 2026 **11 Nov 2026 (fix queue, `o_const_of` of `REAL_PARAM_VARIANTS` in `scripts/formalize.py`):** the O-constant now depends on the number of rays: `∃ C : ℕ → ℝ, RClaimAt … C (M.edges w) * max 1 (…)` (one algorithm for every `m`, the constant read at the instance's `m`). The old `∃ C : ℝ` (chosen before `m`) was false for large `m`: the source's proof of Theorem 2.2 ends with `CR ≤ 1 + u^{2^{(m+2)/2}}·4^{r+m/2}` (a hidden factor `4^{m/2}`) and two robots on `m` rays need the ratio `m` (Lemma 4.1), while at `u = 0`, `d = 1` the bracket is `≤ 1` (`proof/moving-target-strategies.md`, finding on the rays rows). Still STATED ONLY. Earlier: STATED ONLY — 11 Nov 2026 (G7): the survey's ratio is restored in the real parameters (`RClaimAt`, see §5); the capture strategy does not meet it. The old proof is kept as `Rows.obligation_Jawhar2026Capturing_rays_two_sr_away_distance_0_weakened` (statement `Claim … Bound.finite`). Before: PROVED (GENERATOR LOST THE BOUND). |
| 43 | `rays-two-sr-away-distance` | `obligation_lb_Jawhar2026Capturing_rays_two_sr_away_distance_0` | for every admitted number `m` of rays, the worst-case real competitive ratio is at least `m`; a static target at distance 1 witnesses the bound (distance `d` known) | PROVED — 25 Nov 2026 (hub task 288): `RaysLowerM.Rows.obligation_lb_Jawhar2026Capturing_rays_two_sr_away_distance_0` in `RaysLowerM.lean`, now through `rays_two_lower_real` (`RNeedsAt.of_attained` of `rays_two_lower_attained`): the `RNeedsAt` reading of Lemma 4.1 on the real ratio. Originally proved 11 Nov 2026 (session 4) over the old ceiling statement (`rays_two_lower`, as row 40). Before: PROVED (`Rows.obligation_lb_Jawhar2026Capturing_rays_two_sr_away_distance_0`) — hub task 288, accepted 25 Nov 2026 (coordinator acceptance 25 Nov 2026 after independent review (indep-288.md)). Earlier: STATED ONLY — 6 Nov 2026 (see §3, item 1). The generated statement changed as in row 40. Before: STATED ONLY. |
| 44 | `rays-two-sr-away-none` | `obligation_Jawhar2026Capturing_rays_two_sr_away_none_0` | a sender and a receiver on `m` rays knowing nothing capture a target moving away | PROVED — 11 Nov 2026 (session 4): `∃ C : ℕ → ℝ`, ratio `≤ C(m) max 1 M + C(m) max 1 ((log log N/(d(1-u))) log² N N^(2^((m+3)/2)))` for odd `m` (`RaysTwo.Rows.obligation_Jawhar2026Capturing_rays_two_sr_away_none_0`, `rays_none_odd_upper`): paired excursions with ends `a_j - 2` (face-to-face suffices); ratio `≤ 1 + 25^(2^((m+1)/2)) N^(2^((m+3)/2))/d`. Before: STATED ONLY — 11 Nov 2026 **11 Nov 2026 (fix queue, `o_const_of` of `REAL_PARAM_VARIANTS` in `scripts/formalize.py`):** the O-constant now depends on the number of rays: `∃ C : ℕ → ℝ, RClaimAt … C (M.edges w) * max 1 (…)` (one algorithm for every `m`, the constant read at the instance's `m`). The old `∃ C : ℝ` (chosen before `m`) was false for large `m`: the source's proof of Theorem 2.2 ends with `CR ≤ 1 + u^{2^{(m+2)/2}}·4^{r+m/2}` (a hidden factor `4^{m/2}`) and two robots on `m` rays need the ratio `m` (Lemma 4.1), while at `u = 0`, `d = 1` the bracket is `≤ 1` (`proof/moving-target-strategies.md`, finding on the rays rows). Still STATED ONLY. Earlier: STATED ONLY — 11 Nov 2026 (G7): the survey's ratio is restored in the real parameters (`RClaimAt`, see §5); the capture strategy does not meet it. The old proof is kept as `Rows.obligation_Jawhar2026Capturing_rays_two_sr_away_none_0_weakened` (statement `Claim … Bound.finite`). Before: PROVED (GENERATOR LOST THE BOUND). |
| 45 | `line-one-away-speed` | `obligation_lb_Alpern2003Theory_line_one_away_speed_0` | `RNeedsAt`: for every `u`, ratio at least `(3+u)²/(1-u)²` (one robot, `u` known) | PROVED — 11 Nov 2026 (session 3): `Rows.obligation_lb_Alpern2003Theory_line_one_away_speed_0` in `AlpernLower.lean` (`away_lower_alpern`): for every speed `u`, every capturing strategy has targets (adversary's side and distance) with ratio `≥ (3+u)²/(1-u)² - ε`. Proof: the common trajectory of a far reference run (`first_meeting`), alternating maximal levels `a_k` with `(1-u)T_k ≥ a_k + a_{k+1} + (1+u)T_{k+1}` and `a_k + a_{k+1} + (1+u)T_k ≤ ρ a_{k+1}`, and Gal's lemma with weights `c = (1+u)/(1-u)` (no fixed point exactly when `ρ < 1 + 4c(c+1) = (3+u)²/(1-u)²`). Solver (non-vacuity): row 1. Before: STATED ONLY. |
| 46 | `line-one-away-speed` | `obligation_optimal_time_line_one_away_speed` | `RClaimAt (3+u)²/(1-u)²` ∧ `RNeedsAt` of the same | PROVED — 11 Nov 2026 (session 3): `Rows.obligation_optimal_time_line_one_away_speed` in `AlpernLower.lean`: `away_speed_zigzag_upper` (row 1) and `away_lower_alpern` (row 45). Before: STATED ONLY. |
| 47 | `line-one-away-full` | `obligation_lb_Coleman2022Line_line_one_away_full_0` | `RNeedsAt`: for every `u`, ratio at least `(3-u)/(1-u)` | PROVED — 11 Nov 2026 (G7): new row (`Rows.obligation_lb_Coleman2022Line_line_one_away_full_0`, `away_lower`) |
| 48 | `line-one-away-full` | `obligation_optimal_time_line_one_away_full` | `RClaimAt (3-u)/(1-u)` ∧ `RNeedsAt (3-u)/(1-u)` | PROVED — 11 Nov 2026 (G7): new row (`Rows.obligation_optimal_time_line_one_away_full`, `away_full_upper, away_lower`) |
| 49 | `line-one-toward-full` | `obligation_lb_Coleman2022Line_line_one_toward_full_0` | `RNeedsAt`: `(3+u)/(1+u)` for `u ≤ 1`, `1+1/u` for `u ≥ 1` | PROVED — 11 Nov 2026: `Rows.obligation_lb_Coleman2022Line_line_one_toward_full_0` (`toward_lower_piecewise`: the first-meeting argument, [Coleman2022Line, Theorems 3, 4]). Before: STATED ONLY (new row of 11 Nov) |
| 50 | `line-one-toward-full` | `obligation_optimal_time_line_one_toward_full` | `RClaimAt` ∧ `RNeedsAt` of that piecewise ratio | PROVED — 11 Nov 2026: `Rows.obligation_optimal_time_line_one_toward_full` (`toward_full_upper, toward_lower_piecewise`: the first-meeting argument, [Coleman2022Line, Theorems 3, 4]). Before: STATED ONLY (new row of 11 Nov) |
| 51 | `line-one-toward-speed` | `obligation_lb_Coleman2022Line_line_one_toward_speed_0` | `RNeedsAt`: `1+1/u` for `u ≥ 1/3`, `(3-u)²/(1+u)²` below | PROVED — 11 Nov 2026 | `TowardSpeedLower.obligation_lb_Coleman2022Line_line_one_toward_speed_0` (`Survey/MovingTargetSearch/TowardSpeedLower.lean`), exactly as generated, for every speed `u ≥ 0`: [Coleman2022Line] Theorem 9 with the `lim inf` replaced by a backward iteration — a robot at `σx(s) = D` forces the target at `d' = k(s+D)` on the other side (`k = 1/(ρ'−1)`) to have been met before `s`, and the ratio `D'/τ` gains `δ > 0` (`toward_Q_ge`: `Q(θ) = k(1+θ)² + θ² − (1−v)θ − v ≥ δ`, by `k > v` for `u ≥ 1/3` and the negative discriminant for `u < 1/3`; one step is contradictory for `u ≥ 1`); glue as `away_lower_alpern` (`first_meeting`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Earlier: STATED ONLY — 11 Nov 2026 (G7): new row |
| 52 | `line-one-toward-speed` | `obligation_optimal_time_line_one_toward_speed` | `RClaimAt` ∧ `RNeedsAt` of that piecewise ratio | PROVED — 11 Nov 2026 | `TowardSpeedLower.obligation_optimal_time_line_one_toward_speed` (`Survey/MovingTargetSearch/TowardSpeedLower.lean`), exactly as generated, for every speed `u ≥ 0`: [Coleman2022Line] Theorem 9 with the `lim inf` replaced by a backward iteration — a robot at `σx(s) = D` forces the target at `d' = k(s+D)` on the other side (`k = 1/(ρ'−1)`) to have been met before `s`, and the ratio `D'/τ` gains `δ > 0` (`toward_Q_ge`: `Q(θ) = k(1+θ)² + θ² − (1−v)θ − v ≥ δ`, by `k > v` for `u ≥ 1/3` and the negative discriminant for `u < 1/3`; one step is contradictory for `u ≥ 1`); glue as `away_lower_alpern` (`first_meeting`). Upper half: `Rows.obligation_Coleman2022Line_line_one_toward_speed_0` (`toward_speed_zigzag_upper`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Earlier: STATED ONLY — 11 Nov 2026 (G7): new row |
| 53 | `line-one-away-distance` | `obligation_lb_Coleman2022Line_line_one_away_distance_1` | `RNeedsAt (3-u)/(1-u)` | PROVED — 11 Nov 2026 (G7): new row (`Rows.obligation_lb_Coleman2022Line_line_one_away_distance_1`, `away_lower`) |
| 54 | `line-one-away-none` | `obligation_lb_Alpern2003Theory_line_one_away_none_1` | `RNeedsAt (3+u)²/(1-u)²` | PROVED — 11 Nov 2026 (session 3): `Rows.obligation_lb_Alpern2003Theory_line_one_away_none_1` in `AlpernLower.lean` (`away_lower_alpern`, the same proof: it only needs instances with the same speed to look the same before the first meeting, which holds a fortiori when the robot knows nothing). Solver (non-vacuity): row 12 (`away_claim_finite`). Before: STATED ONLY. |
| 55 | `line-one-away-none` | `obligation_lb_Coleman2022Line_line_one_away_none_2` | `RNeedsAt (3-u)/(1-u)` | PROVED — 11 Nov 2026 (G7): new row (`Rows.obligation_lb_Coleman2022Line_line_one_away_none_2`, `away_lower`) |
| 56 | `line-one-toward-none` | `obligation_lb_Coleman2022Line_line_one_toward_none_0` | `RNeedsAt 1+1/u` on `u > 0` | STATED ONLY — 11 Nov 2026 (cheap-rows lane): **true as restated, for a degenerate reason** — the speed is chosen after `ε` and unbounded, every claimed ratio is at least `1` (`TowardNoneDegenerate.one_le_cost`: no capture before `d/(1+u)`), and at `u = 1/ε` the bound is `1`; so every strategy satisfies it (`TowardNoneDegenerate.degenerate_lb`, here `TowardNoneDegenerate.lb_Coleman2022Line_line_one_toward_none_0_degenerate`). Not booked; fix (`∃ u₀ > 0` before `∀ ε`) in `proof/defect-queue-2026-11-11.md`, item 12. Earlier: STATED ONLY — 11 Nov 2026 **(fix queue: restated)**: the generator now reads the lower bound with the speed **chosen by the adversary from the algorithm** (`adversary` of `REAL_PARAM_VARIANTS`, `scripts/formalize.py`): every algorithm that meets the goal has, for every `ε > 0`, an admitted instance with `u > 0` whose ratio is at least `1 + 1/u - ε` (with the inhabitation guard) — [Coleman2022Line] Theorem 18 (a target at `-d` with `v = d/(t+d')` against a robot that waits `t` and goes `d'`), [Jawhar2026Linear] Theorem 5.3, [Jawhar2025Linear] Theorem 8. The legacy per-speed reading is false: `Refuted.not_legacy_lb_*` in `Strategies.lean` (`toward_none_lb_false`). Earlier: STATED ONLY — 11 Nov 2026: **false as generated** (the per-speed reading of `RNeedsAt`: `1+1/u` for every `u > 0`; [Coleman2022Line, Theorem 18] shows only that some speed, chosen from the strategy, is bad). Counterexample, checked: (legacy) `Refuted.not_obligation_lb_Coleman2022Line_line_one_toward_none_0` in `Strategies.lean` (`toward_none_lb_false`: the zigzag tuned to `u = 1/100` meets every target moving toward the origin and has ratio `≤ (3-1/100)²/(1+1/100)² < 9` at `u = 1/100`, below `101 - 1`). Fix for the generator lane: the bound is `∃`-speed (sup over the speed), not per speed. Before: STATED ONLY. |
| 57 | `line-one-toward-none` | `obligation_optimal_time_line_one_toward_none` | `RClaimAt` ∧ `RNeedsAt` of `1+1/u` on `u > 0` | STATED ONLY — 11 Nov 2026 (cheap-rows lane): **true as restated, for a degenerate reason** — the speed is chosen after `ε` and unbounded, every claimed ratio is at least `1` (`TowardNoneDegenerate.one_le_cost`: no capture before `d/(1+u)`), and at `u = 1/ε` the bound is `1`; so every strategy satisfies it (`TowardNoneDegenerate.degenerate_lb`, here `TowardNoneDegenerate.optimal_time_line_one_toward_none_degenerate`). Not booked; fix (`∃ u₀ > 0` before `∀ ε`) in `proof/defect-queue-2026-11-11.md`, item 12. Earlier: STATED ONLY — 11 Nov 2026 **(fix queue: restated)**: the generator now reads the lower bound with the speed **chosen by the adversary from the algorithm** (`adversary` of `REAL_PARAM_VARIANTS`, `scripts/formalize.py`): every algorithm that meets the goal has, for every `ε > 0`, an admitted instance with `u > 0` whose ratio is at least `1 + 1/u - ε` (with the inhabitation guard) — [Coleman2022Line] Theorem 18 (a target at `-d` with `v = d/(t+d')` against a robot that waits `t` and goes `d'`), [Jawhar2026Linear] Theorem 5.3, [Jawhar2025Linear] Theorem 8. The legacy per-speed reading is false: `Refuted.not_legacy_lb_*` in `Strategies.lean` (`toward_none_lb_false`). Earlier: STATED ONLY — 11 Nov 2026: **false as generated** (the per-speed reading of `RNeedsAt`: `1+1/u` for every `u > 0`; [Coleman2022Line, Theorem 18] shows only that some speed, chosen from the strategy, is bad). Counterexample, checked: (legacy) `Refuted.not_obligation_optimal_time_line_one_toward_none` in `Strategies.lean` (`toward_none_lb_false`: the zigzag tuned to `u = 1/100` meets every target moving toward the origin and has ratio `≤ (3-1/100)²/(1+1/100)² < 9` at `u = 1/100`, below `101 - 1`). Fix for the generator lane: the bound is `∃`-speed (sup over the speed), not per speed. Before: STATED ONLY. |
| 58 | `line-two-f2f-away-full` | `obligation_lb_Jawhar2026Linear_line_two_f2f_away_full_0` | `RNeedsAt (3-u)/(1-u)` | PROVED — 11 Nov 2026 (G7): new row (`Rows.obligation_lb_Jawhar2026Linear_line_two_f2f_away_full_0`, `away_lower`) |
| 59 | `line-two-f2f-away-full` | `obligation_optimal_time_line_two_f2f_away_full` | `RClaimAt` ∧ `RNeedsAt` of `(3-u)/(1-u)` | PROVED — 11 Nov 2026 (G7): new row (`Rows.obligation_optimal_time_line_two_f2f_away_full`, `away_full_upper, away_lower`) |
| 60 | `line-two-f2f-toward-full` | `obligation_lb_Jawhar2026Linear_line_two_f2f_toward_full_0` | `RNeedsAt` of the piecewise ratio `(3+u)/(1+u)` / `1+1/u` | PROVED — 11 Nov 2026: `Rows.obligation_lb_Jawhar2026Linear_line_two_f2f_toward_full_0` (`toward_lower_piecewise`: the first-meeting argument, [Coleman2022Line, Theorems 3, 4]). Before: STATED ONLY (new row of 11 Nov) |
| 61 | `line-two-f2f-toward-full` | `obligation_optimal_time_line_two_f2f_toward_full` | `RClaimAt` ∧ `RNeedsAt` of that ratio | PROVED — 11 Nov 2026: `Rows.obligation_optimal_time_line_two_f2f_toward_full` (`toward_full_upper, toward_lower_piecewise`: the first-meeting argument, [Coleman2022Line, Theorems 3, 4]). Before: STATED ONLY (new row of 11 Nov) |
| 62 | `line-two-f2f-away-speed` | `obligation_lb_Jawhar2026Linear_line_two_f2f_away_speed_0` | `RNeedsAt (3-u)/(1-u)` | PROVED — 11 Nov 2026 (G7): new row (`Rows.obligation_lb_Jawhar2026Linear_line_two_f2f_away_speed_0`, `away_lower`) |
| 63 | `line-two-f2f-toward-speed` | `obligation_lb_Jawhar2026Linear_line_two_f2f_toward_speed_0` | `RNeedsAt` of `(3+u)/(1+u)` / `1+1/u` | PROVED — 11 Nov 2026: `Rows.obligation_lb_Jawhar2026Linear_line_two_f2f_toward_speed_0` (`toward_lower_piecewise`: the first-meeting argument, [Coleman2022Line, Theorems 3, 4]). Before: STATED ONLY (new row of 11 Nov) |
| 64 | `line-two-f2f-away-distance` | `obligation_lb_Jawhar2026Linear_line_two_f2f_away_distance_0` | `RNeedsAt (3-u)/(1-u)` | PROVED — 11 Nov 2026 (G7): new row (`Rows.obligation_lb_Jawhar2026Linear_line_two_f2f_away_distance_0`, `away_lower`) |
| 65 | `line-two-f2f-toward-none` | `obligation_lb_Jawhar2026Linear_line_two_f2f_toward_none_0` | `RNeedsAt 1+1/u` on `u > 0` | STATED ONLY — 11 Nov 2026 (cheap-rows lane): **true as restated, for a degenerate reason** — the speed is chosen after `ε` and unbounded, every claimed ratio is at least `1` (`TowardNoneDegenerate.one_le_cost`: no capture before `d/(1+u)`), and at `u = 1/ε` the bound is `1`; so every strategy satisfies it (`TowardNoneDegenerate.degenerate_lb`, here `TowardNoneDegenerate.lb_Jawhar2026Linear_line_two_f2f_toward_none_0_degenerate`). Not booked; fix (`∃ u₀ > 0` before `∀ ε`) in `proof/defect-queue-2026-11-11.md`, item 12. Earlier: STATED ONLY — 11 Nov 2026 **(fix queue: restated)**: the generator now reads the lower bound with the speed **chosen by the adversary from the algorithm** (`adversary` of `REAL_PARAM_VARIANTS`, `scripts/formalize.py`): every algorithm that meets the goal has, for every `ε > 0`, an admitted instance with `u > 0` whose ratio is at least `1 + 1/u - ε` (with the inhabitation guard) — [Coleman2022Line] Theorem 18 (a target at `-d` with `v = d/(t+d')` against a robot that waits `t` and goes `d'`), [Jawhar2026Linear] Theorem 5.3, [Jawhar2025Linear] Theorem 8. The legacy per-speed reading is false: `Refuted.not_legacy_lb_*` in `Strategies.lean` (`toward_none_lb_false`). Earlier: STATED ONLY — 11 Nov 2026: **false as generated** (the per-speed reading of `RNeedsAt`: `1+1/u` for every `u > 0`; [Coleman2022Line, Theorem 18] shows only that some speed, chosen from the strategy, is bad). Counterexample, checked: (legacy) `Refuted.not_obligation_lb_Jawhar2026Linear_line_two_f2f_toward_none_0` in `Strategies.lean` (`toward_none_lb_false`: the zigzag tuned to `u = 1/100` meets every target moving toward the origin and has ratio `≤ (3-1/100)²/(1+1/100)² < 9` at `u = 1/100`, below `101 - 1`). Fix for the generator lane: the bound is `∃`-speed (sup over the speed), not per speed. Before: STATED ONLY. |
| 66 | `line-two-f2f-toward-none` | `obligation_optimal_time_line_two_f2f_toward_none` | `RClaimAt` ∧ `RNeedsAt` of `1+1/u` on `u > 0` | STATED ONLY — 11 Nov 2026 (cheap-rows lane): **true as restated, for a degenerate reason** — the speed is chosen after `ε` and unbounded, every claimed ratio is at least `1` (`TowardNoneDegenerate.one_le_cost`: no capture before `d/(1+u)`), and at `u = 1/ε` the bound is `1`; so every strategy satisfies it (`TowardNoneDegenerate.degenerate_lb`, here `TowardNoneDegenerate.optimal_time_line_two_f2f_toward_none_degenerate`). Not booked; fix (`∃ u₀ > 0` before `∀ ε`) in `proof/defect-queue-2026-11-11.md`, item 12. Earlier: STATED ONLY — 11 Nov 2026 **(fix queue: restated)**: the generator now reads the lower bound with the speed **chosen by the adversary from the algorithm** (`adversary` of `REAL_PARAM_VARIANTS`, `scripts/formalize.py`): every algorithm that meets the goal has, for every `ε > 0`, an admitted instance with `u > 0` whose ratio is at least `1 + 1/u - ε` (with the inhabitation guard) — [Coleman2022Line] Theorem 18 (a target at `-d` with `v = d/(t+d')` against a robot that waits `t` and goes `d'`), [Jawhar2026Linear] Theorem 5.3, [Jawhar2025Linear] Theorem 8. The legacy per-speed reading is false: `Refuted.not_legacy_lb_*` in `Strategies.lean` (`toward_none_lb_false`). Earlier: STATED ONLY — 11 Nov 2026: **false as generated** (the per-speed reading of `RNeedsAt`: `1+1/u` for every `u > 0`; [Coleman2022Line, Theorem 18] shows only that some speed, chosen from the strategy, is bad). Counterexample, checked: (legacy) `Refuted.not_obligation_optimal_time_line_two_f2f_toward_none` in `Strategies.lean` (`toward_none_lb_false`: the zigzag tuned to `u = 1/100` meets every target moving toward the origin and has ratio `≤ (3-1/100)²/(1+1/100)² < 9` at `u = 1/100`, below `101 - 1`). Fix for the generator lane: the bound is `∃`-speed (sup over the speed), not per speed. Before: STATED ONLY. |
| 67 | `line-two-sr-away-speed` | `obligation_lb_Czyzowicz2021GroupEvacuation_line_two_sr_away_speed_0` | `RNeedsAt 3+2√2` at `u = 0` | PROVED — 11 Nov 2026: exactly as generated, with a solver in the same model (`AwaySpeedSRLower.obligation_lb_Czyzowicz2021GroupEvacuation_line_two_sr_away_speed_0_nonvacuous`): at `u = 0` the runs on the static targets `x`, `|x| ≥ 1`, are sender/receiver evacuation runs (`EvacuationRows.LineSRLower.SRRuns`), and the deb lane's `SRRuns.ratio_ge` (Theorem 14 of [Czyzowicz2021GroupEvacuation]) gives `3 + 2√2`; the solver is Jawhar et al.'s strategy (row 27). The survey records no optimality row ("unknown" for `u > 0`). Before: STATED ONLY (G7). |
| 68 | `line-two-sr-away-distance` | `obligation_lb_Jawhar2025Linear_line_two_sr_away_distance_0` | `RNeedsAt 1+2/(1-u)` (= `(3-u)/(1-u)`) | PROVED — 11 Nov 2026 (G7): new row (`Rows.obligation_lb_Jawhar2025Linear_line_two_sr_away_distance_0`, `away_lower'`) |
| 69 | `line-two-sr-toward-none` | `obligation_lb_Jawhar2025Linear_line_two_sr_toward_none_0` | `RNeedsAt 1+1/u` on `u > 0` | STATED ONLY — 11 Nov 2026 (cheap-rows lane): **true as restated, for a degenerate reason** — the speed is chosen after `ε` and unbounded, every claimed ratio is at least `1` (`TowardNoneDegenerate.one_le_cost`: no capture before `d/(1+u)`), and at `u = 1/ε` the bound is `1`; so every strategy satisfies it (`TowardNoneDegenerate.degenerate_lb`, here `TowardNoneDegenerate.lb_Jawhar2025Linear_line_two_sr_toward_none_0_degenerate`). Not booked; fix (`∃ u₀ > 0` before `∀ ε`) in `proof/defect-queue-2026-11-11.md`, item 12. Earlier: STATED ONLY — 11 Nov 2026 **(fix queue: restated)**: the generator now reads the lower bound with the speed **chosen by the adversary from the algorithm** (`adversary` of `REAL_PARAM_VARIANTS`, `scripts/formalize.py`): every algorithm that meets the goal has, for every `ε > 0`, an admitted instance with `u > 0` whose ratio is at least `1 + 1/u - ε` (with the inhabitation guard) — [Coleman2022Line] Theorem 18 (a target at `-d` with `v = d/(t+d')` against a robot that waits `t` and goes `d'`), [Jawhar2026Linear] Theorem 5.3, [Jawhar2025Linear] Theorem 8. The legacy per-speed reading is false: `Refuted.not_legacy_lb_*` in `Strategies.lean` (`toward_none_lb_false`). Earlier: STATED ONLY — 11 Nov 2026: **false as generated** (the per-speed reading of `RNeedsAt`: `1+1/u` for every `u > 0`; [Coleman2022Line, Theorem 18] shows only that some speed, chosen from the strategy, is bad). Counterexample, checked: (legacy) `Refuted.not_obligation_lb_Jawhar2025Linear_line_two_sr_toward_none_0` in `Strategies.lean` (`toward_none_lb_false`: the zigzag tuned to `u = 1/100` meets every target moving toward the origin and has ratio `≤ (3-1/100)²/(1+1/100)² < 9` at `u = 1/100`, below `101 - 1`). Fix for the generator lane: the bound is `∃`-speed (sup over the speed), not per speed. Before: STATED ONLY. |
| 70 | `line-two-sr-toward-none` | `obligation_optimal_time_line_two_sr_toward_none` | `RClaimAt` ∧ `RNeedsAt` of `1+1/u` on `u > 0` | STATED ONLY — 11 Nov 2026 (cheap-rows lane): **true as restated, for a degenerate reason** — the speed is chosen after `ε` and unbounded, every claimed ratio is at least `1` (`TowardNoneDegenerate.one_le_cost`: no capture before `d/(1+u)`), and at `u = 1/ε` the bound is `1`; so every strategy satisfies it (`TowardNoneDegenerate.degenerate_lb`, here `TowardNoneDegenerate.optimal_time_line_two_sr_toward_none_degenerate`). Not booked; fix (`∃ u₀ > 0` before `∀ ε`) in `proof/defect-queue-2026-11-11.md`, item 12. Earlier: STATED ONLY — 11 Nov 2026 **(fix queue: restated)**: the generator now reads the lower bound with the speed **chosen by the adversary from the algorithm** (`adversary` of `REAL_PARAM_VARIANTS`, `scripts/formalize.py`): every algorithm that meets the goal has, for every `ε > 0`, an admitted instance with `u > 0` whose ratio is at least `1 + 1/u - ε` (with the inhabitation guard) — [Coleman2022Line] Theorem 18 (a target at `-d` with `v = d/(t+d')` against a robot that waits `t` and goes `d'`), [Jawhar2026Linear] Theorem 5.3, [Jawhar2025Linear] Theorem 8. The legacy per-speed reading is false: `Refuted.not_legacy_lb_*` in `Strategies.lean` (`toward_none_lb_false`). Earlier: STATED ONLY — 11 Nov 2026: **false as generated** (the per-speed reading of `RNeedsAt`: `1+1/u` for every `u > 0`; [Coleman2022Line, Theorem 18] shows only that some speed, chosen from the strategy, is bad). Counterexample, checked: (legacy) `Refuted.not_obligation_optimal_time_line_two_sr_toward_none` in `Strategies.lean` (`toward_none_lb_false`: the zigzag tuned to `u = 1/100` meets every target moving toward the origin and has ratio `≤ (3-1/100)²/(1+1/100)² < 9` at `u = 1/100`, below `101 - 1`). Fix for the generator lane: the bound is `∃`-speed (sup over the speed), not per speed. Before: STATED ONLY. |
| 71 | `rays-two-sr-away-speed` | `obligation_lb_Jawhar2026Capturing_rays_two_sr_away_speed_1` | `RNeedsAt (m-1)+2+2√2` at `u = 0`, for each `m` | STATED ONLY — 11 Nov 2026 (G7): new row, emitted since the bound is read in the real parameters |
| 72 | `line-one-away-distance` | `obligation_lb_Coleman2024Linear_line_one_away_distance_0` | `∀ ε > 0, RNotBigOAt` of `(1/(1-u))^{4-ε}` per value of `d` | PROVED (`RowsLineOneAwayDistance.obligation_lb_Coleman2024Linear_line_one_away_distance_0`) — hub task 6091, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY — 26 Nov 2026 (hub task 65 step 2b, coordinator): [Coleman2024Linear] Thm 1 p.5, verbatim from the approved preview (APPROVAL #65, shape `Framework/RealNotBigO.lean`) |
| 73 | `line-one-away-none` | `obligation_lb_Coleman2024Linear_line_one_away_none_0` | `∀ ε > 0, RNotBigOAt` of `(1/(1-u))^{4-ε}` per value of `d` | PROVED (`AwayNoneLower.obligation_lb_Coleman2024Linear_line_one_away_none_0`) — hub task 7359, accepted 27 Dec 2026 (user session, 27 Dec 2026: finish more tasks on pipeline). Earlier: STATED ONLY — 26 Nov 2026 (hub task 65 step 2b, coordinator): [Coleman2024Linear] Sec 1.3 p.4 and end of Sec 3 p.18 (Thm 1 p.5 extended to unknown `d`), verbatim from the approved preview |

**Why the 27 finite rows are only "restricted".** The generator could not read the ratios
(they are functions of `u`, of `d`, or of `m`), so it states `Claim … Bound.finite`: some
admissible strategy captures every target of the variant. That is exactly what is proved,
over the generated model, with an admissible solver that admits every instance (no
inhabitation-guard issue: the worlds of a variant all have the variant's team). It is far
weaker than the survey's ratio, hence the qualifier. Note that the capture strategies used are
deliberately simple and non-adaptive (doubling zigzag; smooth zigzags), not the papers'
algorithms.

**The 9 faithful rows.** The upper bound `3` (`toward_distance_upper`): the robots walk out
to `d` on ray `0` and come back (`turnPlan w t = d - |t - d|`); a target on ray `0` is met
at `d/(1+u)`, one on the other side at `3d/(1+u)` (`u ≤ 2`) or, if it is fast, crosses the
origin and is met at `d/(u-1)` (`u > 2`) — always within `3 · d/(1+u)`. The lower bound `3`
(`toward_lower_attained`, any knowledge, any communication, one or two robots): two static
targets at `±1` look the same to the robots until the first time `τ` some robot stands on
`+1` or `-1` (the set of such times is closed, so `τ` is attained; before `τ` causality forces
equal positions, and at `τ` by continuity); then `τ ≥ 1`, and in the other instance that robot
is at distance `2` from the target, which every robot must reach: capture `≥ 3 = 3·opt`.

## 3. What remains, ranked by value per effort

1. **The two rows "at least `m`"** (rows 40, 43; since 6 Nov 2026 per number of rays: for
   every admitted `m`, an admitted instance on `m` rays with `⌈T w⌉ ≥ m`, so `T w > m - 1`
   suffices). Needs: (a) a lemma that a
   unit-speed path confined to `starPlane m` between points of two different rays passes
   through the origin (so a robot needs time `≥ 2` between the points at distance `1` of two
   rays); (b) an adversary over the `m` static instances `d = 1`, `u = 0` that peels off the
   ray whose point is reached first, inductively on the set of instances that still agree
   (the closed-first-time argument of `toward_lower_attained`, iterated); (c) the counting
   for two robots (one of them visits `⌈m/2⌉` points, and the last point is reached at
   `≥ m - 1`, after which both robots must stand there). Effort: high (a few hundred lines).
2. **Done 11 Nov 2026 (G7, §5).** ~~State the survey's ratios that depend on `u`, `d` or `m`.~~ The 27 finite rows lose the
   bound because `RBound` is a constant. A Framework extension `RBound.atMostFn (W → ℝ)` (a
   bound per instance) would let the generator state e.g. `T w ≤ (3 - u)/(1 - u)` for
   `line-one-away-full`; the turn plan of [Coleman2022Line, Algorithm 1] then proves it in
   this model in a few dozen lines (and similarly `(3+u)/(1+u)` toward with full knowledge).
   This is a change to `Formalization/Framework.lean` and `scripts/formalize.py`, outside
   this family's files: described, not done.
3. **The open questions** (six `True` placeholders): they need their statements recovered
   (e.g. "is `(3+u)²/(1-u)²` optimal for two face-to-face robots" is an `RNeeds` per `u`,
   which again needs per-instance bounds, item 2).
4. **Import the new modules** in `MobilityMatters.lean` (not done here, by the brief):
   `MobilityMatters.Assemble.MovingTarget`, `MobilityMatters.Survey.MovingTargetSearch.Models`,
   `MobilityMatters.Survey.MovingTargetSearch.Proofs`.

## 4. Framework pitfalls checked

* **(a) inhabitation:** every witness strategy admits every world of its variant (the worlds
  have the variant's team), and the worlds are inhabited (`d = 1`, `u = 0`).
* **(b) fixed team:** the team is fixed by every variant (`one` or `two`), so there is no
  `(TEAM k)` restriction.
* **(c) refutations from the shape:** none claimed. The per-instance claimed ratio was chosen
  precisely so that the finite rows are not refuted by the shape of the model.
* **(d) non-vacuity witnesses:** the lower bounds have the turn strategy of the same variant
  as solver; the finite rows' witnesses are genuine capture strategies.
* **(e) vacuous lower bounds:** none; each `RNeeds 3` row has its solver proved (rows 9, 22,
  31).
* **(f) does the measure measure:** yes (§1); the time shadow `⌈T⌉` is used only by rows 40
  and 43.


## Rows examined — 6 Nov 2026

`obligation_lb_Jawhar2026Capturing_rays_two_sr_away_speed_0` and
`obligation_lb_Jawhar2026Capturing_rays_two_sr_away_distance_0` remain
**STATED ONLY — 6 Nov 2026**. Their current generated statements quantify over
every admitted number of rays. The existing `starStrategy` supplies a solver
for each corresponding model, but the necessary lower-bound proof is not yet
formalised: it must compare the executions on indistinguishable static targets,
show that travelling between distinct rays passes through the origin, and count
the targets visited before both robots can capture the last one. In particular,
reusing the former one-instance argument would not prove the current statement.
No new theorem or build was produced in this audit.


## 5. G7: the ratios in the real parameters — 11 Nov 2026

`Framework.Model.realParam` (`RealParam.targetSpeed`, `.targetDist`; set by `mtParam` in
`Assemble/MovingTarget.lean`) and the shapes `RClaimAt` (the bound is a function of the
instance, on a domain where it is finite) and `RNeedsAt` (for each value of the parameters,
a supremum) let the generator state the ratios in `u`, `d` and `m`. The generator reads them
only in the variants of the reviewed table `REAL_PARAM_VARIANTS` of `scripts/formalize.py`
(25 variants of this family, each fingerprinted). Details and the design:
`proof/g7-real-parameters.md`.

* **Restored results (25 statements changed).** 7 are proved exactly over the generated model
  (`toward_none_upper`, `toward_full_upper`, `away_full_upper`, through `claimAt_of_plan`);
  the other 18 are STATED ONLY, their capture proofs kept as `Rows.<name>_weakened`.
* **Not stated (2, reviewed):** `obligation_Coleman2022Line_line_one_away_none_0` —
  [Coleman2022Line, Theorem 16] as written gives the ratio `1` at `d = 1`, `u = 0` (`M = 1`,
  `log M = 0`), below the lower bound `3` of the variant, so the literal formula is not a
  bound; `obligation_Jawhar2026Linear_line_two_f2f_away_none_0` — the source does not give the
  base of its logarithms, so the constants `12` and `192` cannot be stated exactly. Both stay
  `PROVED (GENERATOR LOST THE BOUND)`. Superseded 26 Dec 2026 (hub task 7300): both ratios are restated and proved,
  the first for `M ≥ 5/4`, the second to base 2; see rows 12 and 25. The two lower bounds `\text{not } O((1-u)^{-4+ε})` are
  not values; they get the shape `RNotBigOAt` (#65, accepted 0730412c) and are STATED ONLY since
  the coordinator's #65 step 2b (26 Nov 2026): `obligation_lb_Coleman2024Linear_line_one_away_{distance,none}_0`
  in `Claims/MovingTargetSearch/LineOneAway{Distance,None}.lean`, verbatim from the retired preview,
  bound through `Bound/MovingTargetSearch/LineOneAway{Distance,None}.lean` (`_at_model`). Not booked.
* **New rows (27):** 18 lower bounds and 9 optimalities; 9 are proved: the lower bound
  `(3-u)/(1-u)` of every away variant on the line (`away_lower`: two instances on opposite sides
  look the same until the first meeting `τ ≥ 1/(1-u)`; the robot that met the target must then
  run down the other one, so `(1-u) t ≥ 2 + (1+u) τ` and the ratio is at least `(3-u)/(1-u)`,
  attained), and the optimality of the two "away, `d` and `u` known" variants.
* **Open in the reach of the same machinery:** the lower bound `(3+u)/(1+u)` / `1+1/u` of the
  toward variants [Coleman2022Line, Theorems 3 and 4] (the same first-meeting argument, with a
  target that may cross the origin); the lower bound `1+1/u` with nothing known.

## 6. The toward lower bound — 11 Nov 2026

`first_meeting` (the closed-first-time argument of `away_lower_attained`, for any two instances
that look the same and whose targets move continuously) and `toward_lower_piecewise`: with the
targets at distance `1` and speed `u` on the two rays, the robot of the first meeting `τ`
satisfies `1 - uτ ≤ τ`, and in the other run `2 - u(τ+t) ≤ t - τ`; for `u ≤ 1` the ratio is at
least `(3+u)/(1+u)`, for `u ≥ 1` at least `1 + 1/u` (`toward_key`). Whatever the robots know, so
it also proves the two-robot toward-speed row, whose survey lower bound is the full-knowledge
one. Five rows go from STATED ONLY to **PROVED** (rows 49, 50, 60, 61, 63 of §2).

**Still open in this family, with the effort:**
* the `_weakened` results (18): every one needs the source's algorithm. The cheapest is
  `Jawhar2026Linear_line_two_f2f_away_speed_0` (Algorithm 5: walk apart at
  `s = (3u+1)/(3+u)`, the finder fetches the other robot; ratio `1 + (1+s)²/((1-s)(s-u)) =
  (3+u)²/(1-u)²`), which needs an adaptive strategy (causality: a robot deviates from walking
  apart only after it met the target, or after it met the finder) and a piecewise unit-speed
  proof — medium. The zigzags (`(3+u)²/(1-u)²` one robot, `(3-u)²/(1+u)²` toward, the
  guessing strategies with `d` known or nothing known) need geometric-series competitive
  analyses — high. The sender/receiver rows need the paper's two-speed walks — medium to high.
* the lower bound `1 + 1/u` with nothing known (Coleman 2022, Theorem 18) needs an adversary
  over the unknown `d`, not two instances — high; `(3+u)²/(1-u)²` (Alpern's book, not read) and
  the one-robot toward-speed bound (Theorem 9) — high.

## The `toward`/`none` lower bounds restated — 11 Nov 2026 (fix queue, defect queue item 12)

The generator now quantifies **one speed `u₀` from the strategy before `ε`**, as the sources do
([Coleman2022Line] Theorem 18; [Jawhar2026Linear] Theorem 5.3; [Jawhar2025Linear] Theorem 8):
`∀ alg, … → ∃ u₀ > 0, ∀ ε > 0, ∃ w, admits ∧ u w = u₀ ∧ 1 + 1/u₀ − ε ≤ cost alg w`.  The former
reading (speed chosen after `ε`) held for every strategy (`TowardNoneDegenerate.degenerate_lb`);
its six `…_degenerate` row theorems are removed (they no longer typecheck), `degenerate_lb` is
kept as the record.  The faithful rows need the first-departure adversary in the `MovingTarget`
engine, not formalised.

| obligation | status | Lean theorem | note |
|---|---|---|---|
| `obligation_lb_Coleman2022Line_line_one_toward_none_0` | PROVED — 11 Nov 2026 | `TowardSpeedLower.obligation_lb_Coleman2022Line_line_one_toward_none_0` (= `toward_none_one_fixed`): the restated row exactly, with `u₀ = 1`, from the per-speed bound `toward_speed_lower` ([Coleman2022Line] Theorem 9 without `lim inf`, which also holds when the robot knows nothing; at `u = 1` it is `1 + 1/u`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Earlier: STATED ONLY — restated (speed before `ε`) | — |
| `obligation_lb_Jawhar2026Linear_line_two_f2f_toward_none_0` | STATED ONLY — 11 Nov 2026: as above ([Jawhar2026Linear] Theorem 5.3) | — | — |
| `obligation_lb_Jawhar2025Linear_line_two_sr_toward_none_0` | STATED ONLY — 11 Nov 2026: as above ([Jawhar2025Linear] Theorem 8) | — | — |
| `obligation_optimal_time_line_one_toward_none` | PROVED — 11 Nov 2026 | `TowardSpeedLower.obligation_optimal_time_line_one_toward_none`: upper half `Rows.obligation_Coleman2022Line_line_one_toward_none_0` (waiting), lower half `toward_none_one_fixed`. Earlier: STATED ONLY (lower half open) | — |
| `obligation_optimal_time_line_two_f2f_toward_none` | STATED ONLY — 11 Nov 2026: as above | — | — |
| `obligation_optimal_time_line_two_sr_toward_none` | STATED ONLY — 11 Nov 2026: as above | — | — |

## The two-robot `toward`/`none` lower bounds — 11 Nov 2026 (fix-queue lane)

`Survey/MovingTargetSearch/TowardNoneTwoLower.lean` (`proof/moving-target-strategies.md`, section of
11 Nov 2026): at the speed `u₀ = 1`, of the two instances with the target at distance `1` on either
side one is captured by every robot no earlier than time `1` (causality: before the first meeting
the robots are at the same places in both runs), so its claimed ratio is at least `2 = 1 + 1/u₀`.
The sources' arguments ([Jawhar2026Linear] Theorem 5.3, [Jawhar2025Linear] Theorem 8) are informal;
the generated statement is exactly what this argument gives.  Solver: the doubling zigzag.

| obligation | status | Lean theorem | note |
|---|---|---|---|
| `obligation_lb_Jawhar2026Linear_line_two_f2f_toward_none_0` | PROVED — 11 Nov 2026: exactly as generated (speed fixed before `ε`), with a solver in the same model. Before: STATED ONLY | `TowardNoneTwoLower.obligation_lb_Jawhar2026Linear_line_two_f2f_toward_none_0_nonvacuous` | — |
| `obligation_lb_Jawhar2025Linear_line_two_sr_toward_none_0` | PROVED — 11 Nov 2026: as above. Before: STATED ONLY | `TowardNoneTwoLower.obligation_lb_Jawhar2025Linear_line_two_sr_toward_none_0_nonvacuous` | — |
| `obligation_optimal_time_line_two_f2f_toward_none` | PROVED — 11 Nov 2026: `1 + 1/u`, waiting (upper) and the bound above. Before: STATED ONLY | `TowardNoneTwoLower.obligation_optimal_time_line_two_f2f_toward_none` | — |
| `obligation_optimal_time_line_two_sr_toward_none` | PROVED — 11 Nov 2026: as above. Before: STATED ONLY | `TowardNoneTwoLower.obligation_optimal_time_line_two_sr_toward_none` | — |

## Audit #286 (20-23 Nov 2026, coordinator 2b 23 Nov)

The five models line-two-f2f-toward-{full,none,speed} and line-two-sr-away-{distance,none} are
FAITHFUL (MODEL_NOTES: start at the origin, d >= 1 from `WellFormed`, which §1.1 does not state,
both-robots capture, `optTime`, f2f / sr with the sender set fixed per strategy, the knowledge
mapping, and `CommOk` no longer constraining a robot after a meeting). `WellFormed` gives u >= 0 and
u < 1 for an away target, so the domains `u ≤ 1 ∨ u ≥ 1` and `True` of the rows are not junk. The
stated rows are faithful as stated. line-two-sr-away-none, result 0: the row is [Jawhar2025Linear]
Thm 9 as stated (M = max{d, 1/(1-u)} read with d >= 1); the audit found that the source's proof
gives only a factor (log M)^{log2 6}. The row stays PROVED here (row 34: `Strategies.lean`,
`away_none_excursion_upper`, not the source's algorithm), so the doubt concerns the source's proof
only (survey-data note). toward-speed: the witness for every instance is Algorithm 7 of
[Jawhar2026Linear] Thm 3.6 (the zigzag of Thm 3.5 reaches the bound only as d -> inf); proposed
survey note: "Introductory and best: walking apart at speed (1-3u)/(3-u) (Algorithm 7, Theorem
3.6, three turns; the zigzag of Theorem 3.5 reaches it only as d->inf); waiting at the origin when
u >= 1/3." Sanity facts for the five models: `ownscratch/lane2/t286/Sanity.lean` (scratch).

## Audit #282 (23-25 Nov 2026, coordinator 2b 25 Nov, Lean 19d0f9c23)

line-one-away-distance and line-one-away-full: models FAITHFUL to [Coleman2022Line] §1.1
(MODEL_NOTES: one robot of speed 1 from the origin, d >= 1 and u < 1 away from `WellFormed`, known
direction, side unknown, FullKnowledge/NoSpeed -> `SameKnown .full/.distance`, co-location ->
`Captured`, ratio denominator `optTime` = d/(1-u), `cost = T w`, `CommOk` no longer constraining
the robot after a meeting). D1: the model admits u = 0 (the paper has v > 0); harmless, every row
holds there. Rows: distance result_0 [C22 Thm 12] FAITHFUL, PROVED (row 6); Coleman2024 _1 PROVED,
not audited here (row 7); lb_1 [C22 Thm 1 + Remark 13] FAITHFUL, PROVED (row 53); lb
[C24 Thm 1, not O((1-u)^{-4+ε})] FAITHFUL, STATED ONLY since the #65 step 2b (26 Nov 2026, `RNotBigOAt`), not booked;
optimality "near": survey synthesis, text only; open_0: text only (row 8). full result_0, lb_0,
optimality tight [C22 Alg 1, Thm 1] FAITHFUL, PROVED (rows 3, 47, 48). Sanity facts:
`ownscratch/lane3/T282Sanity.lean` (scratch).

## Audits #283, #284, #285, #287 (combined coordinator 2b, 2 Dec 2026)

Models FAITHFUL (MODEL_NOTES added for line-one-toward-{full,none,speed} (#284, [Coleman2022Line]
§1.1), line-two-f2f-away-{distance,full,none,speed} and line-two-f2f-toward-distance (#284, #285,
[Jawhar2026Linear]), line-two-sr-away-speed and line-two-sr-toward-{distance,none,speed} (#287,
[Jawhar2025Linear]); the three line-one variants of #283 keep their docstrings). u = 0 admitted
(C24 allows v = 0; C22 §1.1 assumes v > 0): D1, recorded per model. `WellFormed` gives `0 ≤ u`
and `u < 1` for every away instance (`toward = false → u < 1`), so the away rows with domain
`True` and bounds in `1/(1-u)` are not junk.

* #283 item 3: line-one-toward-distance rows 10 and 11 read on moving targets (`MOVING_LOWER`,
  `RNeedsAt … (0 < u) … 3`), STATED ONLY until a follow-up proves them from C22 Thm 14. The
  witness must have `u > 0`; the premise still asks the strategy to capture every admitted target,
  static ones included (the shape `RNeedsAt`). Item 2: [Coleman2022Line] Thm 16 as written fails
  for M < 2 (d = 1, u = 0.01 gives 0.9887 < 1); correction with the user; the `finite` row of
  line-one-away-none stays.
* #284 R1: the toward-none adversary rows (rows 56, 57, 65, 66, 69, 70 and the tables above) ask
  the strategy to capture only the targets with `0 < u`, matching [Coleman2022Line] Thm 18,
  [Jawhar2026Linear] Thm 5.3 and [Jawhar2025Linear] Thm 8; before, the waiting algorithm (never
  capturing a static target) was outside the premise. A strengthening; the proofs with `u₀ = 1`
  (`TowardSpeedLower.toward_speed_lower_at`, `toward_none_one_fixed`, `TowardNoneTwoLower`) are
  restated and stay PROVED. F1: line-one-toward-speed result is PROVED by
  `Strategies.toward_speed_zigzag_upper`; C22's step (6)->(7), p. 9, has the wrong monotonicity in
  d (for 1 < a < 3 and v > 0 the right-hand side of (6) decreases in d). D1 for toward-full and
  toward-speed: at u = 0 the rows read the static bounds 3 and 9, which no proof of C22 covers
  (Theorem 3 divides by v). [Jawhar2026Linear] Table 3 prints O(M^8 log^2 M / d), inconsistent with
  Thm 4.1; the row follows Thm 4.1.
* #285: line-two-f2f-away-full rows, away-speed result_0 and lb_0 (the full-knowledge bound
  (3-u)/(1-u) of Thm 2.2, a fortiori), toward-distance rows FAITHFUL; away-speed open_0 is text
  only. away-none result_0: `Claim … finite`, STATED ONLY (weak), the row records only capture;
  the choice between the O-form and STATED ONLY, and the away-speed survey note factor
  ((3+u)²/((1-u)(3-u)), not (3+u)/(1-u)), are with the user (`survey-data-batch-23nov.md`).
* #287: line-two-sr-away-speed, line-two-sr-toward-{distance,none,speed}, rays-two-f2f-away-distance
  FAITHFUL against [Jawhar2025Linear] Thms 1, 3, 4, 5, 8, [Czyzowicz2021GroupEvacuation] Thm 10 and
  [Jawhar2026Capturing] Thm 2.2. The toward-none lower bound holds for an adversarially chosen
  speed (Thm 8 proof), not per speed. `AwaySpeedSRLower.lean` cites Theorem 10 (Theorem 14 of
  that paper is a step of its proof). The per-speed wording "1+1/u tight" is with the user.

Sanity facts (scratch): `ownscratch/lane5/t283` (#283), `ownscratch/lane5/t284/R1Check.lean`
(#284), `ownscratch/lane6/t287/Sanity.lean` (#287).
