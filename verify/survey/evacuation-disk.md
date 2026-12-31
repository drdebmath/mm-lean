# Evacuation: the variants on the disk

Scope: the family `evacuation` of the survey, restricted to the variants whose
**domain** axis has the value `disk` (17 of the 28 variants).  The Lean file is
`MobilityMatters/Survey/EvacuationDisk.lean`, in the namespace
`MobilityMatters.Survey.EvacuationDisk`.

**5 November 2026:** every obligation of the family now has a row; the rows that had
none, and the rows whose status changed, are in `verify/survey/evacuation-tracker.md`
(which sorts last and overrides). New here: the sender/receiver lower bound (row 25,
PROVED), five weakened discharges by the disk tour (rows 15, 22, 33, 41, 43), and the open
questions read as placeholders (VACUOUS).

**29 October 2026:** the three-robot face-to-face upper bound `3+2π/3` is now
proved by the concrete sector-scan/centre-rendezvous protocol in
`Survey/EvacuationDiskThreeSector/Bridge.lean:ThreeSector.source_upper`.
Its actual discovery, communication, unit-speed motion, disk confinement and
permanent simultaneous completion are proved; see `verify/disk-three-f2f-upper.md`.
The three-robot face-to-face protocol now also solves **every original
well-formed instance of the unchanged generated model**, via
`ThreeSector.Assembled.source_upper`. Its native communication proof uses actual
first-world discovery and actual first-world centre co-location, respecting the
native predicate's asymmetry. Both backends export the same row, not two results.

The **two-robot wireless** upper bound `1+2π/3+sqrt 3` is also proved now, by
Algorithm A2, with first-discovery geometry, unit-speed chord motion and the
exact real optimization. `EvacuationDiskTwoWireless/Assembled.lean` additionally
exports this same protocol into the **unchanged generated model**, proving
correctness for every well-formed native instance, not only embedded ones.
See `verify/disk-two-wireless-upper.md`. This is one upper row, not optimality.

The **three-robot wireless** upper bound `< 4.22` is proved now (30 October), by
Algorithm A3 (Theorem 6): two opposite scan fronts and a short-arc robot that returns
through the centre toward the last unsearched point. The deadline `B = 3 + y + 1/200`
is proved strictly below `4.22`; `EvacuationDiskThreeWireless/Assembled.lean` exports
the same protocol into the unchanged generated model for every well-formed instance.
See `verify/disk-three-wireless-upper.md`. One upper row; the lower bound `≈ 4.159` stays open.

The **many-robot face-to-face** upper `3+2π/k` is now proved for **every k ≥ 1**
over the unchanged generated model: `Sector.Assembled.all_teams_upper` fixes one
algorithm of exactly k robots before quantifying over worlds. The previously finite-only
generator/obligation is repaired to preserve this full quantified real family,
and `Sector.Assembled.source_upper` directly discharges it. This generalizes the existing A4 owner, adding one upper row and no
independent result. Its asymptotic lower and near-optimality remain open.
See `verify/disk-many-f2f-upper.md`.

Every variant of the family gets a *concrete model*: `model_<variant> : Model`
(`MobilityMatters.Formalization.Model`), whose `assumptions` are literally
`Claims.evacuation.assumptions_<variant>`, and whose `World`, `Algo`, `goal`,
`Solves` and measures are described below.  The claims of the survey are the
obligations `Claims.evacuation.obligation_*` and the open questions
`Claims.evacuation.open_*`; each of them is applicable to the model of its
variant, because `model_<variant>.assumptions = assumptions_<variant>`
(`model_<variant>_assumptions`).

## The model

| piece | Lean | what it says |
|---|---|---|
| the domain | `Exit`, `unitDisk` (`Search.Domains`) | the exit is a point of the unit circle, the boundary of the unit disk; the robots start at the centre (`Physical`) |
| the speed | `Physical`, `SpeedBounded` | every robot moves at unit speed (`speeds = equal`) |
| the strategy | `Strategy k W exits` | the trajectory of every robot for every instance, and the worst-case time the strategy claims |
| causality | `Physical` (last clause) | the robots do not react to the exit before some robot has found it (the reading of `Specs.Causal`) |
| communication | `WirelessComm`, `FaceToFaceComm`, `SenderReceiverComm` | when a robot may react to the exit |
| faults | `CrashStrategy`, `ByzantineStrategy` (with `Search.CrashFaults`, `Search.ByzantineFaults`) | which robots may crash, and what they report |
| the goals | `TaskAll`/`GoalAll`, `TaskQueen`/`GoalQueen`, `TaskFetch`/`GoalFetch`, `TaskCrash`/`GoalCrash` | every robot reaches an exit; the queen reaches an exit; a robot fetches the treasure to the exit; every robot that has not crashed reaches an exit |

Measures: `agents` is the number of robots (the team), `colours` is `0` (the
robots of evacuation are not coloured), `bits` is `0` (the survey records no
memory bound for this family, and a strategy here is a stateless family of
trajectories), `size` is the number of exits of the instance (the disk is a
continuum and has no nodes), `edges` is `0` and `degree` is `2` (the boundary is
a circle), and `time` is the **ceiling** of the real evacuation time the
strategy claims, because the framework's time measure is a natural number while
the survey's is a real number.

The models also set the Framework's **real** measure to the evacuation time the
strategy claims (`cost alg _ := alg.T`): the evacuation time of the survey is a
real number and not a number of rounds, so the obligations of this family are
stated on it (`RClaim`, `RNeeds`).

## What the real measures changed (21 October 2026)

The obligations of this family are now stated on the real measure `cost`, and the
generator reads the survey's bounds off exactly where it can: the evacuation
times that the survey writes as plain numbers (`1 + 2π/3 + √3`, `5.6234`, `4.22`,
`3 + 2π/3`, `6.310`, `6.922`, `π + 2`, `1 + π/2`, `1 + π/3`, `4.81854`, `3.8327`)
are the bounds of an `RBound.atMost` — rounded **up** at the last digit where the
survey writes them as an approximation — and the **lower bounds** of the same
variants are obligations of their own (`RNeeds`).  The obligations whose value
mentions a parameter of the instance — the number of robots `k` (`3 + π/k`,
`3 + 2π/k`), the number of servants `σ` of the priority evacuation, the speed `v`
of the second robot, and the angle `α` of the search-and-fetch — are still left
with the measure unconstrained ("could not be read off automatically, so this
obligation leaves that measure unconstrained").

## The variants

| variant | model | obligations of the survey (`Claims.evacuation`) | the survey's bound, as stated in the Lean file |
|---|---|---|---|
| `disk-two-wireless` | `model_disk_two_wireless` | `obligation_Czyzowicz2014Evacuating_disk_two_wireless_0`, `obligation_lb_Czyzowicz2014Evacuating_disk_two_wireless_0`, `obligation_optimal_time_disk_two_wireless` | **upper proved** over hand-written and generated models: `TwoWireless.source_upper`, `TwoWireless.Assembled.source_upper`; lower and optimality remain stated |
| `disk-two-f2f` | `model_disk_two_f2f` | `obligation_Czyzowicz2014Evacuating_disk_two_f2f_0`, `obligation_Czyzowicz2020FaceToFace_disk_two_f2f_1`, `obligation_Brandt2017Collaboration_disk_two_f2f_2`, `obligation_Disser2019Second_disk_two_f2f_3`, `obligation_lb_Czyzowicz2020FaceToFace_disk_two_f2f_0`, `open_disk_two_f2f_evacuation_0` | the gap `3 + π/6 + √3 ≤ T ≤ 5.6234` — **stated**: `stmt_disk_two_f2f_between` |
| `disk-three-wireless` | `model_disk_three_wireless` | `obligation_Czyzowicz2014Evacuating_disk_three_wireless_0`, `obligation_lb_Czyzowicz2014Evacuating_disk_three_wireless_0`, `open_disk_three_wireless_evacuation_0` | the gap `4.159 ≤ T < 4.22` — **upper proved** over hand-written and generated models: `ThreeWireless.source_upper`, `ThreeWireless.Assembled.source_upper`; lower bound stated |
| `disk-three-f2f` | `model_disk_three_f2f` | `obligation_Czyzowicz2014Evacuating_disk_three_f2f_0`, `obligation_lb_Czyzowicz2014Evacuating_disk_three_f2f_0` | **upper proved**: `ThreeSector.source_upper`, `ThreeSector.Assembled.source_upper`, `T ≤ 3+2π/3` over hand-written and full-world generated models; the lower side of the gap remains stated |
| `disk-many-wireless` | `model_disk_many_wireless` | `obligation_Czyzowicz2014Evacuating_disk_many_wireless_0` | `3 + π/k ≤ T ≤ 3 + π/k + O(k^{-4/3})` — **stated**: `stmt_disk_many_wireless_between` |
| `disk-many-f2f` | `model_disk_many_f2f` | `obligation_Czyzowicz2014Evacuating_disk_many_f2f_0` | **upper proved for every k ≥ 1**: `Sector.Assembled.all_teams_upper`; asymptotic lower and `stmt_disk_many_f2f_between` remain stated |
| `disk-three-crash` | `model_disk_three_crash` | `obligation_Czyzowicz2017Faulty_disk_three_crash_0`, `obligation_lb_Czyzowicz2017Faulty_disk_three_crash_0`, `open_disk_three_crash_evacuation_0` | `5.082 ≤ T ≤ 6.309` — **stated**: `stmt_disk_three_crash_between` |
| `disk-three-byzantine` | `model_disk_three_byzantine` | `obligation_Czyzowicz2017Faulty_disk_three_byzantine_0`, `obligation_lb_Czyzowicz2017Faulty_disk_three_byzantine_0` | `5.948 ≤ T ≤ 6.921` — **stated**: `stmt_disk_three_byzantine_between` |
| `disk-priority` | `model_disk_priority` | `obligation_Czyzowicz2018Priority_disk_priority_0`, `open_disk_priority_evacuation_0` | the bounds in `σ` — **stated**: `stmt_disk_priority_between` |
| `disk-two-sr` | `model_disk_two_sr` | `obligation_Georgiou2022Asymmetric_disk_two_sr_0`, `obligation_lb_Georgiou2022Asymmetric_disk_two_sr_0`, `open_disk_two_sr_evacuation_0` | `1 + 2π/3 + √3 ≤ T ≤ π + 2` — **stated**: `stmt_disk_two_sr_between` |
| `two-exits-f2f` | `model_two_exits_f2f` | `obligation_Pattanayak2018TwoExits_two_exits_f2f_0`, `obligation_lb_Pattanayak2018TwoExits_two_exits_f2f_0`, `obligation_optimal_time_two_exits_f2f` | lower `1 + π/2` PROVED; upper and optimality NOT STATED (audit #231) |
| `two-exits-wireless` | `model_two_exits_wireless` | `obligation_Pattanayak2018TwoExits_two_exits_wireless_0`, `obligation_lb_Pattanayak2018TwoExits_two_exits_wireless_0`, `open_two_exits_wireless_evacuation_0` | `T ≥ 1 + π/2` PROVED (row 31 via it); `1 + π/3` NOT STATED, refuted (remark `two_exits_wireless_upper_false`) (audit #231) |
| `disk-two-speeds` | `model_disk_two_speeds` | `obligation_Lamprou2020Fast_disk_two_speeds_0`, `open_disk_two_speeds_evacuation_0` | the optimum for `v ≥ 2.75` — **stated**: `stmt_disk_two_speeds_optimal` |
| `disk-priority-one` | `model_disk_priority_one` | `obligation_Czyzowicz2018GodSaveQueen_disk_priority_one_0`, `obligation_Georgiou2025WeightedDisk_disk_priority_one_1`, `obligation_lb_Georgiou2025WeightedDisk_disk_priority_one_0`, `open_disk_priority_one_evacuation_0` | `4.56798 ≤ T ≤ 4.81854` — **stated**: `stmt_disk_priority_one_between` |
| `disk-priority-two` | `model_disk_priority_two` | `obligation_Czyzowicz2018GodSaveQueen_disk_priority_two_0`, `obligation_lb_Czyzowicz2018GodSaveQueen_disk_priority_two_0` | `3.6307 ≤ T ≤ 3.8327` — **stated**: `stmt_disk_priority_two_between` |
| `fetch-two-wireless` | `model_fetch_two_wireless` | `obligation_Georgiou2019SearchFetch_fetch_two_wireless_0`, `open_fetch_two_wireless_evacuation_0` | `1 + π - α + 4 sin(α/2)` — **stated**: `stmt_fetch_two_wireless_optimal` |
| `fetch-two-f2f` | `model_fetch_two_f2f` | `obligation_Georgiou2019SearchFetch_fetch_two_f2f_0` | the gap in `α` — **stated**: `stmt_fetch_two_f2f_between` |

## The status of every obligation

### How a status is decided

Every status is re-derived from the **current** Lean files
(`MobilityMatters/Survey/EvacuationDisk.lean`, `EvacuationDiskThreeSector/*.lean`,
`EvacuationDiskTwoWireless/*.lean`, `EvacuationDiskSector/*.lean` and the generated `MobilityMatters/Formalization/Claims.lean`):

* **PROVED** — a theorem of the disk-evacuation modules has the type
  `Claims.evacuation.obligation_<…> model_<variant> rfl`, and the generated
  statement **carries** the survey's bound.
* **PROVED (WEAKENED)** — as above, but the generated statement leaves the measure
  **unconstrained** ("could not be read off automatically, so this obligation leaves
  that measure unconstrained"); the theorem then discharges a statement that says
  less than the survey's bound.
* **STATED ONLY** — the obligation is not discharged; the survey's claim is written
  down in the Lean file as a `stmt_…` proposition over the model of the variant,
  with the reason it is not discharged in its docstring.
* **PENDING model** — the obligation is in `Claims.lean`, but the Lean file has
  neither a theorem for it nor a `stmt_…` proposition: it has still to be brought
  into the model of its variant.  (This is the case of the **open questions** of
  the survey: they are recorded in `Claims.lean` as the constant `True`, because
  they do not name a measure the model can state, and this file does not echo
  them.)

The column "the generated statement" is the statement as it stands in
`Claims.lean`; `Claim` is the natural measure `time`, `RClaim` and `RNeeds` the
real measure `cost`.

| # | variant | obligation in `Claims.evacuation` | the generated statement | status | the Lean proposition |
|---|---|---|---|---|---|
| 1 | `disk-two-wireless` | `obligation_Czyzowicz2014Evacuating_disk_two_wireless_0` | `RClaim … (RBound.atMost (1 + 2π/3 + √3))` | **PROVED** | `TwoWireless.source_upper` and `TwoWireless.Assembled.source_upper`: concrete Algorithm A2 with actual first discovery, exact full-interval chord formula and real maximum bound, unit speed, containment, wireless causality and permanent simultaneous completion. The generated export handles every original well-formed instance and real constant-expectation cost, without changing the assembler. One protocol/row; no lower/optimality claim. |
| 2 | `disk-two-wireless` | `obligation_lb_Czyzowicz2014Evacuating_disk_two_wireless_0` | `RNeeds (1 + 2π/3 + √3)` | **PROVED** | `WirelessLower.Assembled.source_lower`: finite replacement of Lemma 5 (3N equally spaced exits forming N inscribed equilateral triangles, packing bound, first-hit adversary), over the unchanged generated model; `WirelessLower.lower_bound` for any run family |
| 3 | `disk-two-wireless` | `obligation_optimal_time_disk_two_wireless` | `RClaim … (RBound.exact (1 + 2π/3 + √3)) ∧ RNeeds (1 + 2π/3 + √3)` | **PROVED** | `WirelessLower.Assembled.source_optimal` = `TwoWireless.Assembled.upper_real_exact` ∧ `source_lower` |
| 4 | `disk-two-f2f` | `obligation_Czyzowicz2014Evacuating_disk_two_f2f_0` | `RClaim … (RBound.atMost 5.75)` | **PROVED (`RowsDiskTwoF2f.obligation_Czyzowicz2014Evacuating_disk_two_f2f_0`) — hub task 434, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY** | `stmt_disk_two_f2f_between` Audit #223: FAITHFUL ([Czyzowicz2014Evacuating] Thm 1 p. 5, 1 + arccos(−1/3) + 2√2 ≈ 5.739, rounded up; the closed form is accepted for the survey-data batch). |
| 5 | `disk-two-f2f` | `obligation_Czyzowicz2020FaceToFace_disk_two_f2f_1` | `RClaim … (RBound.atMost 5.629)` | **PROVED (`RowsDiskTwoF2f.obligation_Czyzowicz2020FaceToFace_disk_two_f2f_1`) — hub task 434, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY** | `stmt_disk_two_f2f_between` Audit #223: FAITHFUL ([Czyzowicz2020FaceToFace] abstract p. 1, at most 5.628; survey-data `\le 5.628` accepted). |
| 6 | `disk-two-f2f` | `obligation_Brandt2017Collaboration_disk_two_f2f_2` | `RClaim … (RBound.atMost 5.626)` | **PROVED (`RowsDiskTwoF2f.obligation_Brandt2017Collaboration_disk_two_f2f_2`) — hub task 434, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY** | `stmt_disk_two_f2f_between` Audit #223: FAITHFUL ([Brandt2017Collaboration] abstract p. 1, 5.625); the bound rests on numerical solutions, so a proof needs certified numerics. |
| 7 | `disk-two-f2f` | `obligation_Disser2019Second_disk_two_f2f_3` | `RClaim … (RBound.atMost 5.6235)` | **PROVED (`RowsDiskTwoF2f.obligation_Disser2019Second_disk_two_f2f_3`) — hub task 434, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY** | `stmt_disk_two_f2f_between` (the upper end of the gap) Audit #223: FAITHFUL ([Disser2019Second] abstract p. 1, 5.6234); numerical solutions ([Disser2019Second] p. 4), so a proof needs certified numerics. |
| 8 | `disk-two-f2f` | `obligation_lb_Czyzowicz2020FaceToFace_disk_two_f2f_0` | `RNeeds (3 + π/6 + √3)` | **PROVED (`RowsDiskTwoF2f.obligation_lb_Czyzowicz2020FaceToFace_disk_two_f2f_0`) — hub task 434, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY** | `stmt_disk_two_f2f_between` (the lower end of the gap) Audit #223: FAITHFUL ([Czyzowicz2020FaceToFace] abstract p. 1, 3 + π/6 + √3 ≈ 5.2556; improves [Czyzowicz2014Evacuating] Thm 2's 3 + π/4 + √2). |
| 9 | `disk-two-f2f` | `open_disk_two_f2f_evacuation_0` | `True` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`) | `EvacuationRows.Open.<id>` (the question is not answered) Audit #223: the open question is text only (not stated as a proposition); source [Disser2019Second] p. 1, [Czyzowicz2020FaceToFace] p. 3. |
| 10 | `disk-three-wireless` | `obligation_Czyzowicz2014Evacuating_disk_three_wireless_0` | `RClaim … (RBound.atMost 4.22)` | **PROVED** | `ThreeWireless.source_upper` and `ThreeWireless.Assembled.source_upper`: concrete Algorithm A3 (two opposite scan fronts, a short-arc robot returning through the centre and moving toward the last unsearched point), actual first discovery, exact chord budget with a polynomial certificate for the outward phase, `B = 3 + y + 1/200 < 4.22` (strict, `bound_lt_422_div_100`), unit speed, containment, wireless causality and permanent simultaneous completion. The generated export covers every well-formed native instance. One protocol/row; no lower/optimality claim. See `verify/disk-three-wireless-upper.md`. Audit #223: FAITHFUL ([Czyzowicz2014Evacuating] Thm 6 p. 8, < 4.22; the row reads ≤ 4.22 and the proof gives the strict bound). |
| 11 | `disk-three-wireless` | `obligation_lb_Czyzowicz2014Evacuating_disk_three_wireless_0` | `RNeeds 4.158` | **PROVED (`RowsDiskThreeWireless.obligation_lb_Czyzowicz2014Evacuating_disk_three_wireless_0`) — hub task 433, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY** | `stmt_disk_three_wireless_between` (the lower end of the gap) Audit #223: FAITHFUL ([Czyzowicz2014Evacuating] Thm 7 p. 8, 1 + (2/3)arccos(−1/3) + 4√2/3 ≈ 4.1594, rounded down; the closed form is accepted for the survey-data batch). |
| 12 | `disk-three-wireless` | `open_disk_three_wireless_evacuation_0` | `True` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`) | `EvacuationRows.Open.<id>` (the question is not answered) Audit #223: the open question is text only (not stated as a proposition); the survey's synthesis of [Czyzowicz2014Evacuating] Table 1 p. 3. |
| 13 | `disk-three-f2f` | `obligation_Czyzowicz2014Evacuating_disk_three_f2f_0` | `RClaim … (RBound.atMost (3 + 2π/3))` | **PROVED** | `ThreeSector.source_upper`: Algorithm A4/Theorem 8 at `k=3`. Three sectors cover every exit; actual discovery and centre rendezvous justify face-to-face communication; all trajectories obey unit speed and remain in the disk. Every robot reaches the exit at `3+2π/3` and remains there. `ThreeSector.Assembled.source_upper` additionally covers every original well-formed generated instance, with actual first-world discovery/meeting and exact real cost. Real deadline, no rounding or conditional correctness premises. Same upper row; not a lower/optimality result. Audit #223: FAITHFUL ([Czyzowicz2014Evacuating] Thm 8 p. 9, Algorithm A4 at k = 3; A4 gathers every robot at the centre, so f2f needs no relay, SE-f2f-hop D3). |
| 14 | `disk-three-f2f` | `obligation_lb_Czyzowicz2014Evacuating_disk_three_f2f_0` | `RNeeds 4.518` | **PROVED (`RowsDiskThreeF2f.obligation_lb_Czyzowicz2014Evacuating_disk_three_f2f_0`) — hub task 432, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY** | `stmt_disk_three_f2f_between` (the lower end of the gap) Audit #223: FAITHFUL ([Czyzowicz2014Evacuating] Thm 5 p. 8, 4.5192, rounded down; the printed α = 1.408 is a misprint for α ≈ 1.4508, the bound is correct; survey-data `\ge 4.519` accepted). |
| 15 | `disk-many-wireless` | `obligation_Czyzowicz2014Evacuating_disk_many_wireless_0` | `Claim … (Bound.finite)` — the measure is unconstrained ("could not be read off") | **PROVED** — 11 Nov 2026 (restored-rows lane): the generated `∃ C, ∀ k ≥ 1, RClaimAt … (3 + π/k + C·k^(-4/3))` exactly, `C = 4π + 8`. Before: STATED ONLY (G7; old proof `Tour.Czyzowicz2014Evacuating_disk_many_wireless_0_weakened`) | `EvacuationRows.DiskManyWireless.Czyzowicz2014Evacuating_disk_many_wireless_0` (simplified A5, see `proof/evacuation-restored-rows.md`); the survey's two-sided statement stays `stmt_disk_many_wireless_between` |
| 16 | `disk-many-f2f` | `obligation_Czyzowicz2014Evacuating_disk_many_f2f_0` | `∀ k > 0, RClaim` with exact agents k and real bound `3+2π/k` (repaired generated obligation) | **PROVED** | `Sector.Assembled.source_upper` directly discharges the repaired full numerical generated statement; `all_teams_upper` proves its quantitative source content for every k ≥ 1, with native physicality, first-world discovery/rendezvous, full-world cost, timed success, permanent completion and nonvacuity for each team. Same A4 owner as the three-robot case, with `path_three_eq` and delegated coverage. No asymptotic lower or near-optimality claim. Audit #220: FAITHFUL ([Czyzowicz2014Evacuating] Thm 8 p. 8, every k ≥ 1). |
| 17 | `disk-three-crash` | `obligation_Czyzowicz2017Faulty_disk_three_crash_0` | `RClaim … (RBound.atMost 6.310)` | **PROVED (`RowsDiskThreeCrash.obligation_Czyzowicz2017Faulty_disk_three_crash_0`) — hub task 431, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY** | `stmt_disk_three_crash_between` |
| 18 | `disk-three-crash` | `obligation_lb_Czyzowicz2017Faulty_disk_three_crash_0` | `RNeeds (1 + 4π/3)` (emitted since 6 Nov 2026, generator audit) | **PROVED** — 11 Nov 2026 (remaining-rows lane): the generated `RNeeds (1 + 4π/3)` exactly (attained on an admitted instance). Before: STATED ONLY | `EvacuationRows.DiskThreeCrashLower.lb_Czyzowicz2017Faulty_disk_three_crash_0`: [Czyzowicz2017Faulty] Thm 3(a) = [Georgiou2023OptimalCircle] Thm 1 at `f = 1`, `k = 3` — the fault family of `DiskFaultLower` (`fault_lower`) on the instances `fInst 3 p a` (`fInst_wf_three`, `family_of_three`: a crashed robot is silent, `news_found`). Non-vacuous: `three_crash_nonvacuous` (the tour of three robots solves every instance), `three_crash_smaller_cost` (idle, cost 0). `proof/evacuation-remaining-rows.md` |
| 19 | `disk-three-crash` | `open_disk_three_crash_evacuation_0` | `True` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`) | `EvacuationRows.Open.<id>` (the question is not answered) |
| 20 | `disk-three-byzantine` | `obligation_Czyzowicz2017Faulty_disk_three_byzantine_0` | `RClaim … (RBound.atMost (1 + 4π/3 + √3))` (6 Nov 2026, generator audit) | **PROVED (`RowsDiskThreeByzantine.obligation_Czyzowicz2017Faulty_disk_three_byzantine_0`) — hub task 430, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY** | `stmt_disk_three_byzantine_between` |
| 21 | `disk-three-byzantine` | `obligation_lb_Czyzowicz2017Faulty_disk_three_byzantine_0` | `RNeeds 5.947` | **STATED ONLY; NOT FORMALISED** (hub task 576, cancelled 21 Nov 2026: Lemma 5 case 2 needs adaptive Byzantine lies, engine finding SE-byz-adaptive) | `stmt_disk_three_byzantine_between` (the lower end of the gap) |
| 22 | `disk-priority` | `obligation_Czyzowicz2018Priority_disk_priority_0` | `∀ k ≥ 5, RClaimAt (Bound.exact k) …` time `2 + 4(√2−1)π/(k−1)` (audit #221: σ = k − 1) | **PROVED (`RowsDiskPriority.obligation_Czyzowicz2018Priority_disk_priority_0`) — hub task 427, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY** (19 Nov 2026, audit #221; before: PROVED (WEAKENED)); proof submitted 21 Nov 2026 (hub task 427: `RowsDiskPriority.obligation_Czyzowicz2018Priority_disk_priority_0`, `MobilityMatters/Survey/Evacuation/Rows/DiskPriority.lean`; independent automated review ok; coordinator acceptance pending) | the WEAKENED `Tour` proof is retired; `Tour.disk_priority_all_teams` stays as a solvability lemma; the survey's bound stays `stmt_disk_priority_between` |
| 23 | `disk-priority` | `open_disk_priority_evacuation_0` | `True` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`) | `EvacuationRows.Open.<id>` (the question is not answered) |
| 24 | `disk-two-sr` | `obligation_Georgiou2022Asymmetric_disk_two_sr_0` | `RClaim … (RBound.atMost (π + 2))` | **PROVED — 10 Nov 2026** | `EvacuationRows.DiskSenderReceiverRow.Georgiou2022Asymmetric_disk_two_sr_upper` (`Survey/EvacuationRows/DiskSenderReceiverRow.lean`): Algorithm 1 of [Georgiou2022Asymmetric] as one `SearchStrategy` for every exit; both robots at the exit at `π + 2` exactly; admissible under the communication condition of 10 Nov (`proof/search-commok-repair.md`); the sender's speed bound is `DiskSenderSpeed.speedSq_le_one` (the paper's Lemma 11, proved exactly; `proof/disk-sender-speed.md`, `proof/disk-sender-receiver-row.md`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Earlier: `stmt_disk_two_sr_between`; checkpoint `EvacuationRows.DiskSenderReceiver`: exact meeting-point geometry and denominator factorisation, concrete unit-speed receiver R4 path reaches the meeting point and returns by `π + 2`; generic channel witnesses. Missing `SenderPhaseSpeedValid`, complete trajectories and `CommOk` proof; no upper-bound export. |
| 25 | `disk-two-sr` | `obligation_lb_Georgiou2022Asymmetric_disk_two_sr_0` | `RNeeds.strict (1 + 2π/3 + √3)` | PROVED (`DiskSrStrict.Georgiou2022Asymmetric_disk_two_sr_strict_lower`) — hub task 1481, accepted 1 Dec 2026 (Lean 99f3f4d1f; explicit at-model audit passed). Earlier: STATED ONLY — 25 Nov 2026 (hub task 386): restated strict per algorithm (`RNeeds.strict`, Framework/RealStrict.lean; [Georgiou2022Asymmetric] Thm 12 p.12: "strictly bigger than 1 + 2π/3 + √3"); the transferred non-strict bound `EvacuationRows.DiskLower.Georgiou2022Asymmetric_disk_two_sr_lower` (now stated as `RNeeds model_disk_two_sr (1 + 2π/3 + √3)`, off the row) remains as a lemma and does not prove the strict row; the strict bound needs Georgiou's argument (proof task filed). Earlier: **PROVED** | `EvacuationRows.DiskLower.Georgiou2022Asymmetric_disk_two_sr_lower` (5 Nov): the wireless adversary transferred (it reads only the found clause of `CommOk`); non-vacuity `sr_nonvacuous` (tour with no sender), `sr_smaller_cost` |
| 26 | `disk-two-sr` | `open_disk_two_sr_evacuation_0` | `True` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`) | `EvacuationRows.Open.<id>` (the question is not answered) |
| 27 | `two-exits-f2f` | `obligation_Pattanayak2018TwoExits_two_exits_f2f_0` | (withdrawn) | **NOT STATED (20 Nov 2026, audit #231, `RESULT_NOT_STATED`; before: STATED ONLY)** | no face-to-face upper theorem in [Pattanayak2018TwoExits] (Thms 2-3 assert agreement; §5.2 simulated) |
| 28 | `two-exits-f2f` | `obligation_lb_Pattanayak2018TwoExits_two_exits_f2f_0` | `RNeeds (1 + π/2)` | **PROVED** — 6 Nov 2026 | `EvacuationRows.TwoExits.Pattanayak2018TwoExits_two_exits_f2f_lower`; non-vacuity `TwoExits.nonvacuous`. |
| 29 | `two-exits-f2f` | `obligation_optimal_time_two_exits_f2f` | (withdrawn) | **NOT STATED (20 Nov 2026, audit #231, `RESULT_NOT_STATED`; before: STATED ONLY)** | the source claims no optimality (§6 p. 10); lower half row 28 PROVED |
| 30 | `two-exits-wireless` | `obligation_Pattanayak2018TwoExits_two_exits_wireless_0` | (withdrawn) | **NOT STATED (20 Nov 2026, audit #231, `RESULT_NOT_STATED`; before: STATED ONLY)** | no wireless upper theorem; `1 + π/3` refuted in the model (remark `EvacuationRows.TwoExits.two_exits_wireless_upper_false`) |
| 31 | `two-exits-wireless` | `obligation_lb_Pattanayak2018TwoExits_two_exits_wireless_0` | `RNeeds 2` | **PROVED** — 6 Nov 2026 | `EvacuationRows.TwoExits.Pattanayak2018TwoExits_two_exits_wireless_lower`; non-vacuity `TwoExits.nonvacuous`. |
| 32 | `two-exits-wireless` | `open_two_exits_wireless_evacuation_0` | `True` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`) | `EvacuationRows.Open.<id>` (the question is not answered) |
| 33 | `disk-two-speeds` | `obligation_Lamprou2020Fast_disk_two_speeds_0` | `∀ V ≥ 2, RClaimAt …` on the slice `v = V` (`v` = speed of robot 1), time `(1 + 2 arccos(−2/v))/v + √(1 − 4/v²)` (audit #224) | **PROVED (`RowsDiskTwoSpeeds.obligation_Lamprou2020Fast_disk_two_speeds_0`) — hub task 435, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: PROVED (`DiskTwoSpeeds.halfChord_upper`) — hub task 593, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY** (19 Nov 2026, audit #224; before: PROVED (WEAKENED)); proof submitted 21 Nov 2026 (hub task 593: `DiskTwoSpeeds.halfChord_upper`, MobilityMatters/Survey/Evacuation/Lemmas/DiskTwoSpeedsHalfChordAssembled.lean; independent automated review ok; coordinator acceptance pending); proof submitted 21 Nov 2026 (hub task 435: `RowsDiskTwoSpeeds.obligation_Lamprou2020Fast_disk_two_speeds_0`, MobilityMatters/Survey/Evacuation/Rows/DiskTwoSpeeds.lean; independent automated review ok; coordinator acceptance pending) | the WEAKENED Tour proof is retired; `Tour.Lamprou2020Fast_disk_two_speeds_0_weakened` stays as a solvability lemma (time unconstrained). New lower row `obligation_lb_Lamprou2020Fast_disk_two_speeds_0` (APPROVAL #61: `∃ c ∈ [2.745, 2.755), ∀ V ≥ c, RNeedsOn` on the slice, the FES bound of Lemma 15): next line |
| 33b | `disk-two-speeds` | `obligation_lb_Lamprou2020Fast_disk_two_speeds_0` | `∃ c ∈ [2.745, 2.755), ∀ V ≥ c, RNeedsOn …` on the slice `v = V`, the Half-Chord time | PROVED (`RowsDiskTwoSpeeds.obligation_lb_Lamprou2020Fast_disk_two_speeds_0`) — hub task 7304, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 095159be1), as generated, `c = 2.75`. Caveat: on `[2.75, 4.97)` the argument is ours, not the Matlab bound of the paper | [Lamprou2020Fast] §5.1, §5.3 |
| 34 | `disk-two-speeds` | `open_disk_two_speeds_evacuation_0` | `True` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`) | `EvacuationRows.Open.<id>` (the question is not answered) |
| 35 | `disk-priority-one` | `obligation_Czyzowicz2018GodSaveQueen_disk_priority_one_0` | `RClaim … (RBound.atMost 4.81855)` | **PROVED (`RowsDiskPriorityOne.obligation_Czyzowicz2018GodSaveQueen_disk_priority_one_0`) — hub task 428, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY** | `stmt_disk_priority_one_between` |
| 36 | `disk-priority-one` | `obligation_Georgiou2025WeightedDisk_disk_priority_one_1` | `RClaim … (RBound.atMost 4.81855)` | **PROVED (`RowsDiskPriorityOne.obligation_Georgiou2025WeightedDisk_disk_priority_one_1`) — hub task 428, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY** | `stmt_disk_priority_one_between` |
| 37 | `disk-priority-one` | `obligation_lb_Georgiou2025WeightedDisk_disk_priority_one_0` | `RNeeds 4.56797` | **STATED ONLY; NOT FORMALISED** (hub task 522, cancelled 21 Nov 2026: computer-assisted LP of [Georgiou2025WeightedDisk] Thm 1) | `stmt_disk_priority_one_between` (the lower end of the gap) |
| 38 | `disk-priority-one` | `open_disk_priority_one_evacuation_0` | `True` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`) | `EvacuationRows.Open.<id>` (the question is not answered) |
| 39 | `disk-priority-two` | `obligation_Czyzowicz2018GodSaveQueen_disk_priority_two_0` | `RClaim … (RBound.atMost 3.8328)` | **PROVED (`RowsDiskPriorityTwo.obligation_Czyzowicz2018GodSaveQueen_disk_priority_two_0`) — hub task 429, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY**; proof submitted 21 Nov 2026 (hub task 429: `RowsDiskPriorityTwo.obligation_Czyzowicz2018GodSaveQueen_disk_priority_two_0`, MobilityMatters/Survey/Evacuation/Rows/DiskPriorityTwo.lean; independent automated review ok; coordinator acceptance pending) | `stmt_disk_priority_two_between` |
| 40 | `disk-priority-two` | `obligation_lb_Czyzowicz2018GodSaveQueen_disk_priority_two_0` | `RNeeds 3.6306` | **PROVED (`RowsDiskPriorityTwo.obligation_lb_Czyzowicz2018GodSaveQueen_disk_priority_two_0`) — hub task 429, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY**; proof submitted 21 Nov 2026 (hub task 429: `RowsDiskPriorityTwo.obligation_lb_Czyzowicz2018GodSaveQueen_disk_priority_two_0`, MobilityMatters/Survey/Evacuation/Rows/DiskPriorityTwo.lean; independent automated review ok; coordinator acceptance pending) | `stmt_disk_priority_two_between` (the lower end of the gap) |
| 41 | `fetch-two-wireless` | `obligation_Georgiou2019SearchFetch_fetch_two_wireless_0` | ∀ α ∈ [0, π]: `RClaimAt` with `1 + π - α + 4 sin(α/2)` | REFUTED (SOURCE ERROR, [Georgiou2019SearchFetch] Theorem 2.1 at `α = π`; `EvacuationRows.Fetch.not_obligation_Georgiou2019SearchFetch_fetch_two_wireless_0_at_model`) — hub task 7301, accepted 26 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; accepting commit 2d4373e19): bound to `Fetch.wirelessModel` (treasure and exit are two hidden points) for every `α ∈ [0, π]`, as the source states it. True for `α ≤ 2π/3` (`Fetch.wireless_upTo`); open for `2π/3 < α < π`. Earlier: weakened (the generated obligation left the time unconstrained; degenerate: the treasure was the exit) | `EvacuationRows.Tour.Georgiou2019SearchFetch_fetch_two_wireless_0_weakened` (5 Nov), the old statement |
| 42 | `fetch-two-wireless` | `open_fetch_two_wireless_evacuation_0` | `True` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`) | `EvacuationRows.Open.<id>` (the question is not answered) |
| 43 | `fetch-two-f2f` | `obligation_Georgiou2019SearchFetch_fetch_two_f2f_0` | ∀ α ∈ [0, π]: `RClaimAt` with `1 + π - α/2 + 3 sin(α/2)` | PROVED (`EvacuationRows.Fetch.obligation_Georgiou2019SearchFetch_fetch_two_f2f_0`) — hub task 7301, accepted 26 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; accepting commit 2d4373e19): Theorem 3.1 for every `α ∈ [0, π]`, bound to `Fetch.f2fModel` (treasure and exit are two hidden points). Earlier: weakened (the generated obligation left the time unconstrained; degenerate: the treasure was the exit) | `EvacuationRows.Tour.Georgiou2019SearchFetch_fetch_two_f2f_0_weakened` (5 Nov), the old statement |

**Counts.**  Before this revision: seventeen rows, one per variant, each of them
carrying the survey's bound as a `stmt_…` proposition; no obligation of the
family was discharged.  Now: **forty-three** rows, one per obligation of
`Claims.evacuation` for these seventeen variants — **6 PROVED** (with the three-wireless upper row and, since 1 November, the two-wireless lower and optimality rows), **28 STATED ONLY**,
**9 PENDING model** (the nine open questions of the survey, which the Lean file
does not echo). The two-robot wireless, three-robot face-to-face and many-robot
face-to-face upper rows are the new discharges; lower rows remain unchanged. Earlier changes concerned the **shape** of the
generated statements (the real measure `cost` instead of the natural measure
`time`) and the number of obligations: the lower bounds and the tightnesses of
the variants whose bound is a plain number are now obligations of their own
(rows 2, 3, 8, 11, 14, 18, 21, 25, 28, 29, 31, 37, 40).

**The `stmt_…` propositions of this file are in the vocabulary of the model**
(`OptimalTime`, `OptimalTimeBetween` over the model's `Algo`, `Solves` and the
claimed time `alg.T`), and not in the shape of the generated obligations; they
carry the survey's bound, and the docstring of each says why it is not discharged.

## What is proved

| statement | Lean name | what it says |
|---|---|---|
| two-robot wireless upper | `TwoWireless.source_upper`, `TwoWireless.Assembled.source_upper` | concrete opposite-arc searches and clamped chord evacuation achieve `1+2π/3+sqrt 3`; full-world native export of the same protocol |
| many-robot face-to-face upper | `Sector.Assembled.all_teams_upper`, `source_upper` | for every positive k, one exact-k solver achieves real `3+2π/k` on the unchanged generated model; full numerical content preserved by the repaired generator/obligation; same A4 owner |
| three-robot wireless upper | `ThreeWireless.source_upper`, `ThreeWireless.Assembled.source_upper`, `bound_lt_422_div_100` | concrete Algorithm A3 achieves `3 + y + 1/200 < 4.22`; full-world native export of the same protocol |
| three-robot face-to-face upper | `ThreeSector.source_upper`, `ThreeSector.Assembled.source_upper`, `path_permanent` | concrete sector-scan/centre-rendezvous protocol achieves `3+2π/3`, with actual communication and permanent simultaneous completion |
| the trivial lower bound | `reaches_exit_ge_one`, `reaches_exit_ge_one'` | no robot reaches the exit before time `1`: the exit is at distance `1` from the centre, the robot starts at the centre and moves at unit speed |
| the lower bound on the evacuation time | `goalAll_ge_one`, `goalQueen_ge_one` | every evacuation, and every priority evacuation, takes at least time `1` |
| causality gives wireless | `Physical.wirelessComm` | a strategy that does not react to the exit before it is found is consistent with instant (wireless) communication |
| face-to-face is at least as strong as wireless | `FaceToFaceComm.wireless`, `F2FStrategy.wirelessComm` | the face-to-face strategies are a subset of the wireless ones (the order of the axis `communication`) |
| sender/receiver is at least as strong as wireless | `SenderReceiverComm.wireless` | the sender may always tell the receiver |
| priority is no harder than evacuation | `GoalAll.queen` | the order of the axis `goal` |
| the goals imply the tasks | `GoalAll.taskAll`, `GoalQueen.taskQueen`, `GoalFetch.taskFetch`, `GoalCrash.taskCrash` | solving a model means meeting the task of its variant (`model_<variant>_solves`) |
| the boundary is a circle of circumference `2π` | `circlePoint_mem_sphere`, `dist_circlePoint_sq`, `dist_circlePoint_le`, `exists_angle_in_range`, `exists_angle` | the chord between two points of the boundary is at most the arc between them, and every point of the boundary is at some angle in `[0, 2π]` |
| the model is not vacuous | `walkStrategy_valid`, `walkStrategy_solves`, `dist_walkPos_le`, `norm_walkPos_le` | **one robot evacuates the unit disk in `1 + 2π`**: it walks to the boundary and then around it, and it meets every exit within one full turn |
| packing | `packing_le` | `n` points of an interval of length `L`, pairwise at distance at least `d`, satisfy `n · d ≤ L + d` |
| the counting argument of the lower bound | `counting_bound` | if the `k` robots reach every point of a set `P` of exit positions, pairwise at distance at least `d`, by time `T`, then `|P| · d ≤ k · (T - 1 + d)` |
| the first discovery of the exit | `first_discovery_ge` | with `|P| ≥ k + 2`, some point of `P` is not reached before time `1 + d (|P| - k - 1)/k` |

## What is stated but not proved, and why

* the remaining sharp bounds of the survey (excluding the proved two-robot
  wireless, three-robot face-to-face and many-robot face-to-face upper rows): the upper bounds are
  algorithms whose paths have to be described and analysed (the chord that cuts
  across the disk, the interior detours of the face-to-face algorithm, the
  meeting point of two robots), and the lower bounds are the counting argument
  that hides the exit behind two unexplored points of the boundary;
* `stmt_first_discovery_ge` (the exit cannot be found before `1 + 2π/k`): the
  counting argument behind it **is** proved (`counting_bound` and
  `first_discovery_ge`, with the geometry of the boundary abstracted into the
  separation `d` of the points of `P`), but the instantiation with the `n` equally
  spaced points of the boundary -- whose separation is `2 sin (π/n)` -- is not
  proved here: it needs the modular arithmetic on `Fin n` and the monotonicity of
  the sine;
* `stmt_avg_one_robot` (the average time of one robot is `1 + π`): it is the
  mean of the arc the robot has to walk, which is a statement about the measure
  of the circle.

## Checking

```
lake build MobilityMatters.Survey.EvacuationDisk
lake env lean MobilityMatters/Survey/EvacuationDisk.lean
```

Both succeed: the build reports "Build completed successfully" and `lake env lean`
exits 0 with no error and no warning.  The file builds with no `sorry`, no `axiom`, and
the theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
