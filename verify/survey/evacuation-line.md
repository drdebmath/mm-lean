# Evacuation on the line and on the rays: status

Family `evacuation`, variants whose **domain** axis is `line` or `rays`
(`line-f2f`, `line-wireless`, `line-two-speeds-f2f`, `line-two-speeds-wireless`,
`line-sr`, `line-crash`, `rays-junction`).

The models are in `MobilityMatters/Survey/EvacuationLine.lean`
(namespace `MobilityMatters.Survey.EvacuationLine`); the obligations of the survey
are in `MobilityMatters.Formalization.Claims` (namespace `Claims.evacuation`).
The real wireless lower bound and derived optimality are now in
`Survey/EvacuationLineWirelessLower.lean`, `EvacuationLineWirelessUpper.lean`
and `EvacuationLineWirelessBridge.lean`. See `verify/line-wireless-ratio-three.md`.
The original lower/derived-optimality endpoints use the hand-written model.
They now additionally have exports over the repaired generated
`Survey.Evacuation.Models.model_line_wireless`; see
`verify/line-native-wireless-lower.md`.
The synchronized face-to-face upper-nine adapter is in
`Survey/EvacuationLineF2FUpper.lean`; its evidence and source qualifications
are in `verify/line-f2f-upper-nine.md`.

Both wireless upper-three and F2F upper-nine now also cover every well-formed
native instance, for each fixed k ≥ 2, in `Survey/EvacuationLineNative/`. The
assembler repairs only unit-speed all-robot line task deadlines to ratio times
distance; algorithms, admission, untimed goals and measured ratios are unchanged.
Four already-counted upper rows gain native exports, not four new rows. The two
wireless lower rows and derived optimality now also have native exports from two
legal admitted ±2 worlds, with genuine smaller-cost nonvacuity. One canonical
two-run infimum proof supports all these backend exports. Native F2F lower-nine,
distinct-speed normalization and rays remain open.
See `verify/line-native-upper-bridges.md`.
The rays upper/lower/optimality endpoints are in `Survey/EvacuationRaysBridge.lean`,
using the intrinsic star pseudo-metric and exactly `m` robots on `m ≥ 2` rays.
See `verify/rays-junction-ratio-three.md`. The lower specializes Observation 2
to the variant's `k=m`; its pointwise geometric component also allows other teams.

**5 November 2026:** the placeholder questions are now read as VACUOUS, the two
"PENDING model" rows are STATED ONLY with their reasons, and the priority and weighted
line variants have rows in `verify/survey/evacuation-tracker.md` (which overrides).

## The models

| variant | model | assumptions (as the survey records them) |
|---|---|---|
| `line-f2f` | `model_line_f2f (k : ℕ)` | domain = line, faults = none, speeds = equal |
| `line-wireless` | `model_line_wireless (k : ℕ)` | communication = wireless, domain = line, faults = none, speeds = equal |
| `line-two-speeds-f2f` | `model_line_two_speeds_f2f (v : ℝ)` | domain = line, faults = none, robots = two |
| `line-two-speeds-wireless` | `model_line_two_speeds_wireless (v : ℝ)` | communication = wireless, domain = line, faults = none, robots = two |
| `line-sr` | `model_line_sr` | communication = sr, domain = line, faults = none, robots = two, speeds = equal |
| `line-crash` | `model_line_crash (f : ℕ)` | communication = wireless, domain = line, faults = crash, speeds = equal |
| `rays-junction` | `model_rays_junction (m : ℕ)` | communication = wireless, domain = rays, faults = none, speeds = equal |

Every model is a `Formalization.Model` whose `assumptions` field is
`Claims.evacuation.assumptions_<variant>`, verbatim.

**The domain.** `Search.LineExit` (`1 ≤ |x|`) and `Search.RaysExit`
(`2 ≤ m ∧ 1 ≤ (e.2 : ℝ)`) are the two domains; the instances are the exit
positions `{x : ℝ // LineExit x}` and `{e : StarPoint m // RaysExit m e}`.  On the
rays, `Search.starDist` is made into a `PseudoMetricSpace` (`starPseudoMetricSpace`,
with `starDist_triangle` proved here), so that the shared speed bound
`Search.SpeedBounded` applies.

**The speeds.** `Search.EqualSpeeds` (the variants `speeds = equal`) and
`Search.DistinctSpeeds` (the two-speed variants, robot `i` with maximum speed
`v i`, `v 0 = 1`, `v 1 = v`).

**The communication.** `Search.FaceToFace`, `Search.SenderReceiver` and
`Search.Wireless` are the three models of `Search.Domains`.  The *wireless* model
is the causal reading of `Specs.Causal` (`WirelessComm γ := Causal γ`): the news
of the exit reaches every robot at once, as soon as some robot has found it.  For
*face-to-face* and *sender/receiver* the file uses the stronger, "deferred
decisions" reading: the behaviour of a robot is a function of its own history and
of the exits it has been told about, and it is told about an exit only by meeting
a robot that has found it (`FaceToFaceKnows`, `FaceToFaceComm`, which uses
`Search.FaceToFace`) or only by a sender (`SenderReceiverKnows`,
`SenderReceiverComm`, which uses `Search.SenderReceiver`).

**The faults.** `Search.CrashFaults` is used in the crash variant: the strategy
carries the reports `Search.Reports`, and at most `f` of them may fail to report
the exit (but never report a false one).  The goal of that variant is `GoalCrash`:
every robot that has not crashed reaches the exit.

**The goal and the measure.** The goal of the variants in which every robot must
leave is `GoalAll γ T d e`: every robot is at the exit `e` within the time
`T · d`, where `d` is the distance of the exit from the starting point.  The
measure `M.time A w` is `Nat.ceil A.T`, the **competitive ratio** the strategy
claims, rounded up; the models also set the Framework's **real** measure to the
ratio itself (`cost A _ := A.T`), because the competitive ratio of the survey is a
real number and not a number of rounds.  `M.agents A` is the number of robots,
`M.colours A = 0` and `M.bits A w = 0` (the robots are anonymous and use no
memory). These non-time measures are interface assignments, not proofs of
anonymous or memoryless implementability.

**Communication audit caveat.** The face-to-face and sender/receiver history
factorisations above are not certified operational communication restrictions:
access to an entire strict-past trajectory can recover its current point by
continuity. The wireless lower-bound proof uses only pre-discovery causality,
origin and speed, and does not rely on those factorisations.

## What the real measures changed (21 October 2026)

The obligations of this family are now stated on the real measure `cost`
(`RClaim`, `RNeeds` of the Framework), and the generator reads the bounds of the
survey off exactly where it can:

* the competitive ratio `9` of `line-f2f`, the ratio `3` of `line-wireless`, the
  ratio `3 + 2√2` of `line-sr`, the ratio `4 + 2√2` of `line-crash` and the ratio
  `3` of `rays-junction` are now on the real measure (`RBound.atMost 9`, `3`,
  `3 + 2√2`, `4 + 2√2`, `3`);
* the **lower bounds** of `line-f2f` (`9`), `line-wireless` (`3`) and `rays-junction`
  (`3`) are now obligations of their own (`RNeeds 9`, `3`, `3`), and so are the
  **tightnesses** (`obligation_optimal_time_line_f2f`, `…_line_wireless`,
  `…_rays_junction`);
* two lower bounds are **new obligations**: `obligation_lb_Czyzowicz2021GroupEvacuation_line_sr_0`
  (`RNeeds (3 + 2√2)`) and `obligation_lb_Kupavskii2018Lower_line_crash_0`
  (`RNeeds 5.232`, the survey's `≈ 5.233` rounded down);
* the bounds that mention a parameter of the instance are still unconstrained: the
  two-speed variants (`(1+3v)/(1-v)`, `9v`).  The crash variant is a special case: the
  survey records the ratios `≈ 7.437` for `(k,f) = (3,1)`, `7.254` for `(5,2)`, `7.147`
  for `(9,4)`, "tending to `4 + 2√2`", and the generator reads off that **limit**, so
  the generated statement asks for `4 + 2√2` — which is weaker than the survey's value
  for each of the finite instances.

**The `stmt_…` propositions of this file are stated in the natural measure**
(`Claim`, `NeedsRatio`, `ExactRatio` over `M.time`), and not in the shape of the
generated obligations; they carry the survey's bound in the vocabulary of the
model, which is what the file's docstrings say. A rounded lower bound
`NeedsRatio M 3` does not exclude real ratios such as 2.5. The new wireless
endpoints instead prove `3 ≤ T` and discharge real `RNeeds` and `RClaim`
statements directly, without rounding.

## The obligations

### How a status is decided

Every status is re-derived from the **current** Lean files
(`MobilityMatters/Survey/EvacuationLine.lean`, its `EvacuationLineWireless*`
modules, `EvacuationLineF2FUpper.lean`, `EvacuationLineNative/*.lean`, `EvacuationRaysBridge.lean` and the generated
`MobilityMatters/Formalization/Claims.lean`):

* **PROVED** — a theorem of the line-evacuation modules has the type
  `Claims.evacuation.obligation_<…> (model_<variant> …) rfl`, and the generated
  statement **carries** the survey's bound.
* **PROVED (WEAKENED)** — as above, but the generated statement leaves the measure
  **unconstrained** ("could not be read off automatically, so this obligation leaves
  that measure unconstrained"); the theorem then discharges a statement that says
  less than the survey's bound.
* **STATED ONLY** — the obligation is not discharged; the survey's claim is written
  down in the Lean file as a `stmt_…` proposition, with the reason it is not
  discharged in its docstring.
* **PENDING model** — the obligation is in `Claims.lean`, but the Lean file has
  neither a theorem for it nor a `stmt_…` proposition: it has still to be brought
  into the model of its variant.

The column "the generated statement" is the statement as it stands in
`Claims.lean`.

| # | variant | obligation in `Claims.evacuation` | the generated statement | status | the Lean proposition |
|---|---|---|---|---|---|
| 1 | `line-f2f` | `obligation_BaezaYates1995Parallel_line_f2f_0` | `RClaim … (RBound.atMost 9)` | **PROVED** | `DoublingAdapter.obligation_BaezaYates1995Parallel_line_f2f_0`, exactly two robots, normalized exit domain `abs(x) ≥ 1`. Reuses synchronized doubling to prove the numerical existential conclusion, not BY's different slowdown-and-fetch protocol or its stronger scale-free `D > 0` result. Simultaneous arrival is proved; permanent stopping is not. `Native.F2F.generatedClaims_BaezaYates1995Parallel_line_f2f_0` now exports the same upper over the full generated model after the deadline-unit repair. |
| 2 | `line-f2f` | `obligation_Chrobak2015GroupSearch_line_f2f_1` | `RClaim … (RBound.atMost 9)` | **PROVED** | `DoublingAdapter.obligation_Chrobak2015GroupSearch_line_f2f_1`, every fixed `k ≥ 2`, real exits `abs(x) ≥ 1`. All robots follow one synchronized exit-independent doubling path, with no messages, and occupy the exit at a shared witness time by `9*abs(x)`. Same adapter contract as row 1; no new doubling analysis or lower/optimality result. `Native.F2F.generatedClaims_Chrobak2015GroupSearch_line_f2f_1` and `nativeModelLineF2Fupper9 k hk` additionally cover the full generated model with exact-k resource bounds, actual distance-scaled arrival and original admission. |
| 3 | `line-f2f` | `obligation_lb_Bampas2019Speeds_line_f2f_0` | `RNeeds 9` | **PROVED** — 11 Nov 2026 | `EvacuationRows.LineF2FLower.lb_Bampas2019Speeds_line_f2f_0` (`Survey/EvacuationRows/LineF2FLower.lean`), over the generated `model_line_f2f`, every team: [Bampas2019Speeds] §3.2 (Lemma 3.3, Corollary 3.4) in a finite form — a robot at distance `d` at time `s` of the far-exit run forces the exit at distance `m = (s+d)/(c−1)` on the other side to have been found by `s − d − m` (face-to-face cone lemma, `Cone.agree_or_cone`, `agree_before`), and the distance/time ratio of its finder gains `(9−c)/36` (`key_ineq`, `iterate_false`). Non-vacuity: the doubling solver of every team `k ≥ 2`, cost `9` (`Native.F2F.nativeModelLineF2Fupper9`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Earlier: STATED ONLY (`stmt_lb_line_f2f_9`) |
| 4 | `line-f2f` | `obligation_lb_Chrobak2015GroupSearch_line_f2f_1` | `RNeeds 9` | **PROVED** — 11 Nov 2026 | `EvacuationRows.LineF2FLower.lb_Chrobak2015GroupSearch_line_f2f_1` (`Survey/EvacuationRows/LineF2FLower.lean`), over the generated `model_line_f2f`, every team: [Bampas2019Speeds] §3.2 (Lemma 3.3, Corollary 3.4) in a finite form — a robot at distance `d` at time `s` of the far-exit run forces the exit at distance `m = (s+d)/(c−1)` on the other side to have been found by `s − d − m` (face-to-face cone lemma, `Cone.agree_or_cone`, `agree_before`), and the distance/time ratio of its finder gains `(9−c)/36` (`key_ineq`, `iterate_false`). The same proposition as row 3 (one proof, two source exports). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Earlier: STATED ONLY (`stmt_lb_line_f2f_9`) |
| 5 | `line-f2f` | `obligation_optimal_time_line_f2f` | `RClaim … (RBound.exact 9) ∧ RNeeds 9` | **PROVED** — 11 Nov 2026 | `EvacuationRows.LineF2FLower.optimal_time_line_f2f` (`Survey/EvacuationRows/LineF2FLower.lean`), over the generated `model_line_f2f`, every team: [Bampas2019Speeds] §3.2 (Lemma 3.3, Corollary 3.4) in a finite form — a robot at distance `d` at time `s` of the far-exit run forces the exit at distance `m = (s+d)/(c−1)` on the other side to have been found by `s − d − m` (face-to-face cone lemma, `Cone.agree_or_cone`, `agree_before`), and the distance/time ratio of its finder gains `(9−c)/36` (`key_ineq`, `iterate_false`). Upper half: the two-robot doubling solver, declared cost exactly `9` (`Native.F2F.solver_cost`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Earlier: STATED ONLY (`stmt_optimal_line_f2f`) |
| 6 | `line-wireless` | `obligation_BaezaYates1995Parallel_line_wireless_0` | `RClaim … (RBound.atMost 3)` | **PROVED** | `line_wireless_result` (over `model_line_wireless 2`): the two robots search in opposite directions, the one that finds the exit tells the other, which turns around; `opposite_goal`.  The theorem discharges row 7 literally -- the two obligations are the *same* proposition over the same model. `Native.Wireless.sourceUpperBY1995_line_wireless_0` now also supplies the generated-model export with actual distance-scaled success. |
| 7 | `line-wireless` | `obligation_Bampas2019Speeds_line_wireless_1` | `RClaim … (RBound.atMost 3)` | **PROVED** | `line_wireless_result` (over `model_line_wireless 2`): the two robots search in opposite directions, the one that finds the exit tells the other, which turns around; `opposite_goal`. `Native.Wireless.sourceBampas2019Speeds_line_wireless_1` additionally proves the generated-model upper, choosing exactly two unit-speed robots. |
| 8 | `line-wireless` | `obligation_lb_Czyzowicz2021GroupEvacuation_line_wireless_0` | `RNeeds 3` | **PROVED** | `WirelessBridge.czyzowicz_lower`, every fixed `k ≥ 2`: real ratio-three lower bound from both opposite exits at any positive radius. Radius two covers the source's strict distance convention; arbitrarily far counterexamples and an eventual additive-deadline version are proved. Nonvacuity: one cloned strategy solves every legal exit; smaller claimed costs remain admitted. `Native.WirelessLower.sourceCzyzowicz2021GroupEvacuation_line_wireless_0` now proves the native lower from legal admitted same-shape ±2 worlds and actual pre-discovery agreement, not a global invalid-target extension. |
| 9 | `line-wireless` | `obligation_lb_Bampas2019Speeds_line_wireless_1` | `RNeedsAt` on team `2`: `3` | **PROVED** | `WirelessBridge.bampas_lower_two`, exactly two unit-speed robots: export of the same canonical lower bound as row 8, not another independent result. `Native.WirelessLower.sourceBampas2019Speeds_line_wireless_1` also discharges the native row: its positive-team generalization includes the paper's exactly-two, unit-speed case; the generalization is not attributed to Bampas. Audit #227 (20 Nov 2026): the row is restricted to its source's two robots (`LOWER_TEAM_TABLE`); both exports (`WirelessBridge.bampas_lower_two`, `Native.WirelessLower.sourceBampas2019Speeds_line_wireless_1`) re-proved on the restated row (the claimed cost is the constant `T`). |
| 10 | `line-wireless` | `obligation_optimal_time_line_wireless` | `RClaim … (RBound.exact 3) ∧ RNeeds 3` | **PROVED** | `WirelessBridge.wireless_optimal`, every fixed `k ≥ 2`: derived exactness from the new real lower bound and the existing opposite-direction upper witness, extended by cloning. All robots are simultaneously at the exit at `3*abs(x)`; no permanent-occupancy theorem is claimed. `Native.WirelessLower.sourceOptimal_time_line_wireless` now supplies generated-model optimality, and `nativeModelLineWirelessOptimal3 k hk` exposes each exact-k upper for k ≥ 2 plus the all-algorithm native lower. The admitted cost-two candidate and uniform cost-three solver coexist in that same model. |
| 11 | `line-two-speeds-f2f` | `obligation_Bampas2019Speeds_line_two_speeds_f2f_0` | `RClaimAt … (0 < v ≤ 1) ((1+3v)/(1−v) if v ≤ 1/3 else 9v)`, `v = realParam (.speedOf 1)` (since 11 Nov 2026) | PROVED — 11 Nov 2026: exactly as generated, by the algorithm `A*` of [Bampas2019Speeds] (Theorem 3.11's upper half), after the assembler fix `speedBound` and the restored bound (`REAL_PARAM_VARIANTS`). Before: PROVED (WEAKENED: ratio unconstrained) | `LinearSearch.TwoSpeedsBampas.obligation_Bampas2019Speeds_line_two_speeds_f2f_0` (old statement: `Repaired.Bampas2019Speeds_line_two_speeds_f2f_0_weakened`) |
| 12 | `line-two-speeds-wireless` | `obligation_Bampas2019Speeds_line_two_speeds_wireless_0` | `RClaimAt … (0 < v ≤ 1) ((1+3v)/(1−v) if v ≤ √17−4 else (2+v+√(v²+8v))/2)` (since 11 Nov 2026) | PROVED — 11 Nov 2026: exactly as generated: the strategy reads `v` and runs `A*` for `v ≤ √17−4` and `B*` ([Bampas2019Speeds] Section 4.1: the fast robot at `v' = (√(v²+8v)−v)/2`, the slow one at `v` the other way, the finder tells the other one at once) above. Before: STATED ONLY (12 Nov, faithful drop from PROVED (WEAKENED)) | `LinearSearch.TwoSpeedsWireless.obligation_Bampas2019Speeds_line_two_speeds_wireless_0` (old statement: `Repaired.Bampas2019Speeds_line_two_speeds_wireless_0_weakened`) |
| 13 | `line-sr` | `obligation_Czyzowicz2021GroupEvacuation_line_sr_0` | `RClaim … (RBound.atMost (3 + 2√2))` | **PROVED** — 11 Nov 2026 (remaining-rows lane): the generated `RClaim … (atMost (3 + 2√2))` exactly. Before: STATED ONLY | `EvacuationRows.LineRows.Czyzowicz2021GroupEvacuation_line_sr_0`: [Czyzowicz2021GroupEvacuation] Thm 1 — sender (robot `0`, the only sender) `(√2-1)t`, receiver `-t`; a sender that finds the exit transmits (`SenderReceiver`, sender to receiver at any distance) and the receiver walks to it: `(3+2√2)x`; a receiver that finds it at `-d` catches the sender at `M = 2d/(2-√2)` (`recvPos_meet`, face to face) and both walk to the exit: `(3+2√2)d`. `proof/evacuation-remaining-rows.md` |
| 14 | `line-sr` | `obligation_lb_Czyzowicz2021GroupEvacuation_line_sr_0` | `RNeeds (3 + 2√2)` | **PROVED** — 11 Nov 2026 | `EvacuationRows.LineSRLower.lb_Czyzowicz2021GroupEvacuation_line_sr_0` (`Survey/EvacuationRows/LineSRLower.lean`), over the generated `model_line_sr`, every choice of senders: [Czyzowicz2021GroupEvacuation] Theorem 14 with the two `lim sup` rates replaced by a two-type backward iteration — an *F* robot (learns only face to face) at distance `d` at time `s` of the far-exit run forces a robot at the opposite exit `m = (s+d)/(c−1)` by `s − d − m` (cone, `f_cone`); an *N* robot (the receiver) forces that, or its sender there by `s`; the potential `P(F,a) = a`, `P(N,b) = (1+b)/(c−1) − κ` gains a fixed amount per step because `cθ² − (c−1)θ + 1 > 0` exactly when `c < 3 + 2√2` (`psiphi_gain`). Non-vacuity: `LineRows.Czyzowicz2021GroupEvacuation_line_sr_0` (ratio `3 + 2√2`), same model. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Earlier: STATED ONLY (adversary not formalised) |
| 15 | `line-sr` | `obligation_optimal_time_line_sr` | `RClaim … (RBound.exact (3 + 2√2)) ∧ RNeeds (3 + 2√2)` | **PROVED** — 11 Nov 2026 | `EvacuationRows.LineSRLower.optimal_time_line_sr`: upper half `LineRows.senderReceiverAlgo` (declared cost exactly `3 + 2√2`), lower half row 14. Earlier: STATED ONLY (`stmt_optimal_line_sr`) |
| 16 | `line-sr` | `open_line_sr_evacuation_0` | `True` (the question does not name a measure the model can state) | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`; the survey's question is not settled; `EvacuationRows.Open.<id>`) | stmt_open_line_sr (a comment since 25 Dec 2026) |
| 17 | `line-crash` | `obligation_Czyzowicz2021NearMajority_line_crash_0` | `RClaim … (RBound.atMost (4 + 2√2))` | **STATED ONLY** | `stmt_result_line_crash` (the ratio of the survey for the finite instances, `≈ 7.437` for `(k,f) = (3,1)`, is a function of the parameters; the generated statement asks for the limit `4 + 2√2`) |
| 18 | `line-crash` | `obligation_lb_Kupavskii2018Lower_line_crash_0` | `RNeeds 5.232` | **STATED ONLY** — 6 Nov 2026 | Fault-aware communication was repaired; the crash-search adversary is not formalised. See tracker row 76. |
| 19 | `line-crash` | `open_line_crash_evacuation_0` | `True` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`; the survey's question is not settled; `EvacuationRows.Open.<id>`) | stmt_open_line_crash (a comment since 25 Dec 2026) |
| 16 | `rays-junction` | `obligation_Brandt2020Rays_rays_junction_0` | `∀ k ≥ 2, RClaimAt (Bound.exact k) … (realParam .rays w = k) 3` | PROVED (`RaysJunction.rays_upper`) — hub task 388, accepted 20 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Audit #228 (20 Nov 2026): restated on the slice m = k (EV-rays-deadline: deadline `raysBound(m)·d`). The former proof `RaysBridge.brandt_upper` (hand-written per-`m` model) is retired to the remark `RaysBridge.brandt_upper_perM`; it cannot carry the restated row (realParam unset, team fixed at m). Proved on the generated model by hub task 388. |
| 17 | `rays-junction` | `obligation_lb_Brandt2020Rays_rays_junction_0` | `RNeedsAt (team, rays) (team ≤ rays) 3` | PROVED (`RaysJunction.rays_lower`) — hub task 388, accepted 20 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Audit #228 (20 Nov 2026): restated on k ≤ m (Obs. 2). The former proof `RaysBridge.brandt_lower` is retired to the remark `RaysBridge.brandt_lower_perM` (vacuous on the hand-written model under the restated row). Proved on the generated model by hub task 388. |
| 18 | `rays-junction` | `obligation_optimal_time_rays_junction` | upper of row 16 ∧ lower of row 17 | PROVED (`RaysJunction.rays_optimal`) — hub task 388, accepted 20 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Audit #228 (20 Nov 2026): the conjunction of the restated rows 16-17; the former `RaysBridge.rays_optimal` is retired to the remark `RaysBridge.rays_optimal_perM`. Proved on the generated model by hub task 388. |
| 19 | `rays-junction` | `open_rays_junction_evacuation_0` | `True` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`; the survey's question is not settled; `EvacuationRows.Open.<id>`) | stmt_open_rays_off_junction (a comment since 25 Dec 2026) |
| 20 | `rays-junction` | `open_rays_junction_evacuation_1` | `True` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder `True`; the survey's question is not settled; `EvacuationRows.Open.<id>`) | stmt_open_rays_fewer_robots (a comment since 25 Dec 2026) |

**Counts (29 October 2026).** The **24** obligation/question rows contain
**10 PROVED**, **8 STATED ONLY**, **2 PENDING model**, and **4 DISCHARGED
(trivially)** placeholder questions. Three newly proved rows are two source
exports of **one canonical lower bound** and its derived exactness; they are
not three independent results. The two pre-existing wireless upper-bound rows
reuse one upper witness. The two newly proved face-to-face upper rows reuse one
doubling task adapter, not two independent analyses. The three rays rows use
one verified upper construction, the shared line/rays lower argument, and
derived optimality; they are not three independent proofs. Targeted Lean/axiom checks
and independent read-only Sol reviews support these endpoints; no clean
full-library build is claimed.

**What changed.**  The survey data gained two results on the variants `line-f2f` and
`line-wireless` (the introductory results of [BaezaYates1995Parallel], and the second
lower bound of each of the two variants), and the generator renumbered the obligations of
those variants: the rows above carry the **current** names. In this latest
revision rows 8–10 change from stated to proved through the new wireless bridge,
and rows 1–2 through the synchronized doubling adapter. The three rays numerical
rows are now proved at `k=m≥2`. All other lower/upper claims retain their previous status.  What changed is the *shape* of
the generated statements (the real measure `cost` instead of the natural measure `time`),
the two new lower-bound obligations, and the status of the open questions, which are
placeholders and are therefore discharged trivially.

## What is proved

### The trivial lower bound

| lemma | content |
|---|---|
| `reaches_exit_ge_dist` | a robot that starts at the origin and moves at speed at most `1` cannot be at the exit `x` before the time `|x|` |
| `line_needs_ratio_one` | no line strategy with a competitive ratio below `1` evacuates every instance (the general form) |
| `line_wireless_ratio_ge_one` | the same, for the model `model_line_wireless` |
| `line_f2f_ratio_ge_one` | the same, for the model `model_line_f2f` |
| `line_sr_ratio_ge_one` | the same, for the model `model_line_sr` |

The lower bound is stated with `NeedsRatio` (defined in the file), which is the
shape of a lower bound on the competitive ratio: *no strategy with a ratio below
`r` evacuates every instance*.  The generated obligation `Needs M … r` of the
framework reads, with a measure that does not depend on the instance, "a strategy
that claims less than `r` fails in *every* instance", which is stronger than the
survey's claim and is not the statement of the papers; the `stmt_lb_…` propositions
below therefore use `NeedsRatio`.  The generated lower bounds of this family are
now of the shape `RNeeds M r` — the **supremum** reading: every strategy that
meets the goal in every instance has a ratio that comes arbitrarily close to `r`.

### The two-robot wireless strategy on the line (competitive ratio `3`)

`oppositeStrategy : LineWirelessStrategy 2` is the strategy of
[Chrobak2015GroupSearch] for the line with wireless communication: robot `0`
goes to the right and robot `1` to the left; the robot that finds the exit tells
the other (wirelessly), and the other turns around and goes to the exit.

| lemma | content |
|---|---|
| `opp0_zero`, `opp1_zero` | the robots start at the origin |
| `opp0_speed`, `opp1_speed` | both robots move at unit speed (`Search.SpeedBounded`) |
| `opp0_reaches`, `opp1_reaches` | the robot that goes towards the exit is at it after `|x|` time units |
| `opp0_initial`, `opp1_initial` | before the exit is found, robot `0` is at `s` and robot `1` at `-s` |
| `opp0_ge`, `opp1_ge` | a robot is at the exit only after at least `|x|` time units |
| `opposite_reached_iff` | **the exit is found at time exactly `|x|`** |
| `opposite_causal` | the strategy is causal (`Specs.Causal`): the robots do not react to the exit before it has been found |
| `opposite_goal` | **every robot is at the exit within the time `3 |x|`** |
| `line_wireless_result` | the survey's obligation for `line-wireless` (`RClaim … (RBound.atMost 3)` over `model_line_wireless 2`) |

The strategy claims the ratio `3` (`oppositeStrategy.T = 3`), and the model's real
measure is the claimed ratio (`cost A _ := A.T`), so the obligation is discharged
with the *exact* value `3` the survey records.

### The star metric

| lemma | content |
|---|---|
| `starDist_self`, `starDist_comm` | `Search.starDist` is symmetric |
| `starDist_triangle` | the **triangle inequality** in the star |
| `starPseudoMetricSpace` | `StarPoint m` is a pseudo-metric space, so that the shared `Search.SpeedBounded` applies to the rays |

### The rays strategy (defined, not yet proved)

`raysRadius`, `raysRay` and `raysPos` define the strategy of
[Brandt2020Rays] (Observation 1): every robot explores its own ray; when one of
them finds the exit, the others come back to the junction and go to the exit.
`raysRadius_nonneg` (the radius is never negative) is proved; the speed bound in
the star metric, the causal reading and the goal are not, so the strategy is not
yet an element of the model `model_rays_junction`.

## Why the other results are stated and not proved

* **`line-f2f`, competitive ratio `9`.**  The strategy is the *doubling group
  search*: the robots move together, exploring to distance `1, 2, 4, …` on each
  side of the origin.  Its analysis is the cow-path computation, and it is not
  formalised in this file (the trajectory of the group is a piecewise-linear
  function whose breakpoints are the powers of two).  The lower bound `9` is
  Theorem 3.11 of [Bampas2019Speeds] (a full proof of `9d - o(d)`).
* **`line-two-speeds-*`.**  The optimal strategies of [Bampas2019Speeds] are
  two-speed protocols whose analysis is a piecewise computation in `v`; they are
  not formalised here.
* **`line-sr`.**  The protocol of [Czyzowicz2021GroupEvacuation] gives `3 + 2√2`;
  it is not formalised here.
* **`line-crash`.**  The protocol of [Czyzowicz2021NearMajority] handles `2f + 1`
  robots of which `f` may fail to report the exit; it is not formalised here.
* **`rays-junction`.**  The strategy of [Brandt2020Rays] (Observation 1) is
  simple — every robot explores its own ray, and when one of them finds the exit
  the others come back to the junction and go to the exit — but the speed bound
  in the star metric and the causal reading of the strategy are not proved here.

## Caveats

* The measure `M.time A w` is the **claimed** competitive ratio of the strategy
  (`Nat.ceil A.T`), rounded up.  A strategy that claims more than it achieves
  therefore has a larger measure, and the lower-bound obligations (`Needs …`)
  are statements about strategies that *claim* a smaller ratio: they are implied
  by the survey's lower bounds, and they are the right shape for the
  competitive ratio.  The real measure `cost A _ := A.T` is the same number
  without the ceiling.
* The `stmt_…` propositions of this file are in the natural measure; the
  generated obligations are on the real measure `cost`.  The two differ only in
  the rounding of the ratio (`Nat.ceil`), except where the survey's bound is a
  function of a parameter of the instance (the two-speed ratios), in which case
  the generated statement leaves the measure unconstrained.
* The `World` of the line models is the exit position itself, so the "size" of an
  instance is `0` (the domain is continuous) and its "degree" and "number of
  edges" are `0` as well.
* The two-speed models take the speeds as a parameter `v`; the survey's bounds
  are stated for `0 < v ≤ 1`, and the model does not enforce `v ≤ 1` (the
  strategies in the model are required to respect the speeds they are given).

## Checks

* `lake build MobilityMatters.Survey.EvacuationLine` succeeds
  ("Build completed successfully").
* `lake env lean MobilityMatters/Survey/EvacuationLine.lean` exits 0, with no error;
  it prints 24 linter warnings (unused variable names, deprecated `if_pos`/`if_neg`
  and `<;>` usages).

## Audit #228 (20 Nov 2026)

Audit #228 (19 Nov 2026): evacuation on rays used the absolute deadline alg.T (EV-rays-deadline), so the
rays upper rows were false and the lower rows vacuous; with raysBound(m)·d and the rows read on m = k
(upper, Obs. 1) and k ≤ m (lower, Obs. 2), [BFRW20] is stated; the hand-written per-m bridges
(EvacuationRaysUpper/PairLower/Bridge) cannot prove the restated rows (realParam unset, agents = m) and
are retired to remarks (`*_perM`) pending a proof task; the square rows ([C15] Thms 6 and 9) are FAITHFUL.
The ownership record `rays-junction-evacuation-upper-three` (data/source-result-validation.json) is
retired (evidence changed, not re-hashed).
