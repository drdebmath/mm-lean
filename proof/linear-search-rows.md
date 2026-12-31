# Linear search rows — session progress

Date: 11 Nov 2026. Family `linear_search`. Generated statements in
`MobilityMatters/Formalization/Claims.lean`.

## Proved

Both theorems use only `propext`, `Classical.choice`, `Quot.sound`.

* `TwoSpeeds.obligation_Chrobak2015GroupSearch_two_speeds_0` — **PROVED — 11 Nov 2026**.
  Restored `RClaimAt` on `realParam (.speedOf 1) ≥ 1/3` with bound `9`.
  (25 Nov 2026, hub task 279: the row is restated to `9v` and proved by `A*` as
  `TwoSpeedsBampas.obligation_Chrobak2015GroupSearch_two_speeds_0`; this ratio-9 proof is now
  `TwoSpeeds.mimicry_ratio_nine_two_speeds`.)
  The mimicry strategy of `Proofs.lean` (both robots walk the doubling path; the
  slow robot uses its own speed `v`) already solves every well-formed instance
  with claimed ratio `9`. Every such instance has `0 < v ≤ 1`, so the subdomain
  `v ≥ 1/3` is included. The deadline is normalised by the slow speed.
  File: `MobilityMatters/Survey/LinearSearch/TwoSpeeds.lean`.
  Qualify `Models.model_two_speeds`: the parent namespace
  `Survey.LinearSearch` also defines `model_two_speeds`, and that one is the
  hand-written model.

* `Rays.obligation_BaezaYates1993Searching_rays_0` — **PROVED — 11 Nov 2026**.
  Restored `RClaimAt` with ratio `1 + 2·m^m/(m−1)^{m−1}`, `m = realParam .rays`.
  Cyclic geometric strategy, expansion `α = m/(m−1)`, stage `j` walks ray
  `j mod m` out to depth `α^j` and back. The trajectory depends only on `m`.
  The measured cost is `raysBound`, not a single `T`.
  File: `MobilityMatters/Survey/LinearSearch/Rays.lean`.
  Qualify `Models.model_rays` for the same shadowing reason.

## Not proved

* Cow-path line, ratio `9`. Already **PROVED** (`obligation_BaezaYates1993Searching_line_0`
  and its lower bound). Not redone.

* `obligation_lb_BaezaYates1993Searching_rays_0` and `obligation_optimal_time_rays`.
  Shape defect, not a survey refutation. See below. Left **STATED ONLY**.

* Crash, `obligation_Czyzowicz2019FaultyLine_line_crash_0`. One statement quantifies
  over both teams `k = 2` and `k = 3` (`ρ = 4/k` at `f = 1`). For `k = 2` the bound
  is `9`. For `k = 3` it is `1 + (8/3)·4^(1/3)`, the proportional schedule, which is
  not formalised. `k = 2` alone does not discharge the row.

* Kao, line and rays. The assembled model can state finite-support randomness
  (`SearchDistribution`, cost `dist.expect`). The generated line bounds are the
  rounded decimals `(45912 : ℝ) / 10000` and `(45910 : ℝ) / 10000`, not a closed
  form. The rays bound is an infimum over `γ > 1`. SmartCow is not formalised.

* Byzantine lower bound `522/100` and `open_line_byzantine_linear_search_0`
  (the placeholder `True`). Left as they stand.

## Ray lower bound (shape)

`SameShape` and `SameShapeUpToFaults` include `ray` and `radius`. On the star
those two fields are the target. A strategy may go straight to
`rayPoint rays ray radius` and claim `raysBound = 1`. For `m ≥ 2` the survey
ratio is at least `9`, so `RNeedsAt` of that ratio is false in this model, and
so is the optimality conjunction.

Assembler fix, in `MobilityMatters/Assemble/Search.lean` (not edited here): drop
`ray` and `radius` from both shape predicates; keep `rays`. The spiral above
does not read them, so the upper bound remains valid after that fix.

No Lean counterexample file was added. The negation is not booked.

## Builds

* `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.LinearSearch.TwoSpeeds`
  exit 0 (an earlier run exited 1 on the shadowed `model_two_speeds`).
* `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.LinearSearch.Rays`
  exit 0.
* `lake env lean /tmp/ls-axioms.lean` exit 0. Axioms as above.

Import lines to add to `MobilityMatters.lean` (not added):

```
import MobilityMatters.Survey.LinearSearch.TwoSpeeds
import MobilityMatters.Survey.LinearSearch.Rays
```

## Session 2 (11 Nov 2026) — rays lower bound

Plan (potential proof, no normalisation of strategies):
* reference instance far away (radius `H`); the robot of every nearer instance follows the
  reference trajectory `g` until it finds its target, so `g` hits every probe
  `rayPoint m i (Λ β^j)` by time `R·depth` (`R = raysBound m`, supposed `< 1 + 2K`,
  `K = m^m/(m−1)^(m−1)`).
* origin times `t_0 = 0 < t_1 < …`: between two of them only one ray gets new probes
  (crossing lemma: going from one ray to another passes the junction).
* potential `Φ_n = m log(t_n/2) − Σ_i log Ê_i(t_n)` (Ê = deepest probe visited, Λ/β if none):
  each step raises Φ by ≥ log(K/c), `c = (R−1)β/2 < K`, because `(1+y)^m/y ≥ K`; and
  `Φ_n ≤ m log c` since `t_n ≤ 2c·Ê_i`. Too many steps → contradiction.
* Progress: `MobilityMatters/Survey/LinearSearch/RaysLower.lean` — `pure_rays` (the lower bound
  for one Lipschitz path of the star, potential argument) compiles, axioms clean. Next: the
  common-trajectory lemma (`follow`) and the model glue.
* **Done (11 Nov 2026):** `RaysLower.obligation_lb_BaezaYates1993Searching_rays_0` and
  `RaysLower.obligation_optimal_time_rays` PROVED; `LEAN_NUM_THREADS=2 lake build
  MobilityMatters.Survey.LinearSearch.RaysLower` exit 0; axioms propext, Classical.choice,
  Quot.sound. Import to add: `import MobilityMatters.Survey.LinearSearch.RaysLower`.
* Target 3 (crash line, `k = 2, 3`): plan — `k = 2`: both robots run the 2-ray spiral of
  `Rays.lean` (doubling, ratio 9); `k = 3`: proportional schedule, three zigzags of
  expansion 4 with scales `τ0 r^j` (`τ0 = 1/8`, `r = 4^{2/3}`); a point at depth `y` beyond
  the tip `A r^n` is reached by the robots turning at `A r^{n+1}`, `A r^{n+2}` by
  `(2/3) A r^{n+2} + y ≤ ((8/3)4^{1/3} + 1) y`. File `Survey/LinearSearch/CrashLine.lean`.
* **Done (11 Nov 2026):** `CrashLine.obligation_Czyzowicz2019FaultyLine_line_crash_0` compiles
  (`lake env lean`), axioms clean. `k = 2`: both robots on `Rays.spiralPos 2`; `k = 3`:
  `P3 j = lpos 4 (r^j/8)`, `bound_three` shows the generated rpow expression is
  `(8/3)·4^{1/3} + 1`.

### Session 2 — summary

| row | theorem | status |
|---|---|---|
| `obligation_lb_BaezaYates1993Searching_rays_0` | `RaysLower.obligation_lb_BaezaYates1993Searching_rays_0` | **PROVED — 11 Nov 2026** |
| `obligation_optimal_time_rays` | `RaysLower.obligation_optimal_time_rays` | **PROVED — 11 Nov 2026** |
| `obligation_Czyzowicz2019FaultyLine_line_crash_0` | `CrashLine.obligation_Czyzowicz2019FaultyLine_line_crash_0` | **PROVED — 11 Nov 2026** |

The rays lower bound is proved for an arbitrary admissible strategy of the generated model
(no normalisation to cyclic strategies). Key lemmas of `RaysLower.lean`: `follow` (common
trajectory, from `CommOk`), `crossing` (a path of the star changes rays only through the
junction; separating function `sep`, cosine bound `cos_dich`), `Probes.step`,
`Probes.Psi_le`, `Probes.Psi_step` (the potential `(t/2)^m/∏Ê_i`), `galK_bernoulli`
(`(1+y)^m ≥ K y`), `pure_rays`, `rayRatio_le_raysBound`.

Not done: `obligation_lb_Kupavskii2018Lower_line_crash_0` and the `RNeedsAt` half of
`obligation_optimal_time_line_crash` (the lower bound of [Kupavskii2018Lower]); not attempted.

Files: `MobilityMatters/Survey/LinearSearch/RaysLower.lean`,
`MobilityMatters/Survey/LinearSearch/CrashLine.lean`.  Imports to add to `MobilityMatters.lean`:

```
import MobilityMatters.Survey.LinearSearch.RaysLower
import MobilityMatters.Survey.LinearSearch.CrashLine
```

Builds: `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.LinearSearch.RaysLower` exit 0;
`LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.LinearSearch.CrashLine
MobilityMatters.Survey.LinearSearch.RaysLower` exit 0 (no warnings in either file);
`#print axioms` on the three row theorems: propext, Classical.choice, Quot.sound.
Tracker: `verify/survey/linear-search.md` rows 4 and 8 (both tables), the G7 table, the note
on the shape fix.

## Session 3 (11 Nov 2026) — crash lower bound (Kupavskii–Welzl), Byzantine row

Generated statement (`Claims.linear_search.obligation_lb_Kupavskii2018Lower_line_crash_0`):
`RNeedsAt M (team) (2 ≤ team < 4) (2ρ^ρ/(ρ−1)^{ρ−1} + 1)`, `ρ = 4/team`; cost = `alg.T`.
So: `k = 2` → `T ≥ 9`, `k = 3` → `T ≥ (8/3)·4^{1/3} + 1` (the values of `bound_two`,
`bound_three`). Plan:
* reference run (far target, no fault); a target `x` with faulty set `F` (|F| ≤ 1) is first
  reached by a non-faulty robot at a time when every robot still follows the reference run
  (`CommOkF .crash`: news only from non-faulty finders). So every `x` is visited by two
  distinct reference paths within `T|x|` (take `F = ∅`, then `F = {first}`).
* `k = 2`: reference robot 0 visits every point → `RaysLower.pure_rays` with `m = 2` (`T ≥ 9`).
* `k = 3`: pigeonhole → for each `y`, one robot visits both `±y` (KW's ±-cover, `s = 1`).
  Per robot, cover time `T(y)`, last side `σ`, far depth `c(y)` (max on the other side by `T(y)`),
  load `ℓ(y) = (T(y) − y)/2`: `ℓ ≤ μy` (`μ = (λ−1)/2`), `y ≤ c ≤ ℓ`, and
  `c(y) < z ⇒ ℓ(y) + c(z) ≤ ℓ(z)` (same robot). Frontier `a_{n+1} = (1+η)c(a_n)`; potential
  `∏_r (ε + load_r)/c(a_n)^3 ≤ (ε+μ)^3`, grows by `Kk/ν³` per step,
  `Kk = 256/27` from `27u⁴ − 256x(u−x)³ = (4x−u)²((4x−5u)² + 2u²)`. No strategy normalisation.
* Progress: `MobilityMatters/Survey/LinearSearch/CrashLower.lean` — `cover_struct`, `load_first`,
  `load_step`, `potential_core`, `pure_three`, `follow_team`, `reach_on_ref` compile. Next: the
  bounds for `k = 2, 3` and the rows.
* **Done (11 Nov 2026):** `CrashLower.obligation_lb_Kupavskii2018Lower_line_crash_0` and
  `CrashLower.obligation_optimal_time_line_crash` PROVED; `LEAN_NUM_THREADS=2 lake build
  MobilityMatters.Survey.LinearSearch.CrashLower` exit 0, no warnings in the file; axioms
  propext, Classical.choice, Quot.sound. Booked in the G7 table of the tracker.
* Byzantine `RNeeds (522/100)`: checking — the generated statement drops the source's
  precondition `k = 3, f = 1`.
* Byzantine `obligation_lb_Kupavskii2018Lower_line_byzantine_0` (`RNeeds M (522/100)`):
  **false as generated**, left STATED ONLY (statement defect, not booked). The source's
  precondition `k = 3, f = 1` (in the `Claims.lean` comment) is dropped: `RNeeds` ranges over
  every team, and the four-way team (two robots to each side) is admissible for
  `axes_line_byzantine` with cost `1`. Machine check outside the library:
  `scratch/linear-search-byzantine-lb-false.lean` (`byz_lb_false`, axioms clean). Generator fix:
  `RNeedsAt M team (team = 3) (522/100)`; then it follows from `CrashLower` (same `Solves`;
  with `lies := none` the faulty robot is silent, so `CommOkF .byzantine` yields the same common
  reference run) and `T3 ≈ 5.2336 ≥ 5.22`.

### Session 3 — summary

| row | theorem | status |
|---|---|---|
| `obligation_lb_Kupavskii2018Lower_line_crash_0` | `CrashLower.obligation_lb_Kupavskii2018Lower_line_crash_0` | **PROVED — 11 Nov 2026** |
| `obligation_optimal_time_line_crash` | `CrashLower.obligation_optimal_time_line_crash` | **PROVED — 11 Nov 2026** |
| `obligation_lb_Kupavskii2018Lower_line_byzantine_0` | — | STATED ONLY (false as generated) |

File: `MobilityMatters/Survey/LinearSearch/CrashLower.lean`. Import:
`import MobilityMatters.Survey.LinearSearch.CrashLower`.
Build: `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.LinearSearch.CrashLower` exit 0.

## Item 2: the WEAKENED linear-search rows (11 Nov 2026, fix-queue lane)

* `Bampas2019Speeds_two_speeds_1`: the survey's "optimal for every speed ratio" is read with
  [Bampas2019Speeds] Theorem 3.11 (the model's communication is face-to-face and both robots must
  reach the target, the source's setting): `(1+3v)/(1−v)` for `0 < v ≤ 1/3`, `9v` for
  `1/3 ≤ v ≤ 1` (reviewed override in `REAL_PARAM_VARIANTS`).  The mimicry strategy only reaches
  `9`, so the row goes **from PROVED (WEAKENED) to STATED ONLY** (a faithful drop); the mimicry
  theorem is kept as `Proofs.mimicry_two_speeds_finite`.  The generator now also emits
  `optimal_time_two_speeds` (the upper half only, the lower bound being prose "matching"):
  STATED ONLY.  To prove: the algorithm `A*` of the source and its analysis (~1 session).
* `Czyzowicz2021Byzantine_line_byzantine_0`: "depends on f/k" is read with [Czyzowicz2021Byzantine]
  Theorem 1, ratio `9` for every `2f+1 ≤ n` (the robots stay together on the doubling zig-zag;
  Theorems 2–5 improve it for particular densities and are not stated).  The existing proof (three
  robots together) meets it: **from PROVED (WEAKENED) to PROVED**.
* The six randomized rows (`Kao1996Randomized_*`, `Ma2026Cyclic`, `optimal_time_*_randomized`):
  need expected ratios under the strategy's coins; the search assembler has a distribution
  (`dist.expect`) but no randomized strategy or lower bound (Yao's principle) is formalised —
  estimate ~2 sessions for the line (Kao's `4.5912` upper bound and the matching lower bound).

## Item 2 continued: [Bampas2019Speeds] Theorem 3.11 (11 Nov 2026, fix-queue lane)

**Model defect, fixed in the assembler.**  `SearchStrategy.T` was one constant per strategy,
while the speeds of the robots are a datum of the instance (part of its shape, known to the
robots).  The restored row asks, on every admitted instance, the measured ratio to be at most
`f(v)` (`(1+3v)/(1−v)` for `v ≤ 1/3`, `9v` above); with one constant `T` this asks
`T ≤ inf_{0<v≤1} f(v) = 1`, which no strategy meets (the slow robot would have to walk straight
to the target).  The fix mirrors `raysBound`: a field `speedBound : (ℕ → ℝ) → ℝ := fun _ => T`,
read by `taskMeasure` (`linearSearch`/`evacuation` on the line with distinct speeds) and by
`taskDeadline` (the two line two-speed tasks).  Strategies that do not set it keep `T` (every
existing proof replays); `EvacuationLineNative/Contract.original_cost` now carries
`axes.speeds = .equal`, with a companion `original_cost_distinct`.

**The strategy** (`Survey/LinearSearch/TwoSpeedsBampas.lean`): the source's `A*` with
`a = min(v, 1/3)`, `c = (1+a)/(2a)`.  Lemma groups, all proved:
1. parameters: `c ≥ 2`, `a(2c−1) = 1`, `2a(c−1) = 1−a`, `B = (1+3a)/(a(1−a)) = (c+1)(2c−1)/(c−1)`,
   `f(v)/min(1,v) = B(a)` (`ratio_div`);
2. the cow path `Y` with factor `c` on `RaysTwo.exIdx/ePos` (`gEnd c` ends): unit speed, out/back
   legs, and the segment `p_k → p_{k+1}` (`Y_seg`);
3. the slow walk `Z t = Y(a·max(t−4,0))`, speed `a`;
4. the target: `K` the first excursion on its side deep enough, `F = E_K + |x|`, the meeting time
   `M` in three cases (`x = 1`; `x ∈ [−c,−1]`; `K ≥ 2` with the meeting identity
   `a(E_{k+2} + c^k − 4) = E_k + c^k`), `P = Z M`; `meet_facts`: `|P − x| = M − F` and
   `M + |x − P|/a ≤ B|x|` (`t_k = B c^k − 2/(c−1)`);
5. the robots (`leg2`/`follow` of `LinePlan`), admissibility (speeds `1` and `a ≤ v`, causality
   face-to-face: the slow robot leaves its walk only after meeting the fast one at `M`), and both
   robots at the target by `B|x|`.

**Rows**: `obligation_Bampas2019Speeds_two_speeds_1` and `obligation_optimal_time_two_speeds`
(its upper half) — PROVED exactly as generated.

**The lower half.**  [Bampas2019Speeds] Proposition 3.10 / Theorem 3.11: every algorithm with
communication by meeting has `τ(A) ≥ τ(A*)`, i.e. `CR ≥ (1+3v)/(1−v)` for `v ≤ 1/3` and `9v`
for `v ≥ 1/3`, for **each** `v` (Lemmas 3.3–3.9, `lim sup` rates of progress and discovery).
Restated through the reviewed table (the survey's lower record "matching" read as that bound,
per `v`).  Status of a proof: for `v ≥ 1/3` the bound `9v` should follow from the deb lane's
face-to-face backward iteration (`EvacuationRows/LineF2FLower`: every team of robots of speed at
most `1` needs ratio `9` when all must reach), ported to this model as the sender/receiver bound
was ported to moving-target search (~0.3 session); for `v < 1/3` the source's Lemmas 3.3–3.9
(~1.5 sessions).

### Lower half, `v ≥ 1/3` — proved (11 Nov 2026)

`Survey/LinearSearch/TwoSpeedsLower.lean`: for a fixed speed vector `sp` of a well-formed
instance (`v = sp 1`), the runs of a face-to-face solver on the line instances `lineInstSp k sp x`
are the deb lane's `LineF2FLower.LineRuns` (speeds `≤ 1`, `CommOk .f2f` is `F2FCausalSameRun`,
deadline `speedBound sp / v · |x|`), so `LineRuns.nine_le` gives `9v ≤ speedBound sp`, the cost
at every instance of speeds `sp` (`nine_v_le_ls`, `nine_v_le_ev`).  Hence the two face-to-face
`lb_` rows hold on the part `v ≥ 1/3` of their domain (`lb_two_speeds_ge_third`,
`lb_line_two_speeds_f2f_ge_third`; at `v = 1/3` both pieces are `3`).  The rows are one statement
over `0 < v ≤ 1` and stay STATED ONLY until `v < 1/3` is done.  The wireless row is not reached
(wireless robots beat `9`).

### The wireless row — PROVED (11 Nov 2026)

`Survey/LinearSearch/TwoSpeedsWireless.lean`: a general `speedPlan` (robot `i` at
`pos v x i t`, `v` the instance's slow speed) with its admissibility from scalar facts
(`speedPlan_admissible`: origin, speeds `1` and `v`, a witness of every divergence in any
communication model); `B*` (`bR`, `br`, `bF`, `bArrive`; `v'² + v v' = 2v`,
`2/v' + 1/v = ratioB v / v`); the combined strategy `wstrat` (`A*` for `v ≤ √17 − 4`, `B*` above),
whose ratio is the row's piecewise bound.  `obligation_Bampas2019Speeds_line_two_speeds_wireless_0`
PROVED exactly as generated.  Its lower bound (Theorem 4.8, via Lemmas 3.7, 3.8, 4.4–4.6) is not
done.

### Lower half, `v < 1/3` — plan (11 Nov 2026, not started)

The rows `lb_Bampas2019Speeds_two_speeds_0` and `lb_Bampas2019Speeds_line_two_speeds_f2f_0`
(and the optimality rows built on them) need `c ≥ τ* = (1+3v)/(v(1−v))` for `v < 1/3`, where
`c = speedBound/v` is the deadline factor.  The source argues with `lim sup` progress speeds; a
finite version (contradiction from `c < τ*`), in the order to formalise:

1. **Reference trajectory.** `ρ_i(t) := γ_X i t` for any exit `|X| > t` (all such runs agree at
   `t`: nobody can have reached `X`); every run `x` agrees with `ρ` until `x` is first visited in
   `ρ` (deb's `Cone.agree_or_cone`, as in `LineF2FLower.step`).  ~150 lines.
2. **Step for a robot of speed `σ ∈ {1, v}`** (Lemma 3.3, one instance): a robot at distance `d`
   at time `s` forces the exit at distance `m = (σs + d)/(σc − 1)` on the other side to be visited
   in `ρ` by a time `≤ s − d − m` (`LineF2FLower.step` with the robot's own speed in the deadline
   argument).  ~120 lines.
3. **Progress speeds** `w_R, w_r, w = max` as `Filter.limsup` of `|ρ_i(t)|/t` (bounded in `[0,1]`);
   eventually `≤ w + ε`, frequently `≥ w_Γ − ε`.  ~100 lines.
4. **Lemma 3.3** from 2 and 3: `c ≥ (σ + w_Γ + w + σw)/(σ w (1 − w_Γ))`; **Cor 3.4/3.5**:
   `c ≥ (1+3w)/(w−w²)`, hence `w < W* = (1−v)/(1+3v)` (the roots of `cθ² − (c−3)θ + 1` at
   `c = τ*` are `v` and `W*`).  ~180 lines.
5. **Dichotomy.**  (i) `r` is the first visitor of arbitrarily far points: then `w_r ≥ 1/c`, and
   Lemma 3.3 for `r` with `w < W*` gives `c ≥ τ*` (Cor 3.6).  (ii) Beyond some `D₀` every point is
   first visited by `R`.  ~80 lines.
6. **Lemma 3.8** (finite, every large `t`): with `[−q(t), p(t)]` the part of the line visited in
   `ρ` by `t`, points just beyond either end are unvisited, so `r` (at `ρ_r(t)`) reaches both by
   their deadlines: `(p + q)(vc − 1) ≥ 2vt`.  ~150 lines.
7. **Lemma 3.7** in case (ii) (single robot `R`): first, `R`'s own first-visit times cannot all be
   `≤ τ̄|p|` for `τ̄ < (1+3w_R)/(w_R − w_R²)` (the single-robot form of 2: `R` itself must have
   visited the opposite exit); at such a late first visit `t = T(p)` the other end `q` was visited
   by `R` at `t' ≤ t − p − q`, `q ≤ (w_R + ε)t'`, so `(p+q)/t < (1/τ̄ + w_R + ε)/(1 + w_R + ε)`,
   in the limit `≤ 2w_R/(1+3w_R) < (1−v)/2`.  ~200 lines.
8. **Cor 3.9**: 6 gives `(p+q)/t ≥ 2v/(vc−1) > (1−v)/2` for `c < τ*`; contradiction with 7.
   ~80 lines.
9. **Model plumbing** for the two models (as `TwoSpeedsLower.runsSp`) and the rows.  ~150 lines.

Estimate: ~1200 lines, 1.5–2 sessions.  The wireless lower bound (Theorem 4.8) reuses 1, 3, 6, 7
and adds Lemmas 4.4–4.6 (~1 more session).

### Lower half, `v < 1/3` — the finite statements, checked on A* (11 Nov 2026)

Abstract setting (`TwoSpeedsChain.lean`): runs `γ x` for every exit `|x| ≥ 1`, robot `0` of speed
`≤ 1`, robot `1` of speed `≤ v`, face-to-face causality, every robot at `x` by `T|x|`.  The
**reference trajectory** `ρ_i(t) = γ_X i t` for any `|X| > t`; `T(y)` the first time `ρ` visits
`y`.  Claim: `T ≥ τ* = (1+3v)/(v(1−v))` when `v ≤ 1/3`.  Suppose `T < c < τ*`.

* **(A) deadline / reach.**  `T(y) ≤ T|y|`; and if `y` is not visited by `t`, the slow robot
  reaches it in time from `ρ_1(t)`: `t + |y − ρ_1(t)|/v ≤ T|y|` (so `vT > 1`).
* **(B) step** (Lemma 3.3, one instance): robot `i` of speed `σ` at distance `d` at time `s`;
  with `m = (σs + d)/(σc − 1) ≥ 1`, the point at distance `m` on the other side is visited by
  `s − d − m`.
* **(C) progress** (replaces the `lim sup`s): `w_i := inf {a | eventually |ρ_i(t)| ≤ a t}`; for
  every `ε > 0`, eventually `|ρ_i(t)| ≤ (w_i + ε)t` and frequently `|ρ_i(t)| ≥ (w_i − ε)t`;
  `w_1 ≤ v`.  `W := max(w_0, w_1)`.
* **(D) Lemma 3.3, finite**: if robot `Γ` (speed `σ`) is frequently at ratio `≥ θ` and eventually
  every robot is at ratio `≤ W'`, then `σcW'(1−θ) ≥ σ + θ + W' + σW'`.  Consequence: `w_0 ≥ w_1`
  and `v < W = w_0 < W* = (1−v)/(1+3v)` (the roots of `τ*θ(1−θ) = 1 + 3θ` are `v` and `W*`).
* **(E) case (i)**: the slow robot is the first visitor of arbitrarily far points: then it is
  frequently at ratio `≥ 1/c`, and (D) gives `W(vc − 1 − 2v) ≥ v + 1/c`, false for `W < W*`,
  `c < τ*` (equality at `c = τ*`, `W = W*`).
* **(F) case (ii)**, beyond `D₀` the first visitor is always the fast robot:
  - (Lemma 3.7a) for `τ̄ < (1+3W)/(W−W²)`, arbitrarily far points have `T(p) > τ̄|p|`;
  - (Lemma 3.7b) at such a `t = T(p)`, the visited part of the other side `[0, Q]` has
    `|p| + Q ≤ (|p| + (W+ε)t)/(1 + W + ε)`, so `(|p| + Q)/t → ≤ 2W/(1+3W) < (1−v)/2`;
  - (Lemma 3.8) `(|p| + Q)(vc − 1) ≥ 2vt`, i.e. `(|p|+Q)/t ≥ 2v/(vc−1) > (1−v)/2`.

**Numerical check on A*** (exact trajectories of `TwoSpeedsBampas.Y`, `Z` with `a = v`; scratch
script, a few CPU-seconds), `v = 0.1, 0.2, 0.3`: the fast robot's late ratio is `0.69231, 0.50000,
0.36863` against `W* = 0.69231, 0.5, 0.36842`; `min_t (p+q)(vτ*−1)/(2vt) = 0.99998, 0.99997,
1.00004` (tight: `A*` meets Lemma 3.8 with equality, up to sampling); the slow robot is never a
first visitor (case (ii)); at the late discoveries `t/p → 14.444, 9.9999, 9.046` (`τ*`) and
`(p + Q)/t → 0.45000, 0.40000, 0.35006 = (1−v)/2`.  So every inequality above is tight on `A*`,
as it must be for an optimal algorithm.

**Progress (11 Nov 2026), `Survey/LinearSearch/TwoSpeedsChain.lean`:** Part 1 (`SRuns`, `ref`,
`agree_unvisited`, `vis_deadline`, `reach`, `vT_gt`), Part 2 (`step`, any speed `σ`), Part 3
(`prog`, `prog_eventually`, `prog_frequently`, `prog_slow`), Part 4 (`lemma33`,
`step_algebra`) and Part 5 (`cor35`: `prog 1 ≤ prog 0`, `1 + 3W ≤ cW(1−W)`, `v < W < W*`) build.
Part 6 (`case_i`, `dichotomy`) and Part 7 (`first_visit`, `beyond_unvisited`, `lead_at_first`,
`late_points` = Lemma 3.7a) build.
Part 8 (`eta_arith`, `eps_arith`, `final_arith`, `case_ii_eps`, `case_ii`) builds, and with it
**`SRuns.tau_le`: `τ* ≤ T` for every `v ≤ 1/3`** (propext, Classical.choice, Quot.sound).  Next:
Part 9, the two models and the rows.
Part 9 (`TwoSpeedsLowerRows.lean`: `ofStrat`, `bound_ls`, `bound_ev`) builds: **the rows
`lb_Bampas2019Speeds_two_speeds_0`, `lb_Bampas2019Speeds_line_two_speeds_f2f_0`,
`optimal_time_two_speeds` and `optimal_time_line_two_speeds_f2f` are PROVED exactly as generated**
(11 Nov 2026).  Next: the wireless lower bound (Theorem 4.8).

### The wireless lower bound (Theorem 4.8) — finite statements and plan (11 Nov 2026, not started)

Rows: `lb_Bampas2019Speeds_line_two_speeds_wireless_0` and `optimal_time_line_two_speeds_wireless`
(the upper half is proved, `TwoSpeedsWireless`).  Needed, as finite statements over runs with
**wireless** causality (a robot leaves the reference trajectory only after the run's target was
visited anywhere; Parts 1, 3 and 6 carry over, the step does not):

* **(W1) Lemma 4.4, finite.**  Robot `Γ` frequently at ratio `≥ θ`, every robot eventually at
  ratio `≤ W'`, the slow one `≤ v`; the exit `q` opposite at `m = (s+d)/(c−1)` is first visited by
  `s`; if by `Γ`, by `s − d − m` (as Lemma 3.3 with `σ = 1`); if by the other robot, then
  `m ≤ (v + ε)·T(q) ≤ (v+ε)s`.  Hence `θ ≤ max((v+ε)(c−1) − 1, ((W'+ε)(c−2) − 1)/((W'+ε)c + 1))`
  and, in the limit, `c ≥ min((1+3w)/(w−w²), (1+v+w)/v)`.
  Check: on `B*` (progress `w = v' = (√(v²+8v) − v)/2`) the right side is exactly
  `τ(B*) = (2+v+√(v²+8v))/(2v)` (`v = 0.2, 0.5, 0.9`: `8.70156, 4.56155, 3.18344`, equal to
  `τ(B*)`); on `A*` (`w = W*`) it is `τ(A*)`.
* **(W2) Corollary 4.5**: `w ≥ max(v', W*)` gives `c ≥ min(τ(A*), τ(B*))` (algebra).
* **(W3) Lemma 4.6** (`w < max(v', W*)`): needs the slow robot to discover arbitrarily far points
  (Corollary 3.9 in wireless form: Lemmas 3.7 and 3.8 hold verbatim with wireless runs), the
  function `Δ(t) = |D(t)| − 2vt/(vτ−1)`, an extremal discovery time of the slow robot
  (`t_δ = sup {t ∈ 𝒯 : Δ(t) ≤ δ}`), and the two sub-cases on who revisits `q`; each step is an
  explicit inequality between visit times, so the finite form is direct but long.

Estimate: wireless runs structure and Parts 1/3/6/7 transported ~300 lines, (W1)–(W2) ~250,
(W3) ~600: about 1.5 sessions.

**Wireless progress (11 Nov 2026).**  `TwoSpeedsChain.lean` refactored: the base structure
`BRuns` (wireless causality `WCausal`, implied by face-to-face) carries Parts 1, 3, 7, the
dichotomy and `case_ii_eps`; `SRuns extends BRuns` adds face-to-face causality for the step,
Corollary 3.5 and case (i).  `TwoSpeedsWirelessLower.lean`: W1 (`A_le_B`, `B_le_A`, `thr_iff`,
`wratio_le`), W2 (`lemma44`, `limit_or`, `w_bound`: `max(w₀, w₁) < max(v', W*)`) build.
W3 (`lead_prog`, `single_bound`, `case_ii_core`, `ratioB_le_nine`, `w_case_ii`: case (ii) is
impossible in the wireless model) builds.  Next W4: Lemma 4.6 (visited extents `ext`, the
frontier times of the slow robot, the minimiser of `Δ(t) = |D(t)| − 2vt/(vc−1)`, and the two cases
of the first return to `q`).
W4a (`ext`, `ext_lip`, `ext_attained`, `below_ext`, `beyond_ext`, `reach2`) and W4b (`Fr`, `Δ`,
`ext_sum_ge` = Lemma 3.8 at every time, `exists_min`: a minimiser of `Δ` over the slow robot's
frontier times) build.
W4c helpers (`reach_any`, `fr_of_side`, `side_of_fr`, `Δ_side`, `no_cross`, `final46`) build.
W4c `lemma46` (Lemma 4.6, finite: the minimiser `t`, `d_q(vc−1) > vt + d_p`, the push `ζ`, the
fast robot's first visit of `q` at ratio in `(v', W*)`, no frontier time of the slow robot while
`q` keeps its extent, the first return `t₂` to `q` and its two cases) builds.
W5 (`fr_of_not_lead`, `wratio_le_vT`: **`v T ≥ τ_w(v)` for every wireless strategy**) and W6
(`WirelessRows.ofStratW`, `bound_w`) build: **`lb_Bampas2019Speeds_line_two_speeds_wireless_0` and
`optimal_time_line_two_speeds_wireless` are PROVED exactly as generated** (11 Nov 2026).

## Re-triage of the search-type families (11 Nov 2026, fix-queue lane)

Open rows (the progress page's reading): evacuation 23 STATED ONLY + 12 WEAKENED, linear search
6 STATED ONLY, moving target 6 + 2, patrolling 1 + 9.  Ranked by rows per session; "carried by"
names the existing machinery.

| rank | rows | what it needs | estimate | carried by |
|---|---|---|---|---|
| 1 | `Czyzowicz2015Wireless_triangle_two_wireless_0` (`x + 3/2`), `Georgiou2026Triangle_triangle_two_wireless_1` (`(a+b+c)/2`, the best start: `x = 0` on the model's unit triangle), `Czyzowicz2015Wireless_triangle_boundary_many_wireless_0` (`x + 3/2`, `k ≥ 2`, Theorem 3) — all WEAKENED | a real parameter `startOffset` (`x` = distance of the start from the nearest edge midpoint; Framework + `searchParam`), the reviewed restatements, and one strategy: walk to the midpoint, split along the perimeter, the others follow robot `0`; after the split the two are `3/2 − t` apart | 0.6 | `Split.lean` pieces (`go`, `glue`, `Lip1`), the wireless `CommOk` |
| 2 | `Czyzowicz2015Wireless_square_boundary_two_wireless_0` (`1 + x + √(1+(1−2x)²)`, WEAKENED) | same parameter (`x` = distance to the nearest corner); the split from the start; the worst exit is `C` or `E` (Theorem 6), a case analysis on the boundary | 0.6 | rank 1 |
| 3 | `Kao1996Randomized_line_randomized_0` (`4.5912`), then `…_rays_randomized_0` | a finite-support randomised doubling (phases `j/N`, `N ≈ 3·10⁴`) with the closed form `(1+r) r^{1/N}/(N(r^{1/N}−1))` and certified bounds on `log r` (margin `8·10⁻⁵`) | 1.5 (+0.5) | `SearchDistribution`, `LinearSearchRandomWithin` |
| 4 | `Czyzowicz2021NearMajority_line_crash_0` (`7.437`, `n = 3, f = 1`) | the generalized proportional schedule with sub-turning points (Theorem 3.2, Lemmas 3.1–3.7) and a numeric optimum | 1.5 | `CrashLine.lean` |
| 5 | `lb_Jawhar2026Capturing_rays_two_sr_away_speed_1` (`m + 1 + 2√2` at `u = 0`) | a finite sender/receiver iteration on `m` rays; the source gives a sketch only | 1–2 (risk) | `LineSRLower.SRRuns`, `AwaySpeedSRLower` |
| 6 | patrolling `Czyzowicz2011Patrolling_circle_two_way_0` (`35/36` for speeds `1, ½, ⅓`), `Kawamura2020Simple_circle_2` (`21/20`), `Kawamura2020Simple_segment_3` (`4/3`) — WEAKENED | a reviewed reading per speed configuration (the survey's value is a comparison with the simple/partition strategies), then an explicit schedule and its idle time (the 35/36 schedule is only in the source's figure) | 1 each | `Patrolling/Circle.lean` |
| 7 | disk evacuation: `disk-two-f2f` ×4 upper (`5.75`, `5.629`, `5.626`, `5.6235`) and lower (`3 + π/6 + √3`), `disk-three` ×2 lower, priority ×5, crash/Byzantine ×4, triangle/square two f2f ×2 upper, fetch ×2, weighted disk ×2, two-exits ×3 | the sources' geometric algorithms with interior detours and numerically optimised constants; several are flagged as source questions (two exits) | 1–2 each | `DiskLower`, `TriangleCases`, `Polygons` |
| 8 | moving target: `Coleman2024Linear` ×2, `Jawhar2025Linear` sr distance, `Coleman2022Line`/`Jawhar2026Linear` none (WEAKENED: the survey's explicit bounds vanish at `M = 1` and must be read as `O`-bounds uniform in `d`), `Jawhar2026Capturing` rays sr ×2 (source flaw) | the sources' speed-guessing analyses (`proof/moving-target-strategies.md`) | 1–2 each | `Strategies.lean`, `RaysTwo.lean` |
| 9 | randomised lower bounds (`lb_Kao1996Randomized_line_randomized_0`, `lb_Ma2026Cyclic_rays_randomized_0`, two optimality rows) | Yao's principle over a continuous adversary | 2+ | — |
| 10 | patrolling asymptotic/limit rows (`→ 25/24`, `→ 3/2`, `→ 2`, `1/(33 ln log k)`), `Kawamura2015Fence_segment_1` (partition optimal for `k = 2, 3`: a lower bound over all schedules), `Czyzowicz2017Patrolmen_graph_faulty_0` (`CPT(G)`) | limits in `k` or model quantities the instance lacks | 2+ each | — |

Order of work: rank 1, then rank 2; Coleman 2024 and Jawhar 2025 last.

### Progress — 11 Nov 2026

* Rank 1 done: the three triangle rows and the optimality row's upper half PROVED
  (`EvacuationRows.TriangleBoundarySplit`), after the `startOffset` parameter and the
  `startBound` field of `SearchStrategy`.
* Rank 2 done: `Czyzowicz2015Wireless_square_boundary_two_wireless_0` PROVED
  (`EvacuationRows.SquareBoundarySplit`): eight frames of the square (`pt f a b`, Euclidean in
  the frame), the start at `(x, 0)` of its frame (`frame_start`), the walkers
  `s → A → C → D` and `s → B → D → C`, the estimate `dist ≤ 1 + x + d − t` for `t ≤ 2` in five
  phases (the fourth reduces to `3a² ≤ 4a`, `a = 1 − 2x`), coverage by `t = 2`.
* Extra (the generator gap of this batch): the line-byzantine row now asks for every team
  `n ≥ 3` (`team_always`); PROVED by `Proofs.teamStrategy n`.
* Not started: the lower bounds of the start-offset rows (`lb_…triangle_two_wireless` is
  `not_stated`; `lb_…triangle_boundary_many_wireless_0`, `lb_…square_boundary_two_wireless_0`
  and their optimality rows): each is the source's case analysis on the order in which the
  corners (midpoints) are first visited, against a wireless adversary that places the exit at
  the last of two unvisited points — estimate 0.6–1 session each, carried by the wireless
  adversary of `EvacuationDisk.WirelessLower` (`hit_spec`, `Found`).
* Lower bounds of the triangle rows done (11 Nov 2026): `lower_startBound` (any wireless,
  fault-free triangle-boundary variant, any team): the start is on an edge `[u, v]`; the far end
  of the edge and the opposite vertex are at least `1/2 + |s − m|` from it and `1` apart, and
  `Polygons.corner_adversary` puts the exit at the one discovered second.  PROVED:
  `lb_Czyzowicz2015Wireless_triangle_boundary_many_wireless_0`,
  `optimal_time_triangle_boundary_many_wireless`, and (restated through the reviewed table:
  `p_override`, the bound holds from every start) `lb_Georgiou2026Triangle_triangle_two_wireless_0`
  with `optimal_time_triangle_two_wireless` now tight.
* The square's lower bound (`lb_…square_boundary_two_wireless_0`, `optimal_time_…`) is not
  started, and the source's proof has a gap: in the case "A and B are the first two corners,
  by robots 1 and 2, and E is visited before C", it bounds the visit of `E` by robot 2 as
  `d(s,B) + d(B,E) = 1 + x`, but a robot may reach `E = (1, 2x)` straight from `s` in
  `√((1−x)² + 4x²) < 1 + x` (`0 < x < 1`), e.g. at `x = 1/4`: `0.901 + d = 2.019 < f = 2.368`.
  The case then needs another exit (an unvisited point of `[s, B]` or `[B, E]`); the theorem is
  likely true (the upper bound meets it at `x = 0`), but a formal proof needs a repaired case
  analysis over the order of the first visits of `A, B, C, D, E`, beyond the two-point
  `corner_adversary`.  Estimate 1–1.5 sessions.
* Rank 3 (line) done — 11 Nov 2026: `Kao1996Randomized_line_randomized_0` PROVED exactly as
  generated (`LinearSearch.SmartCow`): a finite grid of `N = 10⁶` phases suffices because the
  generated value is the survey's `≈ 4.5911` rounded **up** (`4.5912`); the grid costs
  `(r+1)/N ≈ 5·10⁻⁶` and the certified `e^{1.2785} ≤ 3.591249` gives `4.591127`.
* **Not provable as generated in this model (defect noted)**: `Kao1996Randomized_rays_randomized_0`
  asks for the infimum `inf_{g>1} 1 + (2/m)(g^m − 1)/((g − 1) ln g)` itself, with no rounding;
  `SearchDistribution` has finite support, and the finite-grid strategy pays `+(r+1)/N`-type
  terms, so no strategy of the model is known to reach the infimum (Kao et al. reach it with a
  continuous phase).  Either the model gets continuous distributions or the reviewed table
  rounds the value up (as the line row's survey value is).  Listed in the defect queue.
* `Kao1996Randomized_rays_randomized_0` — 11 Nov 2026: restated (user decision) as an infimum,
  per number of rays, and PROVED (`LinearSearch.SmartCowRays`).  The per-`m` reading is
  needed in this model: one finite distribution cannot serve every `m` (the construction draws
  among `m · N` outcomes).  `lb_Ma2026Cyclic_rays_randomized_0` and
  `optimal_time_rays_randomized` stay STATED ONLY (Yao's principle; the optimality row's upper
  half now carries `+ ε`).

## [Czyzowicz2015Wireless] Theorem 6, lower bound: a gap and its repair (11 Nov 2026)

Setting of the source (Fig. 5): unit square, `A = (0,0)`, `B = (1,0)`, `C = (0,1)`, `D = (1,1)`,
two wireless robots start at `s = (x, 0)`, `0 ≤ x ≤ 1/2`; `E = (1, 2x)`, `d = |CE| = √(1+(1−2x)²)`,
`f(x) = 1 + x + d`.

**The gap.**  In the case "`A` and `B` are the first two corners, visited by robots 1 and 2,
and `E` is visited before `C`", the source writes: "If Robot 2 visited E first, to get to C it
takes ≥ d(s,B) + d(B,E) + d(E,C) = f(x)".  This assumes robot 2 passed `B` before `E`.  A robot
can reach `E` straight from `s`, at time `|sE| = √((1−x)² + 4x²) < 1 + x` for `0 < x < 1`; then
the stated bound is only `|sE| + d`.  At `x = 1/4`: `|sE| = √(0.8125) = 0.9014`,
`|sE| + d = 0.9014 + 1.1180 = 2.0194`, while `f(1/4) = 2.3680`.  (The same holds for robot 1
reaching `E` before `A`.)  The source's case split "the first two corners" also leaves the
order of `E` relative to `A, B` open.

**The repair** (pairwise orders only; `τ(P)` = first visit of `P` in the common run, `T` the
evacuation time).  The adversary principle: if `τ(P) ≤ τ(Q)` then `T ≥ τ(P) + |PQ|` (the
visitor of `P` must still reach `Q`); a robot that visits `P` and later `Q` has
`τ(Q) ≥ τ(P) + |PQ|`; and `τ(P) ≥ |sP|`.

1. `τ(C) ≤ τ(B)`: `T ≥ |sC| + |CB| = √(1+x²) + √2 ≥ f(x)` (equality only at `x = 0`).
2. `τ(D) ≤ τ(A)`: `T ≥ √((1−x)²+1) + √2 ≥ f(x)`.  From now on `τ(B) < τ(C)`, `τ(A) < τ(D)`.
3. One robot visits both `A` and `B` first: the later of the two is reached at `≥ 1 + x`, and
   its diagonal opposite (`C` for `B`, `D` for `A`) is still unvisited: `T ≥ 1 + x + √2 ≥ f`.
4. Different robots `r_A ≠ r_B`.  (a) `τ(C) ≤ τ(E)`: `T ≥ τ(C) + d`, and `τ(C) ≥ 1 + x`: by
   `r_B` (after `B`, `τ(B) < τ(C)`) `τ(C) ≥ 1 − x + √2`; by `r_A` after `A`, `≥ x + 1`; by `r_A`
   before `A`, then `τ(A) ≥ √(1+x²) + 1` and `D` is unvisited: `T ≥ √(1+x²) + 1 + √2 ≥ f`.
   (b) `τ(E) < τ(C)`: `T ≥ τ(E) + d`.  By `r_B` after `B`: `τ(E) ≥ 1 − x + 2x = 1 + x`.  **By
   `r_B` before `B`** (the gap): `τ(B) ≥ |sE| + 2x ≥ 1 + x` and `C` is unvisited at `τ(B)`:
   `T ≥ 1 + x + √2 ≥ f`.  By `r_A` after `A`: `τ(E) ≥ x + √(1+4x²) ≥ 1 + x`.  **By `r_A` before
   `A`**: `τ(A) ≥ |sE| + |EA| ≥ 2 − x` and `D` is unvisited: `T ≥ 2 − x + √2 ≥ f`.

So Theorem 6's lower bound holds; only the proof needs the two extra sub-cases.  **PROVED** in Lean,
`EvacuationRows.SquareBoundaryLower` (below).
* Square lower bound and optimality — 11 Nov 2026: PROVED with the repaired case analysis (`EvacuationRows.SquareBoundaryLower`); see the section on Theorem 6 below.
* `Czyzowicz2021NearMajority_line_crash_0` (`7.438`, evacuation, `n = 3`, one crash) — scoped
  11 Nov 2026, not started.  The bound is [Czyzowicz2021NearMajority] Theorem 3.2: the
  generalized proportional schedule (`r > 2√2`, `q = q̂(r, k)`, `a = â(r, q)`, turning points
  `d_{i,j} = r^{2i/n}(−r)^j` modified at `ℓ = 0, 1, 2`), whose ratio is
  `max(R_A, R_B)` over two worst cases (Lemmas 3.8–3.11, the faulty agent `i` or `i + 1`), with
  the trajectory intersections `(ρ_{i,j,k}, τ_{i,j,k})` of Lemma 3.4 and the first-visit times
  of Lemmas 3.1–3.3 for every target `x = z d_{i,j}`; the optimum `7.437011` is numeric
  (`r ≈ 3.5`, `q = 1.518949`).  Needs: the schedule as an evacuation strategy of the native
  line model with crash faults (a faulty robot stays silent), the per-interval first-visit
  analysis, and a certified evaluation of `R_A`, `R_B` at rational parameters.  Estimate
  2–3 sessions; the appendix proofs are about 1000 lines of text.

## Kao lower bound (`lb_Kao1996Randomized_line_randomized_0`), in progress — 11 Nov 2026

Statement check: `RNeeds M 4.5910`; the model's cost is the strategy's claimed expected ratio
`T`, which must bound `E[time]/|x|` at every target, so the row says every finite-support
strategy has worst-case expected ratio `≥ 4.5910` — [Kao1996Randomized] Theorem 4.1 exactly.
Yao's averaging is inside the proof; no restatement is needed.

Proof plan (`LinearSearch/KaoLower.lean`), not the paper's (which assumes an optimal sweep
sequence exists): for one outcome of the coins, the **hit function** `h b D` (first time at
distance `D > 1` on side `b`) satisfies `D ≤ h`, monotonicity, and `h(!b)D' ≤ h b D →
h(!b)D' + D' + D ≤ h b D` (the runs of two instances agree until a target is found).  The
**waste** `W(H) = Σ_b ∫_{(1,∞)} ((h b D − D)/D) ε D^{−1−ε} dD`.  **Recursion**: the first sweep
`s > 1` (`first_sweep`) and the rescaled tail `H'(c, D) = (h c (sD) − 2s)/s` (a hit function)
give `W(H) ≥ 2c(s + s^{−ε}) + s^{−ε} W(H')`, `c = ε/(1+ε)`.  **Infimum**: with
`c(s + s^{−ε}) ≥ Λ(1 − s^{−ε})`, `Λ = (K − ε)/(1+ε)`, `K = 3.591 ≤ (s+1)/ln s`, the infimum of
`W` over hit functions is `≥ 2Λ`.  **Yao**: averaging the model's bound `Σ_p π_p h_p(x) ≤ T|x|`
over Pareto targets gives `T ≥ 1 + Λ → 4.591` as `ε → 0`.

**Done — 11 Nov 2026**: both rows PROVED (`LinearSearch.KaoLower`), after two fixes of the
model found on the way (defect queue): the randomised tasks now ask every outcome of the
distribution to be speed-bounded and causal in its own run.  Before these fixes the lower
bound was false as generated (an outcome at speed `1000` has ratio `9/1000`; an outcome that
reacts to the coins run's discovery has ratio `3`).  The rays lower bound
(`lb_Ma2026Cyclic_rays_randomized_0`) is not attempted: its general step is an unread journal
paper plus a 2026 preprint.
