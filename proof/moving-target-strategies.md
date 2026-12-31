# Moving-target search: the adaptive strategies (progress log, 11 Nov 2026)

Lane: restore the exact survey ratios of the `_weakened` rows of
`verify/survey/moving-target-search.md` by building the sources' strategies in the generated
model (`Assemble/MovingTarget.lean`, read only). New file:
`MobilityMatters/Survey/MovingTargetSearch/Strategies.lean` (imports `...Proofs`).

## Target 1: `Jawhar2026Linear_line_two_f2f_away_speed_0` (Algorithm 5)

Two face-to-face robots, target moving away at known speed `u ∈ [0,1)`, unknown distance `d`
and side. Robot `0` walks along `+x`, robot `1` along `-x`, both at speed
`s = (3u+1)/(3+u)` (`s - u = (1-u²)/(3+u) > 0`, `s < 1`). In target-side coordinates `y`:

* finder: `y = s t` until `t₁ = d(3+u)/((1-u)(1+u))` (meets the target: `s t₁ = d + u t₁`),
  then back at unit speed until `t₂ = 2d(3+u)/(1-u)²`, where it meets the other robot at
  `y = -s t₂` (`s t₁ - (t₂ - t₁) = -s t₂`), then forward at unit speed;
* the other robot: `y = -s t` until `t₂`, then forward at unit speed;
* both stand on the target at `t₃ = d(3+u)²/(1-u)³` (`-s t₂ + (t₃ - t₂) = d + u t₃`), and
  `t₃ = (3+u)²/(1-u)² · d/(1-u)`: the ratio is exactly `(3+u)²/(1-u)²`.

Causality (face-to-face): each robot follows the base walk `dir_i · s t` (a function of `u`
only) until its deviation time — `t₁` for the finder (it met the target at `t₁`), `t₂` for the
other (it met the finder, which had met the target, at `t₂ ∈ [t₁, s]`). If a robot's
positions differ in two runs with the same `u` at time `s`, then `s` is past its deviation
time in one of the runs, which gives the witness of `CommOk` in that run.

Status: **PROVED** (11 Nov 2026): `Rows.obligation_Jawhar2026Linear_line_two_f2f_away_speed_0`
in `Strategies.lean` (`away_speed_fetch_upper`, `fetchStrategy`, `fetchStrategy_admissible`),
the generated statement exactly; `#print axioms`: propext, Classical.choice, Quot.sound.
Build: `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.MovingTargetSearch.Strategies`,
exit 0, no warning in the file. The variant has no optimality row (survey: gap); the open
question (row 19) stays the placeholder `True`.

## Refactor and three more rows (11 Nov 2026)

`Strategies.lean` now has generic pieces: `sgnSpeed` (the signed speed `e = ±u`; the target is
at `d + e t` along its side, `optTime = d/(1-e)`), the unit-speed pieces `kinkY` (velocity `p`
until `T`, then `q`) and `backY` (velocity `p` until `T₁`, back until `T₂`, then forward), and
`lineTwo` / `lineTwo_admissible`: two robots on the line whose plans, at every time, either
equal a common walk that depends only on what the robots know, or come after the robot
learned (through `Learns` of the variant's communication) that some robot met the target —
that is `CommOk`.

* **f2f, toward, `u` known** (`toward_speed_fetch_upper`): the same fetch strategy with
  `e = -u` (needs `-1/3 < e < 1`, i.e. `u < 1/3`): ratio exactly `(3-u)²/(1+u)²`; for
  `u ≥ 1/3` both robots wait at the origin (ratio `1+1/u`). PROVED:
  `Rows.obligation_Jawhar2026Linear_line_two_f2f_toward_speed_0`.
* **sr, away / toward, `u` known** [Jawhar2025Linear, Algorithms 3 and 1]: `W = 1-e`,
  `q = √(e²-2e+2)` (`q² = W²+1`), sender speed `a = q - W`. Target on the sender's side:
  the sender meets it at `s₁ = d(q+1)/W²`, tells the receiver (sr: `0 ∈ S`, `1 ∉ S`), follows
  the target; the receiver turns. Target on the receiver's side: the receiver meets it at
  `t₁ = d/W`, turns, meets the sender at `t₂ = d(1+W+q)/W²` (`(1+W-q)(1+W+q) = 2W`), both run
  down the target. Both cases capture at `t₃ = d(q+1)²/W³ = (q+1)/(q-1)·d/W` (needs
  `-1 ≤ e < 1`). PROVED: `Rows.obligation_Jawhar2025Linear_line_two_sr_away_speed_0`
  (`(√(u²-2u+2)+1)/(√(u²-2u+2)-1)`) and `Rows.obligation_Jawhar2025Linear_line_two_sr_toward_speed_0`
  (`(√(u²+2u+2)+1)/(√(u²+2u+2)-1)` for `u ≤ 1/3`, waiting `1+1/u` above).

Build: `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.MovingTargetSearch.Strategies`
exit 0, no warning in the file; `#print axioms` on the four row theorems: propext,
Classical.choice, Quot.sound. No sorry / native_decide.

## Mirrored excursions: two O-bound rows (11 Nov 2026)

`excursion_claim` (generic: two robots on the line, target moving away, any communication,
unit `sc w` known to the robots): excursion `k` runs between the ends `c(a_k - 2)` and
`c(a_{k+1} - 2)`, `a_k = 2^(2^k)`; the position is `exPos c t = infDist t {ends}` (1-Lipschitz
for free, `0` at every end, `t - end_k` on the way out — `exPos_leg`). Robot `0` is at
`+exPos`, robot `1` at `-exPos`. `kFirst`: the first excursion `K` on whose way out the robot
on the target's side meets it (`CatchAt`: `d + u e_K ≤ (1-u) ℓ_K`); at the end `D` of that
excursion both robots are at the origin (the other learns the side, face-to-face), then both
run to the target: capture at `(D+d)/(1-u)`, ratio `(D+d)/d`. The strategy needs neither `u`
nor `d` beyond the unit (the finder knows it met the target).

* `d` known, unit `d`: `CatchAt` holds at the first `k` with `a_k ≥ 2M+2`; `a_K ≤ (2M+2)²`;
  ratio `a_K² - 1 ≤ 256 M⁴ ≤ 256·81·max 1 (M⁸ log² M)`. PROVED:
  `Rows.obligation_Jawhar2026Linear_line_two_f2f_away_distance_0` (`∃ C`, `C = 20736`).
* nothing known, unit `1`: `CatchAt` holds at the first `k` with `a_k ≥ 4N+1`,
  `N = max(d, M)`; ratio `≤ a_K² ≤ 625 N⁴ ≤ 625·27⁴·max 1 (N^(16/3) log N (log log N)^(3/2))`
  (`N > 27 ≥ e^e` gives `log log N ≥ 1`). PROVED:
  `Rows.obligation_Jawhar2025Linear_line_two_sr_away_none_0` (`∃ C`, `C = 625·27⁴`).

## Finding: the four rays O-rows are probably false as generated

`obligation_Jawhar2026Capturing_rays_two_f2f_away_distance_0`, `..._f2f_away_none_0`,
`..._sr_away_distance_0`, `..._sr_away_none_0` read `∃ C, RClaimAt … (1 +) C·max 1 (…)` with
the constant `C` chosen **before** the number of rays `m` (the instance carries `m`, the
domain is `Even m` / `Odd m`). At `u = 0` (and `d = 1` for the "none" rows) the bracket is at
most `1` (`log 1 = 0`), so the rows ask for a ratio `≤ 1 + C` (resp. `≤ 2C`) on every star,
while two robots on `m` rays need a ratio that grows with `m` (the survey's own lower bound
"at least `m`", rows 40 and 43; a static target at distance `1` on the last ray visited).
So the generated statements are most likely false (the source's `O(·)` hides a constant that
depends on `m`). Not proved false here (that needs the "at least `m`" adversary, itself
STATED ONLY); reported for the generator (`C` should be allowed to depend on `m`, i.e.
`∀ m, ∃ C`), not attempted.

## Not done (with reasons)

* One robot, `u` known, away (`Alpern2003Theory_line_one_away_speed_0`, `(3+u)²/(1-u)²`) and
  toward (`Coleman2022Line_line_one_toward_speed_0`, `(3-u)²/(1+u)²` below `1/3`): need an
  infinite self-similar zigzag (turn when `|x| = t/α`) with an exact per-instance bound,
  including the start-up legs for `d ≥ 1` — high; not started.
* One robot, `d` known / nothing known (`Coleman2022Line_line_one_away_distance_0`,
  `Coleman2024Linear_line_one_away_distance_1`, `Coleman2024Linear_line_one_away_none_1`):
  exact constants (`5`, `16 log₂²`, `9`, `56.18`, `log₂ log₂` exponents) of guessing
  strategies — high.
* sr, `d` known (`Jawhar2025Linear_line_two_sr_away_distance_0`, `1 + O(M^(10/3) log M)`):
  the excursion family gives at best `O(M⁴)` (`c²/(c-1) ≥ 4`), which is not
  `O(M^(10/3) log M)`; the source's two-speed algorithm is needed — high.
* rays, exact formulas (`Jawhar2026Capturing_rays_two_f2f_away_speed_0`,
  `..._sr_away_speed_0`): the sources' multi-ray algorithms with `m`-dependent rpow
  ratios — high; the four rays O-rows: see the finding above.

## One robot, `u` known, away: the zigzag (11 Nov 2026)

`zzPos E t = (-1)^(endIdx E t) · infDist t {E_k}` (`endIdx`: the excursion containing `t`,
by `Nat.find`; `zzPos_lip`: within an excursion the infDist is 1-Lipschitz, across excursions
the path passes the origin), ends `E_k = 2(q^k - 1)/(q - 1)`, `q = 2(1+u)/(1-u)` (excursion
`k` out to `q^k` on the side `(-1)^k`). Non-adaptive (`claimAt_of_plan`). `zz_meets`: the
first `k` on the target's side with `d + u E_k ≤ (1-u) q^k` exists (`zz_margin`:
`(1-u)p - u E = c p + 2u/(q-1)`, `c = (1-u)(1+u)/(1+3u)`), the robot meets the target at
`(d + E_k)/(1-u)`; `k < 2` gives ratio `≤ 3`, `k ≥ 2` uses the escape from excursion `k-2`
and `zz_key` (`(f-1)((1-u)p - u E_{k-2}) - E_k = (16u(1+u)/(1-u)² + 2)/(q-1) ≥ 0`). PROVED:
`Rows.obligation_Alpern2003Theory_line_one_away_speed_0`, exactly `(3+u)²/(1-u)²`.
Its optimality row (`obligation_optimal_time_line_one_away_speed`) still needs the lower
bound (`obligation_lb_Alpern2003Theory_line_one_away_speed_0`, STATED ONLY).

The toward analogue (`Coleman2022Line_line_one_toward_speed_0`, `(3-u)²/(1+u)²` below
`1/3`) was not attempted: the target may cross the origin before an excursion on its side
catches it, which changes the case analysis.

## Summary of this lane (11 Nov 2026)

Seven rows STATED ONLY → PROVED (all in `Strategies.lean`): rows 1, 18, 20, 21, 27, 29, 34 of
the tracker. Counts if the summary table is updated: PROVED 30 → 37, STATED ONLY 33 → 26.
Build: `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.MovingTargetSearch.Strategies`
exit 0, no warning in the file; `#print axioms` on the seven row theorems: propext,
Classical.choice, Quot.sound. Import needed in `MobilityMatters.lean` (not done, by the
brief): `MobilityMatters.Survey.MovingTargetSearch.Strategies`.

# Session 2 (11 Nov 2026)

## Row 5: one robot, `u` known, target toward — PROVED

The zigzag lemmas now take `-1/3 < u < 1` (`zz_key` simplifies to
`(f-1)Δ - E_k = 2(1+3u)/(1-u)`; new `zz_key2`: `fΔ - (1-u)E_k = (1+3u)(p(1+u)+2)/(1-u)`).
`zz_meets_toward` uses the zigzag with `e = -u`, `q = 2(1-u)/(1+u)`, and the first `k` on
the target's side whose tip is beyond the target (`d ≤ (1+u)q^k + uE_k`). Case A (`uE_k ≤ d`,
not crossed): met on the way out at `(d+E_k)/(1+u)`, bound by `zz_key`. Case B (crossed before
`E_k`; forces `k ≥ 2`): the robot is at the origin at `E_k` with the target on the other side,
so they met in `[0, E_k]` (IVT on `side·zzPos - (d - ut)`), bound by `zz_key2`. Waiting for
`u ≥ 1/3`. `Rows.obligation_Coleman2022Line_line_one_toward_speed_0`
(`toward_speed_zigzag_upper`), exactly `1+1/u` / `(3-u)²/(1+u)²`.

## The "nothing known, toward" lower bound `1 + 1/u` is false as generated

The six rows `obligation_lb_{Coleman2022Line_line_one,Jawhar2026Linear_line_two_f2f,
Jawhar2025Linear_line_two_sr}_toward_none_0` and the three matching `optimal_time_*_toward_none`
read `RNeedsAt … (fun w => u) (0 < u) (1 + 1/u)`: for **every** speed `u > 0`. The source
[Coleman2022Line, Theorem 18] proves: for every strategy, **some** speed `v = d/(t+d₀)`
(chosen from the strategy's first departure) gives ratio `1 + 1/v`. Counterexample to the
per-speed reading (checked in Lean, `toward_none_lb_false`, any team, any knowledge, any
communication): all robots follow the zigzag tuned to `u₀ = 1/100`; it meets every target
moving toward the origin (`zz_meets_any`: the robot's tip on the target's side passes the
target, IVT), and at `u = 1/100` within `(3-u₀)²/(1+u₀)² ≈ 8.8 < 100 = (1 + 1/u₀) - 1`
(`zz_meets_toward`). Corollaries `Refuted.not_obligation_…` for the six statements. Rows left
STATED ONLY, annotated; the fix is in the generator (sup over the speed, i.e. `RNeeds`-style
with `u` chosen by the adversary).

## Row 6: one robot, `d` known, away — PROVED

[Coleman2022Line, Algorithm 5] with `f_j = 2^j`: round `i` starts at `T_i = d τ_i` and goes
out to `x_i = g_i(d + v_i T_i)` on side `(-1)^i`, `g_i = 2^(2^i) = aSeq i`, `v_i = 1 - 1/g_i`;
`τ_{i+1} = 2g_i + (2g_i - 1)τ_i` (`nsTau`). Built on the generic zigzag (`zzPos` with ends
`d τ_i`), non-adaptive. `ns_meet`: a target of speed `u ≤ v_k` on the side of round `k` is met
on the way out at `(d + T_k)/(1-u)`, ratio `1 + τ_k`. With `i` the first round with
`(1-u) g_i ≥ 1`, the round `k ∈ {i, i+1}` on the target's side: ratio `≤ 1 + τ_{i+1}`.
`u ≤ 1/2`: `i = 0`, `1 + τ_1 = 5`. `u > 1/2`: `i ≥ 1`, `g_{i-1} < M`, and by induction
`1 + τ_{i+1} ≤ (5/4) 2^i g_{i+1}` (`nsTau_bound`), with `g_{i+1} = g_{i-1}⁴ ≤ M⁴` and
`2^i = 2·log₂ g_{i-1} < 2 log₂ M`, `log₂ M ≥ 1`: `≤ (5/2) log₂M·M⁴ ≤ 16 log₂²M·M⁴`.
`Rows.obligation_Coleman2022Line_line_one_away_distance_0` (`away_distance_guess_upper`).

## Session 2: not done, with reasons and plans

* **Alpern lower bound** `obligation_lb_Alpern2003Theory_line_one_away_speed_0` (and with it
  `obligation_optimal_time_line_one_away_speed` via `away_speed_zigzag_upper`, and
  `obligation_lb_Alpern2003Theory_line_one_away_none_1`, whose model has fewer known
  parameters, so the same proof applies) — high, not started. Plan:
  (1) common trajectory: a reference instance with the same `u` and a target at distance `D`
  is not met before `D`, so by `CommOk` every instance follows its trajectory `x` until its own
  first meeting (as in `first_meeting`); the capture time is at least the first-passage time
  `τ_σ(d) = inf {t : σ x(t) - u t ≥ d}`;
  (2) from a large level `A`, the alternating decreasing levels `a_{k+1}` = the level reached
  on the other side before `τ(a_k)`; then `(1-u) T_k ≥ a_k + a_{k+1} + (1+u) T_{k+1}` and the
  target just beyond `a_{k+1}` gives the ratio `≥ [a_k + a_{k+1} + (1+u) T_k]/a_{k+1}`;
  (3) Gal's lemma with the weights `c = (1+u)/(1-u)`: if all these ratios are `< (3+u)²/(1-u)²`
  the ratios of the partial sums satisfy `r_n ≤ φ(r_{n-1})` for a map `φ` without a fixed
  point, so the sequence has boundedly many steps, contradicting `A → ∞` with bounded ratios.
  Estimated several hundred lines.
* **Rows 7 and 13** (Coleman 2024: `9` / `56.18·M^{4-(log₂log₂M)^{-2}}`, and the "nothing
  known" analogue) — high: the guesses `u_i = 2^{3·2^i√(i+1) - 1}` and the second-order sum
  estimates (the paper's Lemmas 8–10) are what beat `M⁴` by `M^{1/(log log M)²}`; the
  excursion family of row 6 provably cannot (its worst case is `≈ M⁴ log M`); the small cases
  behind `56.18` are numerical.
* **Row 30** (sender/receiver, `d` known, `1 + O(M^{10/3} log M)`) — high: every
  "guess-and-return" excursion family pays the product of the guesses, `≥ M⁴`
  (`c²/(c-1) ≥ 4`); the paper's Algorithm 5 (the receiver re-checks the sender's side with
  the sender's guess) is needed; its analysis in the PDF is long and partly garbled.
* **Rows 36 and 39** (rays, exact `m`-dependent ratios) — high: multi-ray cyclic strategies
  with fetch (f2f) / informing (sr), exact optimisation over the expansion factor.

## Session 2 summary

PROVED (2): `Rows.obligation_Coleman2022Line_line_one_toward_speed_0`,
`Rows.obligation_Coleman2022Line_line_one_away_distance_0`. Found false as generated (6, with
a checked counterexample): the per-speed `1 + 1/u` lower bounds and optimalities of the three
"nothing known, toward" variants. Counts if the summary is updated: PROVED 37 → 39,
STATED ONLY 26 → 24 (6 of which are now known false as generated).

# Session 3 (11 Nov 2026): the Alpern lower bound

**Quantifier check.** `obligation_lb_Alpern2003Theory_line_one_away_speed_0`,
`obligation_optimal_time_line_one_away_speed` (its `RNeedsAt` half) and
`obligation_lb_Alpern2003Theory_line_one_away_none_1` all read
`RNeedsAt … (fun w => u) (fun _ => True) ((3+u)²/(1-u)²)`: for each speed, the adversary picks
side and distance. For the speed-known variant this is the source's per-`v` statement
(Alpern–Gal, as cited by [Coleman2022Line, Theorem 6]); for the nothing-known variant it follows
(a strategy not knowing `u` is a strategy knowing `u`). No defect (unlike the toward rows).

**Proof plan (as implemented).**
1. Reference instance `w_ref` (same `u`, distance `D_ref` huge). For any instance `w` with
   capture time `t < D_ref`, `first_meeting w w_ref` gives `τ ≤ t` with the reference robot
   at `w`'s target (the other alternative is impossible: the robot is within `τ` of the origin).
   So with `x(t)` = first coordinate of the reference robot: if every instance had ratio `< ρ`,
   then (P): for `σ = ±1`, `1 ≤ d ≤ Dmax`, some `τ` with `(1-u)τ < ρ d`, `σ x(τ) - uτ = d`.
2. Pure part: `φ_σ(t) = σ x(t) - u t`. From `T_0` (level `A` on `+`), `T_{k+1}` = argmax of
   `φ_{-σ_k}` on `[0, T_k]`, `a_{k+1}` its value. Travel: `(1-u)T_k ≥ a_k + a_{k+1} + (1+u)T_{k+1}`.
   Adversary at level `a_{k+1} + δ` on the side of `a_{k+1}`: `a_k + a_{k+1} + (1+u)T_k ≤ ρ a_{k+1}`
   (if `a_{k+1} ≥ 1`), and `a_k < ρ - 1` if `a_{k+1} < 1`. With `A = (ρ-1)^{N+1}` all
   `a_1..a_N ≥ 1`.
3. Gal: `m_k = ((1+u)T_k + a_k)/a_k` satisfies `m_k ≥ m_{k+1} + η`, `c m_{k+1} < ρ - 1`,
   `c = (1+u)/(1-u)`, `η = (4c(c+1) - (ρ-1))/(4c) > 0` iff `ρ < 1 + 4c(c+1) = (3+u)²/(1-u)²`
   (the quadratic `c m² - (ρ-1) m + (c+1)(ρ-1)` has no root). `N` steps give `m_1 ≥ 1 + (N-1)η`,
   contradiction for `N` large.

**Result (session 3).** PROVED, in the new file
`MobilityMatters/Survey/MovingTargetSearch/AlpernLower.lean` (imports `Strategies`):
`Rows.obligation_lb_Alpern2003Theory_line_one_away_speed_0`,
`Rows.obligation_optimal_time_line_one_away_speed` (with `away_speed_zigzag_upper`),
`Rows.obligation_lb_Alpern2003Theory_line_one_away_none_1`, all from
`away_lower_alpern` (one robot, line, away, `knowsDistance = false`). Pieces: `gal_step`,
`gal_contra` (Gal's lemma with weights), `alpern_pure` (the trajectory argument: `amax`,
`chainT`, levels `a_k ≥ (ρ-1)^{N+1-k}`), `abs_coord_le_dist`, and the reduction to the
reference trajectory through `first_meeting`. The adversary's `ρ = max((3+u)²/(1-u)² - ε, 2)`;
`N = ⌈(ρ-1)/(cη)⌉ + 2`, `A = (ρ-1)^{N+1}`, distances up to `ρA/(1-u) + 1`.
Build: `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.MovingTargetSearch.AlpernLower`
exit 0, no warning in the file; `#print axioms` on the three rows: propext, Classical.choice,
Quot.sound. Import needed in `MobilityMatters.lean`:
`MobilityMatters.Survey.MovingTargetSearch.AlpernLower`.
Counts if the summary is updated: PROVED 39 → 42, STATED ONLY 24 → 21.

## Session 4 — rays (11 Nov 2026)

**Rows 40 and 43 (the "at least `m`" lower bounds, [Jawhar2026Capturing, Lemma 4.1]) — PROVED.**
New file `MobilityMatters/Survey/MovingTargetSearch/RaysLowerM.lean` (imports `Strategies`
and `Survey/LinearSearch/RaysLower`): `rays_two_lower` (any axes with two robots, rays, away;
any knowledge, any communication) and the rows
`RaysLowerM.Rows.obligation_lb_Jawhar2026Capturing_rays_two_sr_away_{speed,distance}_0`.
Adversary: the `m` static targets (`u = 0`) at distance `1`, one per ray (`lbInst m r`); they
look the same to the robots, so the runs agree until the first meeting `τ_r` (`first_meet`,
closed set; `agree_at`, continuity). With `r*` the ray of largest `τ_r`, the run of `r*` has
some robot on the point of every ray `r` at `τ_r`, and both robots on the point of `r*` at the
capture `t_c`. A robot visiting `j` such points needs `2j - 1` (`visits_lower`, via
`RaysLower.crossing`); the two robots visit `m + 1` points, so `t_c ≥ m` while `opt = 1`.
Build `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.MovingTargetSearch.RaysLowerM`
exit 0, no warning in the file; axioms: propext, Classical.choice, Quot.sound.

**Plan for the O-rows** (37, 38, 44): paired excursions on the star — at excursion `j` robot
`i` goes out on ray `(2j + i) mod m` to depth `(E_{j+1} - E_j)/2` and back, `E_j = c(a_j - 2)`,
`a_j = 2^(2^j)` (`c = d` known, `c = 1` none); every `⌈m/2⌉` consecutive excursions visit all
rays. Deviation at the end of the first excursion `K ≥ k0` on the target's ray (`k0`: catch
threshold as on the line), then both run down the target. Ratio `≤ a_{k0+h}`,
`h = ⌈m/2⌉`, `a_{k0} ≤ x²`: `O(M^{2^{h+1}})` (`d` known), `O(N^{2^{h+1}}/d)` (none).
Meets row 37 (`m` even, exponent `2^{(m+2)/2}`), row 38 (`2^{(m+4)/2}`), row 44 (`m` odd,
`2^{(m+3)/2}` times `M/d`). Row 42 (`m` odd, `M^{2^{(m+1)/2}+1}`) is NOT met by this class
(`m = 3`: our exponent 8; best fixed growth `a_{j+1} = a_j^α` gives `min α^{h+1}/(α-1) = 6.75`
> 5); the source's own proof (Thm 3.4) indexes the capture round as `r + (m-1)/2` after the
last missed round `r`, apparently one round short (the even case of the same scheme has
exponent `2^{(m+2)/2}` with the same number `m/2` of rounds per cycle).
Row 36 (exact, `u` known, `m = 2h` even): the same scheme with geometric excursions
`L_j = q^j`, `q = (h+1)(1+u)/(h(1-u))`, gives exactly the survey's ratio
`1 + 2(h+1)^{h+1}(1+u)^h/(h^h(1-u)^{h+1})` (previous visit of the target's ray `h`
excursions earlier failed: `d > (1-u)L_{j-h} - u E_{j-h}`).

**Rows 37, 38, 44 (O-rows, constant depending on `m`) — PROVED.** New file
`MobilityMatters/Survey/MovingTargetSearch/RaysTwo.lean` (imports `RaysLowerM`): the general
paired-excursion strategy `raysTwo` with arbitrary increasing ends `E` (`raysTwo_claim`:
admissible for every communication model — the deviation after `E_{K+1}` is justified by the
meeting on the way out of `K` and the face-to-face meeting at the origin at `E_{K+1}`), the
visit lemma `kVisit_spec`, and the rows
`RaysTwo.Rows.obligation_Jawhar2026Capturing_rays_two_{f2f_away_distance,f2f_away_none,sr_away_none}_0`
with `C m = 16^(2^⌈m/2⌉)·3^(2^(⌈m/2⌉+1))`, `25^(2^⌈m/2⌉)·27^(2^(⌈m/2⌉+2))`,
`1 + 25^(2^⌈m/2⌉)·27^(2^(⌈m/2⌉+1))`. Build exit 0, no warning in the file; axioms clean.
Next: row 36 (exact ratio, geometric ends).

**Row 36 (exact, `u` known, `m` even) — PROVED.** `RaysTwo.Rows.obligation_Jawhar2026Capturing_rays_two_f2f_away_speed_0`
(`rays_speed_upper`): geometric ends `gEnd q j = 2(q^j-1)/(q-1)`, `q = gq w = (n+1)(1+u)/(n(1-u))`,
`n = m/2`; `K` = `Nat.find` of (visit ∧ catch); margin identity `gEnd_margin`; previous visit
`K - n` missed (`gEnd_miss`) or `K < n` (`gEnd_first`, geometric sum); `gq_ratio` turns
`2n q^(n+1)/(1+u)` into the survey's formula. Build exit 0; axioms clean.
Remaining: row 39 (sr, `m` odd, exact), row 42 (sr, `d` known, `m` odd).

**Rows 39 and 42 — not proved (STATED ONLY), with the reasons.**
* Row 39 (sr, `u` known, `m` odd, the survey's `2/(1-u) + (m-1)(1+u²)/((1+u)(1-u)) Q^((m+1)/2)`,
  `Q = (m+1)(1+u)/((m-1)(1-u))`; `10` at `m = 3`, `u = 0`). The source's Algorithm 4 (paired
  excursions `a^r`, sender first) does not meet it. `m = 3`, `u = 0`, `a = 2`: ray 1 is visited
  by the receiver at excursions `j ≡ 0 (mod 3)` and by the sender at `j ≡ 2`; a static target
  just beyond `a^(j-2)` is missed by the receiver at `j-2` and found by the sender at
  `t₁ = E_j + d` (`E_j = 2(2^j - 1)`); the receiver, then at depth `d` on another ray, turns
  back: capture at `E_j + 3d`, ratio `3 + E_j/d → 3 + 8 = 11` (`j = 7`, `d = 32`: `350/32`).
  In general the sender case gives `1 + 2/(1-u) + (1+u)/(1-u) · E_j/d` and the sup
  `1 + 2/(1-u) + 2n Q^(n+1)/(1-u)` (`m = 2n+1`, optimal `a = Q`), which exceeds the survey's
  value by `1 + 2nQ^(n+1) u(1-u)/((1-u)(1+u)) > 0`. The paper's proof of Theorem 3.2 writes
  `CR ≤ 2u + …` (`u = 1/(1-v)`), dropping the `1` of `(d + 2t₁ - E_j)/d`, and its last step
  replaces `(1+2v)/2` by `(1+v²)`. No algorithm is known to meet the survey's value, and no
  lower bound refutes it (Theorem 3.3 gives `4 + 2√2` at `m = 3`): neither proved nor refuted.
* Row 42 (sr, `d` known, `m` odd, `O(M) + O(M^(2^((m+1)/2)+1) log² M)`): see the plan above —
  our paired excursions give the exponent `2^((m+3)/2)`; within the class of doubly
  exponential paired excursions the exponent is at least `min_α α^(h+1)/(α-1)` (`h = (m+1)/2`),
  above `2^h + 1` for `m = 3, 5`. The source's Theorem 3.4 proof counts `(m-1)/2` rounds after
  the last miss instead of `(m+1)/2`. Neither proved nor refuted.

**Session 4 summary.** PROVED: rows 36, 37, 38, 40, 43, 44 (six rows; family 42 → 48 PROVED,
STATED ONLY 21 → 15 if the summary is recounted). Not done: 39, 42 (reasons above). Files:
`Survey/MovingTargetSearch/RaysLowerM.lean`, `Survey/MovingTargetSearch/RaysTwo.lean` (imports
`RaysLowerM`, which imports `Strategies` and `Survey/LinearSearch/RaysLower`). Imports to add
to `MobilityMatters.lean`: `MobilityMatters.Survey.MovingTargetSearch.RaysLowerM`,
`MobilityMatters.Survey.MovingTargetSearch.RaysTwo`. Builds:
`LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.MovingTargetSearch.RaysLowerM` and
`… .RaysTwo`, exit 0, no warning in the two files; `#print axioms` on the six rows: propext,
Classical.choice, Quot.sound.

## The two-robot `toward`/`none` lower bounds (11 Nov 2026, fix-queue lane)

Rows: `lb_Jawhar2026Linear_line_two_f2f_toward_none_0` ([Jawhar2026Linear] Theorem 5.3),
`lb_Jawhar2025Linear_line_two_sr_toward_none_0` ([Jawhar2025Linear] Theorem 8), and the
optimality rows `optimal_time_line_two_{f2f,sr}_toward_none` (their upper halves are proved:
`Proofs.obligation_Jawhar2026Linear_line_two_f2f_toward_none_0`, `…_two_sr_…`, waiting at the
origin).

**The sources.**  [Jawhar2026Linear] Theorem 5.3: "if one of the two robots catches up to the target
at a distance `d'`, then the other robot would be at `−d'` … alternatively the adversary places the
target at `−d'`", giving `1 + 1/v`; the argument is informal (it does not say why the robots'
positions before the first meeting cannot depend on the side).  [Jawhar2025Linear] Theorem 8 is the
same statement for the sender/receiver model.

**Check against the generated statement** (restated 11 Nov 2026, item 12): `∀ alg solving every
admitted instance, ∃ u₀ > 0, ∀ ε > 0, ∃ w, u w = u₀ ∧ 1 + 1/u₀ − ε ≤ cost alg w`.  The model's goal
asks **every** robot to stand on the target (`Captured`) within the claimed ratio times
`optTime = d/(1+u)`.  At `u₀ = 1`, `d = 1`: `optTime = 1/2`, and the bound `2` follows from a capture
time `≥ 1`.  No discrepancy: the generated statement is what the argument below gives.

**The argument (rigorous, both communication models).**  The two instances `w₊`, `w₋`: target at
distance `1` on ray `0` resp. ray `1`, speed `1`, toward the origin; they look the same to the
robots (`SameKnown` for every knowledge: same `k`, `m`, `d`, `u`).  Suppose both are captured
before time `1` (`t₊, t₋ < 1`).  Let `τ = inf` of the meeting times in either run (`Met`).
1. *Agreement*: before `τ` every robot is at the same place in both runs (`CommOk.met`: a
   difference needs an earlier meeting); at `τ` too (unit speed: `dist ≤ 2δ` for every `δ`).
2. *A meeting just after `τ`*: for `η > 0` a meeting at `v < τ + η`, say in `w₊` by robot `j` at
   `1 − v`.  In `w₋` robot `j` is at the same point at `τ`, within `v − τ` of `1 − v`, and must be
   at `−(1 − t₋)` at `t₋ ≥ τ`: `2 − v − t₋ ≤ (v − τ) + (t₋ − τ)`, so `t₋ > 1 − η`.  Symmetric in
   `w₋`.  With `η = min(1 − t₊, 1 − t₋)/2` this contradicts `t₋ < 1` (resp. `t₊ < 1`).
So one of the two instances has its capture time `≥ 1`, ratio `≥ 2 = 1 + 1/u₀`.
3. *Non-vacuity*: the doubling zigzag captures every toward target (`Proofs.toward_claim_finite`),
   a solver in the same model.

Lemma groups: (a) the instances and their target positions; (b) agreement up to `τ`; (c) the
contradiction; (d) the rows.  File: `Survey/MovingTargetSearch/TowardNoneTwoLower.lean`.

**Progress (11 Nov 2026).**  (a)–(d) done in `Survey/MovingTargetSearch/TowardNoneTwoLower.lean`:
`inst`, `inst_wf`, `pos0`, `pos1`, `optTime_inst`; `capture_late` (agreement before and at the
first meeting `τ = sInf S`, then a meeting at `v < τ + η`); `lb_toward` (generic in the axes: any
team, any communication, any knowledge, on the line with a target moving toward the origin);
`solver` (the doubling zigzag, `Proofs.toward_claim_finite`).  Rows PROVED:
`lb_Jawhar2026Linear_line_two_f2f_toward_none_0`, `lb_Jawhar2025Linear_line_two_sr_toward_none_0`
(each with its solver), `optimal_time_line_two_{f2f,sr}_toward_none` (with the upper rows
`Rows.obligation_Jawhar202{6,5}Linear_…_toward_none_0`).  `lb_toward` also gives the one-robot row
`lb_Coleman2022Line_line_one_toward_none_0`; it is left to the deb lane
(`TowardSpeedLower.toward_none_one_fixed`), not booked here.

## The remaining STATED ONLY rows: examination (11 Nov 2026, fix-queue lane)

The adversaries at hand (the indistinguishability of `TowardNoneTwoLower`, the backward iteration
of `TowardSpeedLower` and `EvacuationRows/LineF2FLower`) give **lower bounds**; the open rows below
are mostly **upper bounds** of the sources' algorithms, or a lower bound that is the deb lane's
current work.  None is reached by them.

| row | generated bound | why not proved here | estimate |
|---|---|---|---|
| `Coleman2022Line_line_one_away_none_0` (PROVED, GENERATOR LOST THE BOUND) | capture only; source `1 + (16/d)(log log M + 3) M⁸ log² M` | restoring the bound needs a reviewed override and the source's doubly-exponential zigzag analysis (as the proved `Jawhar2025Linear_line_two_sr_away_none_0`, `N^(16/3)`) | ~1 session |
| `Jawhar2026Linear_line_two_f2f_away_none_0` (same) | capture only; source `12M⁷ + 192(log log M + 3)M¹⁰ log² M / d` | as above, two robots face-to-face | ~1 session |
| `Coleman2024Linear_line_one_away_none_1` | restored piecewise ratio (`1 + 8/d` for `E ≤ 4`, …) | the capture strategy does not meet it; needs [Coleman2024Linear]'s algorithm | ~1 session |
| `Coleman2024Linear_line_one_away_distance_1` | restored `9` for `u ≤ 3/4`, … | as above (distance known) | ~0.5 session |
| `Jawhar2025Linear_line_two_sr_away_distance_0` | `1 + O(M^{10/3} log M)` | the source's sr algorithm with known distance | ~1 session |
| `Jawhar2026Capturing_rays_two_sr_away_distance_0`, `…_away_speed_0` | rays, sender/receiver | parked (session 4): the source's Algorithm 4 does not meet the stated ratio (`m = 3, u = 0, a = 2`); a defect of the source, not of the statement | needs a corrected algorithm; open |
| `lb_Czyzowicz2021GroupEvacuation_line_two_sr_away_speed_0` | `3 + 2√2` at `u = 0` | **PROVED — 11 Nov 2026** (`AwaySpeedSRLower`): at `u = 0` the runs on static targets are `LineSRLower.SRRuns`; the deb lane's `ratio_ge` gives the bound; solver: row 27's strategy | done |
| `lb_Jawhar2026Capturing_rays_two_sr_away_speed_1` | `m + 1 + 2√2` at `u = 0` | the source adapts [Czyzowicz2021GroupEvacuation] Lemmas 26, 29 ("the proof is a sketch"); needs the sr bound above on `m` rays | ~1 session after the port |

## Note for the authors: [Jawhar2026Capturing] Algorithm 4 does not meet Theorem 3.2 (11 Nov 2026)

**Claim of the paper.**  Theorem 3.2: the competitive ratio of Algorithm 4
(`NDAwayMrayWithTwoRobotsS/R`, `m` odd, a sender `S` and a receiver `R`) is at most
`2u + (m−1)(1+v²)/(1+v) · ((m+1)(1+v)/((m−1)(1−v)))^((m+1)/2)` (`u = 1/(1−v)`, `v` the target's
speed), which is `10` at `m = 3`, `v = 0`, with `a = (m+1)(1+v)/((m−1)(1−v)) = 2`.

**Counterexample** (`m = 3`, `v = 0`, a static target, `a = 2`, exact arithmetic).  In iteration
`k ≥ 1` (lasting `2·2^k`, starting at `E_k = 2(2^k − 2)`) `S` explores ray `2(k−1) mod 3` and `R`
ray `2k − 1 mod 3`, both to the depth `2^k`.  Ray `0` is explored by `S` at `k ≡ 1 (mod 3)` and by
`R` at `k ≡ 2 (mod 3)`.  Put the target on ray `0` at distance `d = 33`:
* iterations `1, 2, 4, 5` reach ray `0` only to the depths `2, 4, 16, 32 < 33` (iteration `5` is
  `R`'s), iterations `3, 6` do not visit ray `0`;
* iteration `7` starts at `E_7 = 252`; `S` finds the target at `252 + 33 = 285` and informs `R`,
  which is then at depth `33` on ray `1`; `R` returns to the origin (`318`) and reaches the target at
  **`351`**;
* the optimal time is `d = 33`, so the ratio is **`351/33 = 117/11 ≈ 10.64 > 10`**.

As `d ↓ 2^(K−2)` with `K ≡ 1 (mod 3)` the ratio tends to `3 + E_K/2^(K−2) = 11 − 2^(4−K)`, so the
supremum is **`11`** (checked with exact rationals: `10.99999999…` at `K = 29`; the script is
below).  For a general `a` the sender case gives `3 + 2a²/(a−1) ≥ 11` (minimum at `a = 2`), so
no choice of `a` makes Algorithm 4 meet `10`.  In general (`m = 2n+1`) the sender case gives
`1 + 2/(1−v) + 2n Q^(n+1)/(1−v)` (`Q = (m+1)(1+v)/((m−1)(1−v))`), above the stated value.

**Where the proof slips.**  The proof of Theorem 3.2 bounds the capture time after `S` informs `R`
by `2u` plus the excursion sum, dropping the `d` that `R` needs to come back from its own depth
(the term `(d + 2t₁ − E_j)/d` loses its `1`), and its last step replaces `(1+2v)/2` by `1 + v²`.
The lower bound of Theorem 3.3 (`(m−1) + 2 + 2√2`, `4 + 2√2` at `m = 3`) is not affected; whether
some algorithm meets the stated `10` is open.  The survey rows `Jawhar2026Capturing_rays_two_sr_
away_speed_0` (and `…_distance_0`, whose proof has a similar count of rounds) stay STATED ONLY.

```python
from fractions import Fraction as Fr
def run(m, a, ray, d):          # Algorithm 4, static target on `ray` at distance `d`
    t = Fr(0)
    for k in range(1, 200):
        rS, rR, D = (2*(k-1)) % m, (2*(k-1)+1) % m, Fr(a)**k
        if rS == ray and d <= D:  # S finds it at t+d and tells R, at depth d on its ray
            return t + 3*d
        if rR == ray and d <= D:  # R finds it and stays; S is back at t+2D and walks d
            return t + 2*D + d
        t += 2*D
print(run(3, 2, 0, Fr(33)) / 33)   # 117/11
```

## Session of 11 Nov 2026 (fix-queue lane)

* **Row 67 PROVED** — `Survey/MovingTargetSearch/AwaySpeedSRLower.lean`
  (`obligation_lb_Czyzowicz2021GroupEvacuation_line_two_sr_away_speed_0_nonvacuous`): the static
  instances `staticInst k x` (`u = 0`, `d = |x|`) are well formed, look the same to the robots (`u`
  is the only datum they know), and their runs satisfy the fields of the deb lane's
  `EvacuationRows.LineSRLower.SRRuns` (start, unit speed, the line, capture by `c·|x|`, the met
  clause, the sender's channel, the partner of a receiver); if every claimed ratio at `u = 0` were
  below `3 + 2√2 − ε`, `SRRuns.ratio_ge` would give `3 + 2√2 ≤ 3 + 2√2 − ε`.  No optimality row
  (the survey records the measure as unknown for `u > 0`).
* **The `away` rows of item 3 — re-estimated, not started.**  All five need the sources' speed
  guessing (doubly exponential trips) with their exact constants: `Coleman2024Linear_line_one_away_
  distance_1` (`9` for `u ≤ 3/4` and `56.18 (1−u)^(−4+(log₂log₂ M)^(−2))`: the `9` part is the
  doubling path only if the trips also catch a moving target, which needs the source's trip
  lengths; ~1 session), `…_away_none_1` (Lemma 11's reduction to `d = 1`, then the same; +0.3),
  `Jawhar2025Linear_line_two_sr_away_distance_0` (`1 + O(M^(10/3) log M)`: a quick check of
  simple two-robot schemes — opposite directions, a slow sender — shows they cannot catch a fast
  target on the sender's side without guessing `u`, so the source's Algorithm is needed; ~1
  session), and the two "generator lost the bound" rows (~1 session each).

## Item (3)/(4) re-examined (11 Nov 2026, fix-queue lane)

* **`Coleman2024Linear_line_one_away_distance_1`** (`9` for `u ≤ 4`, `56.18 u^{4−(log₂log₂u)^{−2}}`
  above, `u = 1/(1−v)`): the `9` part is cheap (rounds 0 and 1 of Algorithm 1, `u₀ = 4`), but the
  row is one statement.  For `u > 4` the exponent bound needs `log₂ ∏ u_j ≤ 4 log₂ u_i − log₂ u_i /
  (log₂ log₂ u_i)² + O(1)` with `log₂ u_j = 3·2^j √(j+1) − 1`: the leading terms cancel to order
  `2^i/√i` while the margin is `2^i/i^{3/2}`, so the source's three summations by parts (Lemma 8)
  and the bounds on finite differences of `√x` by its derivatives (Lemmas 9, 10) are needed, plus
  the cases `4 < u ≤ u₁ ≈ 179.18` "addressed at the end" numerically.  Estimate 1.5–2 sessions.
  `…_away_none_1` adds Lemma 11's reduction (+0.3).
* **`Jawhar2025Linear_line_two_sr_away_distance_0`** (`1 + O(M^{10/3} log M)`): a simple
  two-robot scheme (the receiver walks one way at unit speed, the sender makes speed-guessing
  excursions `x_k = (d + v_k t)/(1 − v_k)` on the other side, the receiver fetches the sender at
  the origin when it finds the target) gives ratio `O(M)` on the receiver's side but only
  `O(M^4 · polylog)` on the sender's side (the same exponent as one robot, since only one robot
  guesses); the exponent `10/3` needs the source's interleaving of the guesses of both robots
  (Algorithm 5), whose proof of Theorem 6 has visible slips (signs in the recurrence for `x_i`, the
  factor `6^{(i−1)/2}` read as `6^{log log M / 2}`); it must be re-derived before formalising.
  Estimate ~1 session, with the risk that the stated exponent does not hold.
