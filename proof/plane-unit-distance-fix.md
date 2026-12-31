# Plane assembler: a fixed unit of distance, and δ known (fix-queue lane, 11 Nov 2026)

Status: DONE (assembler, generator, rebooking) — 11 Nov 2026.  Solver and lower-bound ports pending (proof lane).

## Defect

Commit 61df8991 (`proof/plane-async-migration.md`, "Session 2 results"; `verify/survey/gathering.md`
rows 40–53): the generated two-robot FCOM / FSTA rendezvous models have `frames = none`, read as
*every* similarity at every Look, scale included: Masuzawa's Variable Disorientation (VD).  Under
VD no FCOM ASYNC and no FSTA SSYNC rendezvous algorithm exists for any number of colours
([Masuzawa2026Disorientation] Theorem 1), so the upper-bound rows are false as generated and the
lower-bound rows vacuous.  The sources assume a fixed unit or δ known.

## Inventory (step 1)

* Survey data: `MobilityMatters/data/problems/pattern-formation/gathering.json`, variants
  `two-fcom`, `two-fcom-rigid`, `two-fsta`, `two-fsta-rigid`, `two-fsta-async` (rows 40–53);
  `two-fcom-ssync` (rows 36–39) and `two-lights` (31–35) are proved under VD and stay.
* Frames in the assembler: `PlaneFrames.holdsRun` (round runs, `Assemble/Plane.lean`) and
  `PlaneEventAdmitted` / `PlaneEvents.framesOk` (event runs).  `Frame.scale` multiplies global
  distances into local ones (`Frame.toLocal`).
* Lean consumers of the five models: `Survey/Gathering/TwoRobotNormalised.lean` (the normalised
  frame `nf p q` has `scale := (rr p q)⁻¹`: it rescales at every Look — every lower bound of rows
  41, 45, 47, 51, 53 uses it), `Survey/Gathering/TwoFcomAsyncSolves.lean` (round solvers over
  `.atomic`, and the booked `…_discharged` lower bound of row 45), `Formalization/Claims.lean`.

## Progress log

* Assembler (`Assemble/Plane.lean`): `PlaneUnit` (`variable` default / `fixed` / `known`),
  `PlaneUnit.Holds`, `PlaneUnit.withUnit` (definitionally the old constraint for `variable`),
  field `PlaneAxes.unit := .variable`; `PlaneFrames.holdsRun` (round runs) and the new
  `PlaneEvents.framesOkRun` (event runs, in `PlaneEventAdmitted`) add the unit constraint;
  helper lemmas `.allowed`, `holdsRun_of_one`, `framesOkRun.ok`, `framesOkRun_of_one`.
  Generic consumers patched (PlaneAsync, PlaneArbitraryLights, CompassTwo, Scope, Scattering).
* Generator: `PLANE_UNIT_ROUTING` (scripts/generate_models.py) with the source sentences;
  regenerated (only `Survey/Gathering/Models.lean` changed: five `unit :=` lines + docstrings);
  `--check` clean.  `formalize.py` dry run: Claims unchanged (no bound mentions δ or the unit).
* `TwoRobotNormalised.lean`: the row theorems of the five variants removed (their adversary
  rescales); `fsta_vd_no_solver` kept as the VD diagnostic.  `TwoFcomAsyncSolves.lean`: the
  `…_discharged` lower bounds of rows 41/45 removed; `_ssync` round solvers compile unchanged.

## Per variant: what the source assumes, and the routing

Sources read in full (`pdftotext`): [Flocchini2016Constant], [Masuzawa2026Disorientation],
[Otaka2026TwoState]; survey data `pattern-formation/gathering.json`.

| variant (rows) | source assumption | unit routed |
|---|---|---|
| `two-fcom` (40–42) | Flocchini Thm 19 / Alg. 5: non-rigid ASYNC, "with knowledge of δ"; §5 "knowing δ implies also that the robots can agree on a unit distance". Alg. 5 reads only the distance and the direction to the other robot. | `known` (common unit = the unit of δ; δ known) |
| `two-fcom-rigid` (43–45) | Flocchini §2 "each robot has its own coordinate system and its own unit distance, which may differ"; Alg. 2 (12 colours) compares the two units, reads no direction. Masuzawa Thm 10 (6 colours): VD+FUD, "the scaling factor of each robot's local coordinate system remains fixed". Masuzawa Thm 1(ii): under VD (rescaling) impossible. | `fixed` (VD+FUD) |
| `two-fsta` (46–48) | Flocchini Thm 18 / Alg. 4: non-rigid SSYNC "with knowledge of δ" (common unit, §5). | `known` |
| `two-fsta-rigid` (49–52) | Flocchini Thm 13 / Alg. 1 (6 states): own unit per robot **and** fixed disorientation (uses directions: S2left/S2right). Masuzawa Thm 8 (3 colours): VD+FUD, removes the fixed-disorientation assumption. | `fixed` (VD+FUD; row 49's ≤ 6 is met by Masuzawa's 3) |
| `two-fsta-async` (53) | open question (Flocchini §6; Masuzawa Table 2, VD+FUD ASYNC FSTA "3-?"); under VD impossible already in SSYNC (Masuzawa Thm 1(i)). | `fixed` |
| `two-fcom-ssync` (36–39), `two-lights` (31–35), every other plane variant | Flocchini Thm 16 "no common unit" (class L works under VD); Heriban works under VD. | `variable` (unchanged) |

Neither "δ known without a common unit" nor "a common but unknown unit" is needed by any
source; with one program for both robots, "δ known" forces a common unit (both robots read the
same constant), which is how `known` is defined.  The model's δ is the fixed `1` of
`.nonRigid 1`, so a program of the model knows δ as the constant `1` in its own coordinates
exactly when its frame has scale `1`.

## Model / generator changes

* `Assemble/Plane.lean`: `inductive PlaneUnit | variable | fixed | known`; `PlaneUnit.Holds`
  (`variable`: `True`; `fixed`: `∃ s : Fin k → ℝ, ∀ t i, scale t i = s i`; `known`:
  `∀ t i, scale t i = 1`); `PlaneUnit.withUnit u P sc` (= `P` for `variable`,
  **definitionally**; `P ∧ Holds` otherwise); field `PlaneAxes.unit : PlaneUnit := .variable`.
  Round runs: `PlaneFrames.holdsRun fr e := axes.unit.withUnit (FramesAllowed …) (scales)`.
  Event runs: `PlaneEvents.framesOkRun axes alg adv` replaces `∀ m, framesOk …` in
  `PlaneEventAdmitted`; `PlaneEventAdmitted.roundRun`, `PlaneEventSolves.holds_round` and
  `assemble_solves_holds_round` take `framesOkRun` (the round run's choices are re-indexed by
  `m / 3k`, `PlaneUnit.withUnit.map`).  Lemmas: `withUnit.left/.holds/.map`, `withUnit_intro`,
  `holds_of_one`, `Holds.comp`, `PlaneFrames.holdsRun.allowed`, `PlaneFrames.holdsRun_of_one`,
  `framesOkRun.ok`, `framesOkRun_of_one`.  The unit is not in `axisValues`, so no assumption
  list changes (`model_<v>_assumptions` unchanged).
* Defaults: every variant not in the table gets `unit := .variable`, definitionally the old
  constraint; the full library built with only generic call sites touched (`PlaneAsync`,
  `PlaneArbitraryLights`, `CompassTwo` ×2, `PatternFormation/Scope`, `Scattering/Proofs` ×2,
  `fsyncRun_admitted` in `Plane.lean` — all frames of scale 1 or a projection `.allowed`/`.ok`).
* `scripts/generate_models.py`: `PLANE_UNIT_ROUTING` (the reviewed table above, with the
  source sentences), emitted as `unit := .known/.fixed` and quoted in the docstring of
  `axes_<v>`.  Regenerated: only `Survey/Gathering/Models.lean` changed (five variants).
* `scripts/formalize.py`: unchanged; dry run identical to `Formalization/Claims.lean` (no
  bound mentions δ or the unit).

## Status changes (verify/survey/gathering.md, all dated 11 Nov 2026)

| row | before | after | reason |
|---|---|---|---|
| 40, 42, 43, 44 | STATED ONLY (false as generated) | STATED ONLY (true as generated, port pending) | the routed unit admits the sources' algorithms |
| 41, 45 | PROVED (NON-VACUITY PENDING) | STATED ONLY | the proof's normalised frames rescale at every Look: not admitted under `known`/`fixed`; Otaka Thm 1 (common unit) still makes the row true — port pending |
| 46, 48, 49, 50, 52 | STATED ONLY (false as generated) | STATED ONLY (true as generated, port pending) | as 40 |
| 47, 51, 53 | PROVED (VACUOUS) | STATED ONLY | as 41; and no longer vacuous in principle (solvers exist for 47, 51) |

Theorems removed: `TwoRobotNormalised.obligation_lb_Otaka2026TwoState_two_fcom_0(_fixed)`,
`…_two_fcom_rigid_0(_fixed)`, `…_two_fsta_0_vacuous(_fixed)`, `…_two_fsta_rigid_0_vacuous(_fixed)`,
`…_two_fsta_async_0_vacuous(_fixed)`, `fsta_models_no_solver`, `vacuous_rows_small_admitted`;
`TwoFcomAsyncSolves.obligation_lb_Otaka2026TwoState_two_fcom(_rigid)_0_discharged`.  Added:
`TwoRobotNormalised.fsta_vd_no_solver` (the VD diagnostic, Masuzawa Thm 1(i) analogue).  The
generic `fcom_question`, `fsta_question`, `fsta_no_solver` stay (about `axes2`, unit
`variable`; they still discharge rows 37–39 of `two-fcom-ssync`).  The `_ssync` round solvers of
`TwoFcomAsyncSolves` compile unchanged over the re-routed `.atomic` axes (they do not read the
frames) and remain superseded round proofs, not the rows.

## Which proofs are now possible (for the proof lane; none attempted here)

* **Round proofs that are the rows (SSYNC variants):** row 46 — Algorithm 4 of
  [Flocchini2016Constant] (three internal states, δ known) in `model_two_fsta`; rows 49, 50 —
  NS-FSTA-3-color of [Masuzawa2026Disorientation] (Thm 8, VD+FUD, rigid) in
  `model_two_fsta_rigid` (row 49's ≤ 6 follows).  Flocchini's six-state Algorithm 1 is *not*
  correct in the re-routed model (it needs fixed directions).
* **Lower bounds (all five variants):** Theorem 1 of [Otaka2026TwoState] (two colours do not
  suffice, SSYNC, rigid, common unit, fixed disorientation): its adversary (point-symmetric frames
  of one common scale, here scale 1 — admitted under both `known` and `fixed`) is a round run;
  for ASYNC rows 41, 45, 53 it lifts through `assemble_solves_holds_round` (now taking
  `framesOkRun`, discharged by `framesOkRun_of_one`).  Then 48, 52 (with 46/47, 50/51) follow.
* **Event-level (big; not to be done in the fix lane):** row 40 — Algorithm 5 (three colours,
  δ known, non-rigid ASYNC) with stale snapshots; rows 43, 44 — NS-FCOM-6-color of Masuzawa
  (Thm 10, VD+FUD, rigid ASYNC); row 42 — 40 + 41.
* Row 53 (open question): only the lower bound; with no ASYNC FSTA solver it would be
  PROVED (NON-VACUITY PENDING).

## Checks (11 Nov 2026)

* `.venv/bin/python scripts/formalize.py --out <scratchpad>/Claims.new.lean`: identical to
  `Formalization/Claims.lean`.
* `generate_models.py` regenerated; `--check`: "every generated file is up to date".
* `LEAN_NUM_THREADS=3 lake build MobilityMatters`: "Build completed successfully (9857 jobs)",
  exit 0 (last run after the final docstring edit).
* `lake env lean scripts/audit_axioms.lean`: "checked 49432 theorems; non-standard axioms: 0",
  exit 0.
* `site/build_progress.py` then `python -m unittest test_progress_snapshot`: 34 tests OK.
* `scripts/test_formalize_sector.py`, `test_linked_source_drift.py`, `test_formalize_bounds.py`:
  OK.

# Session 2 (11 Nov 2026): proofs in the repaired models

## Design of item 1 — Otaka 2026 Theorem 1 with mirror frames of scale 1

Mirror frame `mf p q` (origin `p`, scale `1`, the rotation of `nf` taking `q - p` to the positive
`x`-axis).  Under `advM` each robot gets `mf (own) (other)`: it sees itself at `0` and the other
robot at `rE r = (r, 0)`, `r = |p - q|` (the same `r` for both robots).  So a robot's view is a
function `cv r a b` of `r`, its own colour `a` and the other's `b`; its local destination is
`D r a b`; FCOM: `D` ignores `a`; FSTA: `D` ignores `b`.  Geometry (scale 1):
* `(mf p q).toGlobal D = q ↔ D = rE r` (a single active robot hits the other);
* `(mf q p).toGlobal D = (mf p q).toGlobal (rE r - D)` (point reflection through the midpoint),
  so two active robots collide `↔ D₀ + D₁ = rE r`.

**Certificate at `d > 0`**: `∀ a, D d a a ∈ {0, rE d}`.
* (A) If some `d` is a certificate: start at `0`, `rE d`, both colours the initial one; FSYNC.
  Invariant: positions `{0, rE d}` (in some order), equal colours.  Both robots have the same
  view, so both stay (`D = 0`) or both swap (`D = rE d`); the colours stay equal.  Never
  gathered; FSYNC is fair.
* (B) Otherwise, from any start of two points: round `t` activates both if `D₀ + D₁ ≠ rE r`,
  else the robot `t mod 2` alone.  A single robot `i` is safe unless `Dᵢ = rE r`; if both are
  unsafe and robot `i` alone is unsafe then `Dⱼ = 0`, the two observed colours differ (`r > 0`),
  and with at most two colours every colour is one of them: `r` is a certificate
  (using the FCOM / FSTA independence).  Fair: a robot not active at `t` is the robot
  `(t+1) mod 2`, active at `t + 1`.
Scale `1` everywhere, so the frames meet `known` and `fixed` (`holds_of_one`); travel `1`, so
moves reach their destination under rigid and non-rigid movement.  SSYNC rows directly; ASYNC rows
through `assemble_solves_holds_round` (`framesOkRun_of_one`).  File:
`Survey/Gathering/TwoRobotMirror.lean`.

## Item 1 — DONE (11 Nov 2026)

`Survey/Gathering/TwoRobotMirror.lean` (imported by `TwoFcomAsyncSolves.lean`):
`mirror_not_solves` (the two runs above), `fcom_questionU`, `fsta_questionU`, and the five rows
`obligation_lb_Otaka2026TwoState_two_fcom_0_discharged`, `…_two_fcom_rigid_0_discharged`,
`…_two_fsta_0_discharged`, `…_two_fsta_rigid_0_discharged`, `…_two_fsta_async_0_discharged`
(axioms: `propext`, `Classical.choice`, `Quot.sound`).

## Item 2 — infrastructure (11 Nov 2026)

`Survey/Gathering/TwoFstaLine.lean`: a *line program* (rule `ρ : ℝ → Fin c → Fin c × ℝ`: from the
local distance `d` and the own colour `a`, new colour `(ρ d a).1`, local destination
`own + (ρ d a).2 • (other - own)`); `line_step`: one engine round is the analytic `lineRound`
(active robot `i` heads for `x i + λ • (x j - x i)`, `λ = (ρ (sᵢ·|xᵢ - xⱼ|) aᵢ).2`, `sᵢ` its frame
scale, movement `moveTo`); `solves_of_line` / `claimT_of_line`: an analytic `LineConverges mv u ρ a0`
(fair nonempty SSYNC rounds, positive scales meeting the unit `u`, any travels) gives the generated
`ClaimT` with at most `q ≥ c` colours.

### Design: row 46, Algorithm 4 of [Flocchini2016Constant] (δ = 1, unit `known`: all scales 1)

Colours `A = 0, B = 1, C = 2`, start `A`.  `ρF d a`: `d = 0` → `(a, 0)`; `A`: `d < 1/2` →
`(A, 1 - 1/(2d))` (to distance `1/2` on the far side), `1/2 ≤ d < 1` → `(B, 1)`, `d ≥ 1` →
`(A, 1/2 - 1/(4d))` (`1/4` before the midpoint); `B`: `1/2 ≤ d < 1` → `(C, 1/2)`, else `(B, 0)`;
`C` → `(C, 1)`.  Non-rigid moves (`stopPoint`, δ = 1): a target closer than `1` is reached; a
farther one is approached by at least `1`, on the segment.  Phases: (1) `(A,A)`, `d ≥ 1`: each
active robot moves `a ∈ [min(L,1), L]`, `L = d/2 - 1/4 ≥ 1/4`, towards the other: `d' ≥ 1/2`,
`d' ≤ d - 1/4`; `d < 1/2`: one round to `d' ∈ [1/2, 1)` (single: `1/2`; both: `1 - d`); (2)
`(A,A)`, `d ∈ [1/2,1)`: single → gathered, both → swap to `(B,B)`, same `d`; (3) `(B,B)`: both →
gathered at the midpoint, single → `(C at the midpoint, B)`, distance `d/2 < 1/2`; (4) the `B`
robot stays (its `d` is not in `[1/2,1)`), the `C` robot reaches it on its next activation
(fairness).  Gathered configurations stay (`λ • 0`).

### Design: rows 49, 50, NS-FSTA-3-color of [Masuzawa2026Disorientation] (rigid, unit `fixed`)

Colours `A = 0, B₀ = 1, B₁ = 2`; `κ d = ⌊log₂ d⌋ mod 2`, so `κ (d/2) ≠ κ d`.  `ρM d a`: `d = 0` →
`(a, 0)`; `A` → `(B_{κ d}, 1)`; `B_k`: `κ d = k` → `(A, 1/2)`, else `(B_k, 0)`.  Robot `i` measures
`sᵢ·D` with `sᵢ` constant (fixed unit).  From `(A,A)` at `D`: single → gathered; both → swap to
`(B_{κ(s₀D)}, B_{κ(s₁D)})` at `D`; then both → gathered at the midpoint; single `i` → `(A at the
midpoint, B_{κ(sⱼD)})` at `D/2`, where `j` stays for ever (`κ(sⱼD/2) ≠ κ(sⱼD)`) and `i` reaches `j`
on its next activation.

## Item 2 — rows 49, 50, 52 and the non-vacuity of 51: DONE (11 Nov 2026)

`Survey/Gathering/FstaFixedUnit.lean` (imported by `TwoFcomAsyncSolves.lean`): `kbit_half`
(halving flips `⌊log₂ d⌋ mod 2`), the rule `ρM`, one-round lemmas `AA_step`, `Q2_step`,
`Q3_step`, `gathered_step`, and `converges : LineConverges .rigid .fixed ρM 0`; rows
`obligation_Masuzawa2026Disorientation_two_fsta_rigid_1_discharged` (≤ 3),
`obligation_Flocchini2016Constant_two_fsta_rigid_0_discharged` (≤ 6, by the 3-colour program),
`obligation_optimal_colours_two_fsta_rigid_discharged` (exactly 3), `two_fsta_rigid_nonvacuousT`.
Row 46 (Algorithm 4): delegated to a proof lane, file `Survey/Gathering/FstaDeltaKnown.lean`.

## Item 3 — design note: the event-level rows 40, 43, 44 (no proof here)

Both rows are about FCOM robots in the **event** semantics of ASYNC (`PlaneEventAdmitted`: Look,
Compute, Move events, stale snapshots, robots seen while moving).  Template to copy: the
two-robot event proofs `HeribanTwoLightsAsyncRigid.lean` / `HeribanTwoLightsAsyncNonRigid.lean`
(row 33, LUMI) and `PatternFormation/CompassTwo.lean` (`ERun` invariants over held snapshots).
Shared first step (small): an **FCOM line program** like `TwoFstaLine` — destination
`own + λ(d, colour seen) • (other - own)` read off `othersLights` (cf. `TwoFcomNative.otherSeen`),
`dist_toLocal`/`toGlobal_line` for frame equivariance; an event-level lemma "the target a
*Compute* produces from a (possibly stale) snapshot is the global point `x + λ (y - x)` of the
positions *recorded in that snapshot*", scale `sᵢ` read from the run (`framesOkRun`, `.holds`).

**Row 40 — Algorithm 5 of [Flocchini2016Constant]** (colours Start / Ready / Come, δ known, unit
`known`, non-rigid).  Every move is shorter than δ except the midpoint and chase moves, which
are at most δ (`δ < dist ≤ 2δ` ⇒ half ≤ δ), so in fact **every move is reached exactly**
(`stopPoint` below δ): the non-rigidity disappears and the proof is about stale snapshots only.
Lemma list: (1) Start phase: a robot that sees `Start` moves exactly `δ/2` towards (`d > 2δ`) or
away (`d ≤ δ`); measure: the number of `δ/2` steps to reach `(δ, 2δ]`; (2) a robot that turns
`Ready` on a snapshot at distance in `(δ, 2δ]` sees, when the other's pending Start move
completes, a distance still in `(δ, 2δ]` (the other moves monotonically by `δ/2`, and the
reader saw an intermediate distance; check both directions); (3) the Ready/Come handshake: the
first `Come` robot goes to the midpoint; the other either sees `Ready`… (the source's
paragraph); the chase terminates because the `Ready` chaser's target is the `Come` robot's
current (or recorded) position and every pending move is at most δ.  Risk: the source's proof
is two paragraphs; **first** replay Algorithm 5 on exhaustive short event runs with exact
arithmetic (`search/plane-async/`, like `alg3_async.py`) before porting.  Size: large (≈ the
Heriban non-rigid file).

**Rows 43, 44 — NS-FCOM-6-color of [Masuzawa2026Disorientation]** (colours `I, C₀, C₁, C₂, M, N`;
`(2,3)`-classes `κ⁽³⁾ d = ⌊log₂ d⌋ mod 3`; unit `fixed`, rigid).  Rules (Table, §6.3): `I` →
`C_{κ}` stay; seeing `C_j`: offset `Δ = κ - j mod 3`: `0` → `M` + midpoint, `1` → `M` + other,
`2` → `N` stay; seeing `M` → keep, stay; seeing `N` → `M` + other.  Proof skeleton (source
Thm 10, Appendix S): (1) **moving guard** (Lemma 4): a non-null move is computed only together
with the colour `M`, and every fresh Look of the peer while `M` shows is null — at most one stale
cycle of the peer is pending (event-model lemma over `ERun`: pending computes are those whose
Look precedes the `M`); (2) before the first `M` every action is null, so the distance is the
initial `D` and the phase colours are consistent with it; (3) **phase complementarity**
(Lemma 2: offsets `(0,0), (1,2), (2,1)`) ⇒ the first non-null pair is `O/S`, `H/H` or `H/S`;
(4) each case: rigid `O/S` meets; `H/H` both go to the same midpoint and the first arrival is
null afterwards (`M` seen, or offset 2 ⇒ `N`); `H/S` the halving shifts the class by one, offset 2,
`N`, the peer then sees `N` and comes (guard again).  Row 43's `≤ 12` follows from row 44's six
colours.  Risk: a preprint; replay the rules on exhaustive event runs (exact arithmetic, a few
`D`, units) before porting.  Size: large; the guard lemma is the reusable piece.

## Item 2 — row 46 and the optimality / non-vacuity of rows 47, 48: DONE (11 Nov 2026)

`Survey/Gathering/FstaDeltaKnown.lean` (proof lane, verified here): Algorithm 4,
`lineConverges_ρF`, `obligation_Flocchini2016Constant_two_fsta_0_discharged`; added here:
`obligation_optimal_colours_two_fsta_discharged`, `two_fsta_nonvacuousT`.

## Fix-queue generator items done in this session (11 Nov 2026)

* **Rays O-rows** (`Jawhar2026Capturing_rays_two_{f2f,sr}_away_{distance,none}_0`): reviewed
  `o_const_of = ("m", …)` in `REAL_PARAM_VARIANTS`: `∃ C : ℕ → ℝ, RClaimAt … C (M.edges w) * max 1 …`
  (the source's proof of Thm 2.2 hides `4^{m/2}`; the ratio is at least `m`, Lemma 4.1).
* **Toward-none lower bounds** (`lb_*_toward_none_0`, `optimal_time_*_toward_none`, one robot, two
  f2f, sender/receiver): reviewed `adversary` in `REAL_PARAM_VARIANTS`: "every algorithm that meets
  the goal has, for every ε > 0, an admitted instance with `u > 0` and ratio ≥ `1 + 1/u - ε`"
  (Coleman Thm 18, Jawhar 2026 Thm 5.3, Jawhar 2025 Thm 8 pick `v` from the strategy).
  `Strategies.lean` `Refuted`: now `not_legacy_lb_*` about the inline legacy per-speed reading.
  The away-none lower bounds (`lb_Alpern2003Theory_line_one_away_none_1`,
  `lb_Coleman2022Line_line_one_away_none_2`) are bounds for robots that **know** `u` (and `d`),
  so the per-speed reading is right there (one algorithm restricted to a speed is a known-speed
  algorithm): unchanged.

## Session 2 checks (11 Nov 2026)

`LEAN_NUM_THREADS=3 lake build MobilityMatters`: "Build completed successfully (9868 jobs)", exit 0.
`lake env lean scripts/audit_axioms.lean`: 50224 theorems, non-standard axioms 0.  Site progress
+ snapshot unittest: 34 OK.  `generate_models.py --check`: up to date.  The three script tests:
OK.  `formalize.py` dry run identical to the installed `Claims.lean`.

## Item 3 progress (session 3, 11 Nov 2026)

### Step 1 — replays on adversarial event runs, exact arithmetic (DONE)

Scripts in `search/plane-async/` (exact `Fraction`s, 1-D: both algorithms read only the distance
and the line to the other robot, so rotations/reflections are irrelevant; our event semantics:
Look snapshot, colour visible at Compute, target fixed at Compute, progress events = robot seen
mid-move, Arrive; the state graph is explored exhaustively and every SCC is checked for a fair
cycle — both robots arrive inside it — through a non-gathered state).

* **Algorithm 5 of [Flocchini2016Constant] (row 40): FAILS in our event model**, even with every
  move reaching its target.  `alg5_replay.py` finds fair non-gathering cycles from every start
  tried; `alg5_lasso.py 1/2 0` prints one (δ = 1, start `0`, `1/2`, both Start; no progress
  events, every move reaches its target):
  1. robot 1 alone: Start moves away to `1`, `3/2`; at distance `3/2 ∈ (δ, 2δ]` it turns Ready;
  2. robot 0 looks (Ready at `3/2`), computes **Come, target the midpoint `3/4`**, does not move yet;
  3. robot 1 looks (Come at distance `3/2`), turns Ready and chases robot 0's **current** position
     `0`, arrives there; looks: Come at distance `0` → **"Come, terminate"** (line 20), held as a
     stale snapshot;
  4. robot 0 completes its move to `3/4`: the robots are apart, both will show Come;
  5. from (Come, Come) at distance `3/4 ∉ (δ, 2δ]` the cycle: both look (Come at `3/4`), both
     turn Ready and target the other's position — they **swap**; each then sees Ready at `3/4`
     (not in the band) → Come, stay; both Come at `3/4` again; repeat.  Fair, never gathered.
  The run uses line 20's `terminate`: a terminated robot never moves again, but an FCOM program
  of our model has no state but the light it shows and runs cycles for ever, so it cannot
  terminate (it reacts to Come at a positive distance by chasing).  `alg5_terminate.py` honours
  `terminate` (a robot that computes line 20 has no more events; fairness only for live robots):
  **no** bad cycle and no non-gathered dead end from 20 starts (`d ∈ {1/4,…,4, 5, 13/2, 7/3,
  10/7}`, ≤ 1 progress event per move, non-rigid stops δ / target / halfway), 0.7 s.
  **Row 40 stopped (model gate):** the source's Algorithm 5 needs termination, which the
  generated FCOM model (programs read the other robot's light only; every correct robot completes
  infinitely many cycles) cannot express.  Whether some other ≤ 3-colour FCOM program solves the
  generated row is not known here; rows 40 and 42 stay STATED ONLY.  Decision for the user:
  either a termination reading of FCOM ASYNC in the assembler, or the row stays open as generated.
* **NS-FCOM-6-color of [Masuzawa2026Disorientation] (rows 43, 44): SURVIVES.**
  `ns_fcom6_replay.py`: 800 instances (8 distances × 10 × 10 fixed scales `s₀, s₁`, ≤ 2 progress
  events per move at fractions 1/2, 1/3, 3/4), no fair non-gathering cycle (≤ 804 states each,
  1.9 s).  Sanity check: the same checker on NS-FCOM-4-color (no guard colours, initial swap)
  finds fair non-gathering cycles on every instance tried (the source says it needs CM-atomic
  ASYNC).  Port: rows 43, 44, then non-vacuity of row 45.

### Step 1b — the 6-colour port is blocked: our FCOM programs cannot `Keep` (model gate)

NS-FCOM-6-color uses the empty light update `Keep` twice: seeing `M` → `(Keep, Stay)` (the guard)
and distance `0` → `(Keep, Stay)`.  [Masuzawa2026Disorientation] §2.1 defines FCOM with partial
updates ("In both FSTA and FCOM, Keep denotes the empty update and leaves the entire light
unchanged").  In our assembler an FCOM program cannot express it: `PlaneAlgo.compute` reads only
the view (`PlaneAlgo.algorithm`: `compute := fun _ snap => alg.compute (view snap)`, the internal
state is not an input), the FCOM view has no own light (`LightConstraint .others`,
`planeLightSystem_fcom`), and the *Compute* event always writes the output colour
(`EState.run`, `.compute`).  This is [Flocchini2016Constant]'s FCOM ("by their next cycle they
forget even the color of their own light"; the light "is set by the robot during each Compute
phase"), not Masuzawa's.
Replays of the Keep-free substitutes (`ns_fcom6_nokeep.py`: seeing `M` → any constant colour ×
distance 0 → any constant colour, 36 variants; `ns_fcom6_nokeep2.py`: seeing `M` → `C_{κ+k}`,
k = 0, 1, 2): **every one fails** — a fair non-gathering cycle, or an unbounded state space
(endless halvings).  Example (`ns_lasso.py`, seeing `M` → `N`, distance 0 → `N`, `D = 1`, units
1, 1, no progress events): robot 0 publishes `C₀`; robot 1 (offset 0) computes `M` + midpoint;
robot 0 looks (sees `M`), robot 1 arrives at `1/2`, looks (sees `C₀`, offset 2); robot 0 writes
`N` — it overwrote its phase colour, which `Keep` would have kept; robot 1 writes `N`; from
`(N, N)` the two robots alternately swap / chase and re-separate (a robot at distance 0 writes
`N` on a stale snapshot), for ever.
**Row 44 stopped (model gate):** porting the source's algorithm needs FCOM programs that may keep
their light (an assembler decision: e.g. a `Keep` output, or the own light visible to the
*Compute* but not to the peer).  Row 43 does not need it: see Step 1c.

### Step 1c — Algorithm 2 of [Flocchini2016Constant] (12 colours, row 43's own source): SURVIVES

Algorithm 2 (Theorem 15, rigid ASYNC, own unit per robot; its line 48 `terminate` is not needed
in the replays) always writes its light, so it is a program of our FCOM model.  Its state graph
is infinite (repeated approach halvings while the peer is delayed), so: `alg2_bounded.py` bounds
the asynchrony (a robot completes at most `K` cycles while the other completes none — every fair
run of such an adversary is a fair run of ours) and checks every SCC exhaustively:
`K = 2`, no progress events: 150 instances (6 distances × 5 × 5 units), 0 failures, 7 s;
`K = 3`: 0 failures, 23 s; `K = 1` and `K = 2` with one progress event per move: 0 failures,
2 s / 11 s.  `alg2_lasso.py` (unbounded asynchrony, DFS to depth 60, our model without
termination): no lasso on 5 instances.  Sanity check: the same checker finds fair non-gathering
cycles when line 41's test `dist = 2` is removed.  `alg2_replay.py` (unbounded, CAP) is the
original exhaustive attempt: finite only for small starts (OK there, with or without `terminate`).
**Not ported here:** a 12-colour event-level proof (phases Test/approach with stale halvings,
the move-away to the sum of the units, the swap, the unit comparison `>2 / =2 / <2`) is a new
proof — the source's is a sketch — and much larger than the Heriban files (≈ 1.6k lines for two
colours).  It is the candidate for row 43 (≤ 12) in a separate lane.  Row 44 (≤ 6) is not given
by it.

### Item 3 status (session 3, 11 Nov 2026)

| row | result |
|---|---|
| 40 (`two-fcom`, ≤ 3, Alg. 5) | **stopped, model gate**: Algorithm 5 fails in our event model without `terminate` (run above); STATED ONLY |
| 42 (`two-fcom`, exactly 3) | waits for 40; STATED ONLY |
| 41 (`two-fcom`, lb) | PROVED (NON-VACUITY PENDING): no same-model 3-colour solver |
| 43 (`two-fcom-rigid`, ≤ 12) | not done: Masuzawa gated (Keep); Algorithm 2 survives the replays, port not attempted (size); STATED ONLY |
| 44 (`two-fcom-rigid`, ≤ 6, Masuzawa) | **stopped, model gate** (Keep); STATED ONLY |
| 45 (`two-fcom-rigid`, lb) | PROVED (NON-VACUITY PENDING): would follow from 43 (any ≥ 3-colour solver) |

No Lean file was written in this session (nothing to port without a gate decision); scripts:
`search/plane-async/alg5_replay.py`, `alg5_lasso.py`, `alg5_terminate.py`, `ns_fcom6_replay.py`,
`ns_fcom6_nokeep.py`, `ns_fcom6_nokeep2.py`, `ns_lasso.py`, `alg2_replay.py`, `alg2_bounded.py`,
`alg2_lasso.py` (exact `Fraction`s; total CPU ≈ 2 min).
