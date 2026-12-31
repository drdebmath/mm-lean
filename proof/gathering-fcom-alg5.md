# Gathering row 40 (`two-fcom`, ≤ 3 colours): Algorithm 5 of [Flocchini2016Constant] at the event level

Status: **in progress** (progress log at the end; a session can be cut off).

## 0. Model and program

`model_two_fcom` (`axes_two_fcom`): FCOM, ASYNC event runs, non-rigid moves with `δ = 1`
(`stopPoint p D τ 1`), unit `known` (every frame has scale 1), rotations/reflections/origins
free at every *Look*, `terminate = true` (a robot whose *Compute* is terminating has no event
afterwards; fairness only for the robots that never terminate), no `Keep`.

Algorithm 5 (colours `S = Start`, `R = Ready`, `C = Come`; initial `S`), seeing the other robot's
colour `c` at distance `d`:

| seen | condition | colour | destination | halt |
|---|---|---|---|---|
| `S` | `d = 0` | `C` | stay | |
| `S` | `0 < d ≤ 1` | `S` | away by `1/2` | |
| `S` | `d > 2` | `S` | towards by `1/2` | |
| `S` | `1 < d ≤ 2` | `R` | stay | |
| `R` | `1 < d ≤ 2` | `C` | midpoint | |
| `R` | otherwise | `C` | stay | |
| `C` | `d = 0` | `C` | stay | **terminate** |
| `C` | `d > 0` | `R` | the other robot | |

Every destination is `own + λ (other - own)` with `λ ∈ {0, ±1/(2d), 1/2, 1}`, so it commutes with
every frame of scale 1, and every position, snapshot position and target stays on the line
through the two starting points: the proof is one-dimensional (`L t = u₀ + t • e`, `‖e‖ = 1`).

Non-rigidity: moves of length `≤ 1` are reached exactly (`stopPoint`); the only longer moves are
chases (`C` seen at `d ∈ (1, 2]`), which stop between the robot and its target, at least `1` away.

## 1. Modes (1-D coordinates; robot 0 starts at `0`, robot 1 at `D₀ > 0`)

`D = x₁ - x₀`; outward direction `o₀ = -1`, `o₁ = +1`; the *pending displacement* `r_i` of robot
`i`: `0` if idle, `o_i (y - x_i)` if moving to `y`, `±1/2` / `0` for a held `S`-snapshot at
distance `≤ 1` / `> 2` / band; `F = D + r₀ + r₁` (the distance once the pending moves end).

* **PIn**: colours `S, S`; `D > 1`, `F > 1`, every `r_i ∈ [-1/2, 0]`, snapshots see `S` at `> 2`.
* **PAway**: colours `S, S`; `D > 0`, `F ≤ 2`, every `r_i ∈ [0, 1/2]`, snapshots see `S` at `(0, 1]`.
* **Band**: colours in `{S, R}`; `D, F ∈ (1, 2]`; at most one robot with a non-zero pending move
  (it shows `S`); a robot showing `R` has none; a snapshot that saw `R` was taken at the current
  positions and then nobody has a non-zero pending move.
* At the first `C` *Compute* (from an `R`-snapshot) the positions `q₀, q₁` are recorded (ghost):
  `I = [q₀, q₁]` (length `≤ 2`), `m` its midpoint, `seg i = [q_i, m]`.
* **HH**: each robot is pending to `m` (`R`, at `q_i`, snapshot of `R` at the band positions),
  moving to `m` showing `C` (inside `seg i`), or at `m` showing `C` with a snapshot that sees `R`
  within `1` or `C` inside the other's segment.
* **X(B)** (A = the other): `B` shows `C`, moving to `m` inside `seg B`, or at `m` with a null
  snapshot (`R` within 1) or a halting one (`C` at `m`); `A` shows `R`, inside `I`, targets in
  `I`, snapshot: `S` in band (stale, stay) or `C` inside `seg B`.
* **Y(a)**: `a` terminated at `x ∈ I`, showing `C`; the other robot inside `I` with targets in
  `I`, snapshots with the other inside `I` (not `S`), and a snapshot of `C` at distance `0` only
  at `x`.
* **G(p)**: both at `p`, every pending action keeps them there (absorbing).

Transitions (checked): PIn → PIn/Band, PAway → PAway/Band, Band → Band/HH/X, HH → HH/X/Y/G,
X → X/Y/G, Y → Y/G.  Progress: PIn/PAway by `F` (each *Look* moves `F` by `1/2` towards the
band, bounded); Band: a fresh snapshot turns its robot `R`, then the other's fresh snapshot sees
`R` (→ `C`); HH: each robot reaches `m`, then a stale chase leaves to X or both are gathered;
X: `B` reaches `m`, then `A`'s fresh snapshot sends it to `m` exactly (`|A - m| ≤ 1`); Y: the
other robot's fresh snapshot sends it towards `x` (≥ min(1, d)), two rounds suffice (`d ≤ 2`).

Replay check: `search/plane-async/alg5_modes.py` (exact `Fraction`s, `alg5_terminate.succ`, ghost
band positions): every reachable state of 18 instances (`d₀ ∈ {0, 1/10, …, 13/2}`, 1 progress
event per move; 6 instances with 2) is in a mode and every edge goes to an allowed mode
(≈ 450 000 state visits, 0 failures).

## 2. Lean plan (`Survey/Gathering/FcomAlg5*.lean`)

1. `FcomAlg5.lean`: program, outcome in global coordinates, global states with a terminated
   flag, simulation of admitted event runs, fairness with termination.
2. `FcomAlg5Line.lean`: the line abstraction (`LS`, `lstep`), every state on the line.
3. `FcomAlg5Modes.lean`, `FcomAlg5Reach.lean`: the modes, their steps and exits, `gathers`.
4. `FcomAlg5Solves.lean`: row 40.

## 3. Progress log

* 11 Nov 2026: inventory; modes designed and checked on the replays (§1).
* 11 Nov 2026: Lean layers compile: `FcomAlg5.lean` (program, `compute_eq`, global states with a
  terminated flag, `abs_run`, `gst_succ` for admitted runs, `fair_or_halted`),
  `FcomAlg5Line.lean` (line `Lp u₀ e`, `stop1`, `LS`/`lstep`, `absL_step`), `FcomAlg5Runs.lean`
  (`lstep_cases`, `LInv`, `RunOk`, `lst_succ`, `exit_look/compute/arrive` for robots kept
  non-terminated by the mode).  Next: rule lemmas, modes.
* 11 Nov 2026: `FcomAlg5Rule.lean` (rule case lemmas, `stop1_exact/mem/close`) and
  `FcomAlg5Start.lean` (`rp`, `Fv`, PIn/PAway/Band predicates; step lemmas for PIn and PAway:
  look changes `Fv` by `∓1/2` or enters Band, the other events keep `Fv`) compile.
* 11 Nov 2026: Start phase done in Lean (`FcomAlg5Start.lean`: `pin_step`, `paw_step`,
  `band_step` (Band or the first `Come`), each event lemma).  Refinements found while writing
  the Come phase (all consistent with the replays): `AtmH`/`XB` snapshots of `Ready` see the other
  robot inside `I`; an `AtmH` snapshot of `Come` away from `m` implies the other shows `Come`, and
  at most one robot holds one; X carries `XInv` (if `B` holds a snapshot of `Come` at `m`, every
  terminating snapshot of `A` is at `m`); Y allows a stale band snapshot of `Start`.
* 11 Nov 2026: `FcomAlg5Come.lean` compiles: `g_step`, `y_step`, `x_step`, `hh_step`,
  `band_exit` (every one-step mode lemma of §1 is proved).  Next: `FcomAlg5Reach.lean` (the
  fairness stages of each mode, then `gathers`), `FcomAlg5Solves.lean` (row 40).
* 11 Nov 2026: **done.**  `FcomAlg5Come.lean` (all one-step mode lemmas), `FcomAlg5Reach.lean`
  (`y_reach`, `x_reach`, `hh_reach`, `band_reach`, `pin_reach`, `paw_reach`, `gathers_line`),
  `FcomAlg5Solves.lean` (`event_gathers`, `algorithm_solves`, row 40) compile; no `sorry`;
  axioms `propext, Classical.choice, Quot.sound`.  Tracker row 40 → PROVED.

## 4. Result

| item | Lean |
|---|---|
| program (3 colours, `halt` on `Come` at distance 0) | `FcomAlg5.program`, `program_admissible` |
| global semantics; simulation of admitted runs (terminated robots frozen) | `compute_eq`, `abs_run`, `gst_succ` |
| the line; one-dimensional system | `Lp`, `prj`, `stop1`, `lstep`, `absL_step`, `lst_succ` |
| fairness with termination | `exit_look`, `exit_compute`, `exit_arrive` (`FcomAlg5Runs`) |
| Start phase | `pin_step`, `paw_step`, `band_step`, `pin_reach`, `paw_reach`, `band_reach` |
| Come phase | `band_exit`, `hh_step`, `x_step`, `y_step`, `g_step`, `hh_reach`, `x_reach`, `y_reach` |
| every admitted run gathers | `gathers_line`, `event_gathers` |
| **row 40** | `obligation_Flocchini2016Constant_two_fcom_0_discharged` |
| row 42 from row 41 | `obligation_optimal_colours_two_fcom_of_lb` |
| row 41 non-vacuity witness | `two_fcom_nonvacuousT` |

Remark on the design note (`plane-unit-distance-fix.md`, "every move of Algorithm 5 is shorter
than δ"): not quite — a chase (`Come` seen at `d ∈ (1, 2]`, e.g. the waiting robot chasing the
midpoint-bound one at the start of the Come phase) can be longer than `δ` and stop early.  The
proof handles it: every chase target lies in `I`, stopping points stay in `I`, and in Y two
rounds of chase suffice (`stop1_close`).

What row 42 still needs: only row 41 (no uniform program with ≤ 2 colours solves every instance
of `model_two_fcom`, with termination).  Then
`TeamClass.colourComplexityIsT_of_claim_question (q := 2)` closes it
(`obligation_optimal_colours_two_fcom_of_lb`).
