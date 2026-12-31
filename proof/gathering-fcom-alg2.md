# Gathering row 43 (`two-fcom-rigid`, ≤ 12 colours) at the event level; non-vacuity of row 45

Status: **done (11 Nov 2026)** — row 43 PROVED, row 45 PROVED (non-vacuity discharged); see §5.

## 0. Choice of algorithm (11 Nov 2026)

The brief named Algorithm 2 of [Flocchini2016Constant] (12 colours) because, before the fix
queue `proof/plane-fcom-keep-terminate.md`, an FCOM program could not `Keep`.  The generated
model of `two-fcom-rigid` now routes `Keep` (`axes_two_fcom_rigid.keepLight = true`,
`PlaneAlgo.keep`, `planePaths.write`).  So **NS-FCOM-6-color of [Masuzawa2026Disorientation]
(Theorem 10, VD+FUD, rigid, full ASYNC, 6 colours)** is a program of the model as generated, and
6 ≤ 12 discharges row 43 exactly (`ClaimT … (Bound.atMost 12)`); the same theorem with the bound
6 is row 44 (reported to the main session, not booked here: the brief books rows 43 and 45 only).

Why this algorithm: its correctness argument is **finite**.  Before the first guarded move no
robot moves (every rule then is *Stay*), so the distance is the initial `D`; the first guarded
move is one of three geometric pairs (O/S, H/H, H/S), each finished in a bounded number of cycles.
Algorithm 2 has an unbounded approach loop (repeated stale halvings), which needs a well-founded
measure across asynchronous halvings: much larger.  The replays agree
(`search/plane-async/ns_fcom6_replay.py`: 800 instances, progress events, 0 bad runs).

## 1. The program (colours `Fin 6`: `I = 0`, `C j = j + 1` for `j : ZMod 3`, `M = 4`, `N = 5`)

Robot `x` sees the other robot at local distance `d` (= its own fixed scale `σ_x` times the
global distance `D`) with colour `c`; `κ(d) = ⌊log₂ d⌋ mod 3` (`Int.log 2`, cast to `ZMod 3`).

| seen | condition | light | destination |
|---|---|---|---|
| any | `d = 0` | Keep | Stay |
| `I` | | `C κ(d)` | Stay |
| `C j` | `κ(d) - j = 0` | `M` | Midpoint |
| `C j` | `κ(d) - j = 1` | `M` | Other |
| `C j` | `κ(d) - j = 2` | `N` | Stay |
| `M` | | Keep | Stay |
| `N` | | `M` | Other |

Initial light `I` (the model's `initLight`).  `κ(d/2) = κ(d) - 1` for `d > 0`.

## 2. The invariant (global states `pos, col, ph`; `ph ∈ {idle, looked σ cf, moving y}`)

Fixed for the run: `u = start positions`, `D = dist u₀ u₁ > 0` (else gathered at once),
`σ_i` the fixed scale of robot `i`, `κ_i = κ(σ_i D)`, `Δ_i = κ_i - κ_{o(i)}` (so `Δ₀ + Δ₁ = 0`),
`m = midpoint u₀ u₁`.  `GInv`: a snapshot of robot `i` records its own current position and
colour, and the scale `σ_i`.  `Null i cf`: the destination of the outcome is the own position.
`Quiet i g`: a *Look* of `i` in `g` gives a null outcome.

* **G(p)** (absorbing): both at `p`; every looked snapshot null; every moving target `p`.
* **Pre** (no robot has moved): `pos = u`; `col i ∈ Allowed i = {I, C κ_i} ∪ {N | Δ_i = 2}`;
  `ph i` idle, moving `u i`, or looked at `u` with the other's colour in `Allowed (o i)`;
  a looked snapshot that saw a non-`I` colour ⇒ the other's current colour is not `I`.
  Steps: stays in Pre, or a *Compute* of `i` with a non-null outcome (first `M`) enters:
  - `Δ_i = 1` (saw `C κ_o`) or saw `N` (then `Δ_o = 2`, `Δ_i = 1`): **Chase(i, u o)**;
  - `Δ_i = 0` (saw `C κ_o`): the other is `C κ_o`; its snapshot saw `I` (→ **HS(i)**) or
    `C κ_i` (→ **HH**), or it holds none (→ **HS(i)**).
* **Chase(a, y)**: `b = o a` at `y`, `ph b` idle / null looked / moving `y`, `Quiet b`;
  `a` looked with outcome `(M, y)` (at its position, colour unchanged) or moving `y` with
  colour `M`.  Arrival of `a` → **G(y)**.
* **HH** (`κ₀ = κ₁`): each robot pending (looked, outcome `(M, m)`, at `u i`, colour `C κ_i`),
  or moving `m` with `M`, or at `m` with null phases.  Both at `m` → **G(m)**.
* **HS(r)** (`Δ_r = 0`, `s = o r`): `s` at `u s`, colour `C κ_s`, its snapshot (if any) null and
  keeping `C κ_s`; `r` moving `m` with `M`, or at `m`, colour `M` or `N`, every snapshot null.
  A *Look* of `s` that sees `N` → **Chase(s, m)**.

Fairness: Pre ends (pick `i` with `Δ_i ≠ 2`; after the other's first *Compute* its colour is
not `I`; the next fresh *Look* and *Compute* of `i` is non-null); Chase/HH/HS end by the next
transitions of the designated robot (`exit`, `exit_phase` as in `HeribanTwoLightsAsyncRigid`).

## 3. Lemma list (Lean, `Survey/Gathering/FcomSixAsync*.lean`)

1. `kap_half`: `κ(x/2) = κ(x) - 1` for `x > 0` (`Int.log`).
2. Views: `otherSeen_actual`, local distance `= scale * dist`, `native` outcome in global terms.
3. `abs_run`: the event model is simulated by `gstep σ`.
4. `GInv` preserved; `exit`, `exit_phase`.
5. Modes and their step lemmas: `G`, `Chase`, `HH`, `HS`, `Pre`; reach lemmas.
6. `gathers`: every admitted fair run gathers; row theorems; non-vacuity of row 45.

## 4. Progress log

* 11 Nov 2026: inventory; algorithm chosen (§0); design and lemma list written.
* 11 Nov 2026: invariant checked on the exact replays (`search/plane-async/ns6_invariant.py`:
  every reachable state of 150 instances — 6 distances × 5 × 5 units — with ≤ 1 and ≤ 2 progress
  events per move, 30 658 and 49 364 states, is in Pre ∪ Chase ∪ HH ∪ HS ∪ G; a broken variant
  (seeing `M` → `N`) leaves the modes at once).
* 11 Nov 2026: `Survey/Gathering/FcomSixAsync.lean` compiles: the program (`program`,
  `program_admissible`), `kap_half`, `compute_eq` (outcome in global coordinates), `GS`/`gstep`,
  `abs_run` (the event model is simulated by `gstep`).
* 11 Nov 2026: `Survey/Gathering/FcomSixAsyncModes.lean` compiles: rule case lemmas
  (`gout_C`, …), `GInv`, fairness tools (`fair_look`, `fair_compute`, `exit`, `exit_look`,
  `exit_compute`, `exit_phase`), `AtNull`, `Quiet`, `G` (absorbing), `Chase` (`chase_step`,
  `chase_reach`).  Next: `FcomSixAsyncReach.lean` (HH, HS, Pre, `gathers`).
* 11 Nov 2026: `Survey/Gathering/FcomSixAsyncReach.lean` compiles, no `sorry`: `hh_step`,
  `hh_reach`, `hs_step`, `hs_look_N`, `hs_reach`, `pre_compute`, `pre_step`, `pre_reach`
  (stages: the other robot computes → robot `i` with `dl i ≠ 2` looks → it computes),
  `reach_G`, **`gathers`** (every fair event run from the designated start, fixed units,
  gathers).  Next: `FcomSixAsyncSolves.lean` (model, rows 43/45).

## 5. Result (11 Nov 2026)

| item | Lean | file |
|---|---|---|
| the program (6 colours, initial `I`, `Keep` on distance 0 / seen `M`) | `FcomSixAsync.program`, `program_admissible` | `FcomSixAsync.lean` |
| outcome in global coordinates; simulation of the event model | `compute_eq`, `abs_run`, `gst_succ` | `FcomSixAsync.lean` |
| `κ(x/2) = κ(x) - 1` | `kap_half` | `FcomSixAsync.lean` |
| fairness tools, `G`, `Chase` | `fair_look`, `fair_compute`, `exit_*`, `g_forever`, `chase_step`, `chase_reach` | `FcomSixAsyncModes.lean` |
| HH, HS, Pre and their exits | `hh_step`, `hh_reach`, `hs_step`, `hs_reach`, `pre_compute`, `pre_step`, `pre_reach` | `FcomSixAsyncReach.lean` |
| every fair event run from the designated start gathers | `FcomSixAsync.gathers` | `FcomSixAsyncReach.lean` |
| the model: every admitted event run meets the goal | `event_gathers`, `algorithm_solves` | `FcomSixAsyncSolves.lean` |
| **row 43** (≤ 12 colours) | `obligation_Flocchini2016Constant_two_fcom_rigid_0_discharged` | `FcomSixAsyncSolves.lean` |
| row 44 statement (≤ 6), **not booked** (brief: rows 43, 45 only) | `obligation_Masuzawa2026Disorientation_two_fcom_rigid_1_discharged` | `FcomSixAsyncSolves.lean` |
| **row 45** non-vacuity | `two_fcom_rigid_nonvacuousT`, `row45_with_nonvacuity` | `FcomSixAsyncSolves.lean` |

All in namespace `MobilityMatters.Survey.Gathering.FcomSixAsync`.  `#print axioms` on the row
theorems and on `gathers`: `propext, Classical.choice, Quot.sound`.  No `sorry`, no
`native_decide`.

Build: `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.Gathering.FcomSixAsyncSolves`
(builds the three others), exit 0, against the assembler of commit de66277e (Keep/terminate).

Imports to add to `MobilityMatters.lean`: `MobilityMatters.Survey.Gathering.FcomSixAsync`,
`…FcomSixAsyncModes`, `…FcomSixAsyncReach`, `…FcomSixAsyncSolves`.

What the proof uses of the model: the event semantics of `axes_two_fcom_rigid` (`EventAsync`),
rigid targets (`planeMove .rigid`), the fixed unit (`PlaneUnit.Holds .fixed` → `RunOk s`),
`keepLight = true` (`planePaths.write`), no crashes (budget 0), no termination (`terminate`
off).  It does not constrain rotations or reflections, nor the progress events.

Caveats: the row is met by Masuzawa's algorithm, not by [Flocchini2016Constant] Algorithm 2 (the
row's own source); the claim proved is the generated one (at most 12 colours), which the six
colours meet.  Algorithm 2 itself is not ported.  If the assembler's `Keep` routing for
`two-fcom-rigid` were removed, row 43 would need Algorithm 2 again (it never keeps its light).
