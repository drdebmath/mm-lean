# FCOM `Keep` and `terminate` in the plane assembler (fix queue, 11 Nov 2026)

Status: **done** (11 Nov 2026).  Three fix-queue items: the plane's FCOM `Keep` / termination
(§§1–7), the weight domain of weighted evacuation (§8), the every-team move lower bounds of
uniform deployment (§9).

Defects (from `proof/plane-unit-distance-fix.md`, "Item 3 progress", and
`verify/survey/gathering.md` rows 40–45):

* (a) an FCOM program of the plane model must rewrite its light at every *Compute*: it cannot
  leave it unchanged.  The 6-colour algorithm of [Masuzawa2026Disorientation] (row 44) uses
  `Keep` (seeing `M` → `(Keep, Stay)`; distance `0` → `(Keep, Stay)`).
* (b) a program of the plane model can never terminate.  Algorithm 5 of [Flocchini2016Constant]
  (row 40, then 42) uses `terminate` (line 20), and fails in our event model without it
  (`search/plane-async/alg5_lasso.py`).

## 1. The sources (sentences recorded)

### [Flocchini2016Constant] (rows 40, 42, 43)

* §2: "each robot carries a persistent memory of constant size, called light; the value of the
  light is called color or state, and it is **set by the robot during each Compute phase**.
  Other than their own light, the robots have no other persistent memory".
* §2, FComm: "the light of a robot is visible only to the other robot; i.e., they can
  communicate with the other robot through their colored light, but **by their next cycle they
  forget even the color of their own light** (since they do not see it)".
* So FComm has **no `Keep`**: every branch of Algorithms 2 and 5 assigns `me.state`.
* **Termination** is not defined in §2; it is an instruction of the pseudocode: Algorithm 1
  line 3 (`if dist = 0 then terminate`), Algorithm 2 line 48 (`me.state ← (Halted);
  terminate`, at `dist = 0`), Algorithm 4 line 3, **Algorithm 5 lines 19–20**
  (`me.state ← Come; terminate`, at `dist = 0`).  In every use the robot sets its light and
  computes no destination.  Proof of Theorem 19: "When s reaches its destination and sees r set
  to Ready and at distance at most δ, it stays still and waits until Rendezvous is solved."
  Rendezvous (§2): "within finite time, they move to the same point and do not move from there".
  Reading: `terminate` = the robot stops for ever (no further cycle), its light (just set)
  stays visible.  Our replays confirm that Algorithm 5 needs this reading
  (`alg5_terminate.py`: no bad cycle; `alg5_lasso.py`: a fair non-gathering cycle without it).

### [Masuzawa2026Disorientation] (row 44)

* §2.1: "Only light values persist between LCM cycles."  "A light update is committed
  atomically at the end of Compute, before the corresponding Move begins."
* §2.1: "In the general FCOM model, a robot may update any subset of its light components; all
  other components retain their current values. **In both FSTA and FCOM, Keep denotes the empty
  update and leaves the entire light unchanged.** All explicit algorithms in this paper use a
  single light component, so Keep is the only partial update they use."
* §2.4.1: "u ∈ Γ∪{Keep} is the light update … If u ∈ Γ, the robot writes u to its own light at
  the end of Compute. If u = Keep, it performs no light update."
* No termination: §2.3 "Rendezvous is achieved if there is some time t such that for any
  t′ ≥ t, p_r(t′) = p_s(t′)"; the word does not occur in the model or the algorithms.

### [Otaka2026TwoState] (rows 41, 45: the lower bound 3)

* §2, Compute: "returns a destination point des_i … and a light l_i ∈ L. **The robot r_i sets
  its own light to the color l_i.**"  FCOM: "The robot can recognize only colors of lights of
  other robots but cannot see its own color of light. Note that a robot can still set its own
  color in each round."
* No `Keep` and no termination in the model; Gathering: "congregate in finite time at a single
  location".

### The survey's variant records

`two-fcom` and `two-fcom-rigid` (`problems/pattern-formation/gathering.json`) say nothing
about `Keep` or termination.  Neither is part of the standard model of all three sources, so
they are **routed per variant** (below), not enabled for FCOM generally.

## 2. Design (assembler)

* `PlaneAlgo` / `PlaneProgram`: two new outputs of *Compute*, with defaults that keep every
  existing program unchanged: `keep : view → Bool := fun _ => false` (leave the light as it is)
  and `halt : view → Bool := fun _ => false` (terminate).
* `PlaneAxes`: two routed flags `keepLight := false`, `terminate := false`; the model reads the
  program's `keep` / `halt` only when the flag is on, and only in the **event runs** (ASYNC).
  The round runs (SSYNC, FSYNC, the atomic reading of ASYNC) ignore them.
* Keep: the event model's *Compute* writes `paths.write snap old new` (`Paths.write`, default
  `new`); the plane's paths write `old` when `keepLight ∧ keep (view)`.
* Terminate: an admission constraint on event runs, like crashes: a robot whose *Compute* is
  terminating (`terminate ∧ halt (view)`) has no event afterwards (no move: its position and
  its newly written light stay visible for ever); fairness concerns the robots that never
  terminate; epochs exempt a robot once it has terminated.  The goal is unchanged.

## 3. Routing

Reviewed table `PLANE_PROGRAM_ROUTING` in `scripts/generate_models.py` (with the sentences; the
generator asserts `memory = fcom`, `scheduler = async` for a routed variant):

| variant | keep | terminate | source sentence |
|---|---|---|---|
| `two-fcom` | no | **yes** | [Flocchini2016Constant] Algorithm 5 lines 18–20, "if dist = 0 then me.state ← Come; terminate"; Thm 19 proof "it stays still and waits until Rendezvous is solved" |
| `two-fcom-rigid` | **yes** | no | [Masuzawa2026Disorientation] §2.1 "In both FSTA and FCOM, Keep denotes the empty update and leaves the entire light unchanged"; §2.4.1 "If u = Keep, it performs no light update" |

Not routed: `Keep` for `two-fcom` (its sources always write the light); termination for
`two-fcom-rigid` (Algorithm 2's line 48 is not needed — `alg2_bounded.py` — and Masuzawa and
Otaka have none); the SSYNC / sequential FCOM variants (rows 36–39, 63–65, 69–71: no source of
theirs uses either).  Only `Survey/Gathering/Models.lean` changed (two lines and two docstrings).

## 4. Model changes (Lean)

* `Assemble/PlaneEventModel.lean`: `Paths.write : Snap → Light → Light → Light` (default: the
  computed light), `Paths.Plain`; the *Compute* event writes `paths.write snap old new`.  The
  round bridge is restated for `WExecution` (round executions whose step `stepW` writes the
  same light); the old `Execution` lemmas (`roundRun_state`, `_fair`, `_looks`, `_completes`,
  `_seen`, `_holdsFrom`, `round_solves_of_event(_ok)`, `not_solves_of_round`) take
  `hP : paths.Plain` (`stepW_plain`, `Execution.toW`, `WExecution.toExec`).
* `Assemble/Plane.lean`: `PlaneAlgo.keep`, `PlaneAlgo.halt`, `PlaneProgram.keep`, `.halt`
  (defaults `false`; copied by `at`, `ofAlgo`, `PlaneUniformProgram.run`/`ofProgram`);
  `PlaneAxes.keepLight`, `PlaneAxes.terminate` (defaults `false`); `planePaths.write` keeps the
  old light iff `keepLight && keep (view)`; `PlaneEventRun.HaltsAt` / `Halts`;
  `PlaneEventAdmitted` = start, frames, crash budget, **fairness of the correct robots that
  never terminate**, and **no event of a robot after its terminating *Compute*** (it does not
  move; its new light stays visible); `PlaneEventRun.EpochOn/EpochsOn` exempt a robot once it
  has terminated (used by `PlaneEventTimeBound` and `PlaneArbitraryLights.EventTimeBound`;
  `epochsOn_iff`: without termination they are `ERun.EpochsOn`); `PlaneAlgo.NoKeep`, `NoHalt`,
  `planePaths_plain`, `PlaneEventRun.not_halts`; `PlaneEventAdmitted.wrun`,
  `PlaneEventSolves.holds_wround`, `assemble_solves_holds_wround`; `assemble_solves_holds_round`
  takes `keepLight = false`, `terminate = false` as auto-parameters (`rfl` on generated axes).
* FSTA / LUMI / oblivious programs: unchanged (the fields are read only when routed, and only
  FCOM variants are routed; LUMI and FSTA programs see their own light anyway).  Round runs
  (SSYNC, FSYNC, sequential, `atomic`) ignore both fields.
* Defaults: every existing program never keeps or terminates; every existing proof builds (the
  changed consumers: `PlaneAsync`, `PlaneArbitraryLights.solves_of_event_runs`, `HeribanTwoLights*`,
  `LightsAsync*`, `TwoFcomAsyncSolves` (anonymous constructors), `CompassTwo`,
  `Scattering/Proofs` (`no_solver` and its shapes take `keepLight = false ∧ terminate = false`),
  `TwoRobotNormalised` (`axes_two_fcom(_rigid)_eq`), `TwoRobotMirror`).

## 5. The lower bounds 41 and 45

* **Row 45 (`two-fcom-rigid`, Keep): re-proved, status kept** (PROVED (NON-VACUITY PENDING)).
  `TwoRobotMirror` now runs its adversary on round executions that write the plane's light
  (`stepU` = `stepW` with `planePaths`; `ColU`: the colour left is the old one when the program
  keeps).  The certificate run keeps the two colours equal (equal views ⇒ equal keep decisions
  and equal outputs); the adaptive run reads destinations only.  `axesU` takes `kl`, `tm`;
  `not_solves_of_exec`, `mirror_not_solves`, `fcom_questionU`, `fsta_questionU` take
  `sch = .ssync → kl = false` and `tm = false`.  Axioms: `propext`, `Classical.choice`,
  `Quot.sound`.
* **Row 41 (`two-fcom`, termination): rebooked PROVED (NON-VACUITY PENDING) → STATED ONLY.**
  Every round execution activates a terminated robot, so it is not an admitted event run of a
  terminating program, and the argument does not extend: **with termination, two colours
  suffice against every SSYNC adversary** (rigid moves, FCOM, start both `A`; so Otaka's
  Theorem 1, whose model has no termination, does not carry over) — **corrected 11 Nov 2026
  (§13): wrong for the model.**  The program below terminates *in the cycle in which it moves*
  ("move to the other robot and terminate"); a terminating *Compute* of the model does not move
  (as in every use of `terminate` in [Flocchini2016Constant]), so it is not a program of the
  model, and with the model's termination the round adversary defeats every two-colour
  colour-only program (§13).  The original text:
  `A` seen at `d > 0` → write `B`, move to the midpoint; `B` seen at `d > 0` → write `B`, move to
  the other robot and terminate; `d = 0` → stay.  From `(A, A)`: both active → they meet at the
  midpoint; one active → `(B, A)` at `d/2`.  From `(B, A)` (robot 0 shows `B`): robot 1 alone
  reaches robot 0 and stops (met); robot 0 alone → `(B, A)` again at half the distance (finitely
  often, by fairness); both → robot 1 stops at robot 0's old point with `B`, robot 0 at the
  midpoint shows `B`, and robot 0 next goes to the stopped robot (met).  `(B, B)` with both
  robots running never occurs.  In ASYNC this program fails (stale snapshots give `(B, B)` with
  both running, then a simultaneous swap-and-terminate), so row 41 may well hold, but it needs a
  genuinely asynchronous adversary for programs that terminate: **open here**.
  `TwoRobotMirror.obligation_lb_Otaka2026TwoState_two_fcom_0_noTerminate` keeps the bound in the
  variant read without termination (Otaka's own model); the old `…_discharged` is removed.

## 6. What is now possible (not done here)

* Row 40: Algorithm 5 of [Flocchini2016Constant] is a program of the generated model (`halt` at
  `Come` seen at distance 0); `alg5_terminate.py` found no bad event run.  The event-level port
  is the remaining work (large).
* Row 42: needs row 40 and row 41 (the latter now open, §5).
* Row 44: NS-FCOM-6-color is a program of the generated model (`keep` on seeing `M` and at
  distance 0); `ns_fcom6_replay.py` found no bad event run.  Port remaining (large; the moving
  guard lemma is the reusable piece).  Row 45's non-vacuity then follows.
* Row 43: via row 44 (6 ≤ 12), or Algorithm 2 (no `Keep`, no termination needed).

## 7. Status changes

| row | before | after |
|---|---|---|
| 40, 42, 43, 44 | STATED ONLY | STATED ONLY (gates lifted for 40, 44) |
| 41 | PROVED (NON-VACUITY PENDING) | **STATED ONLY** (termination routed; §5) |
| 45 | PROVED (NON-VACUITY PENDING) | PROVED (NON-VACUITY PENDING), re-proved with Keep |
| every other booked plane row | — | unchanged (full build) |

## 8. Fix-queue item 2: the weight domain of weighted evacuation

Rows 29, 97, 98, 99, 110 were false as generated (`proof/evacuation-restored-rows.md`): the
Search assembler's `WellFormed` did not restrict `weight`.  The sources' domain:
[Georgiou2023WeightedLine] "the weighted average (1 for the light searcher and w ≥ 1 for the
heavy …)", "for every w ≥ 1"; [Georgiou2025WeightedDisk] §1.2 "parameterized by w ∈ [0, 1]",
cost `g_w(x, y) = w x + y`, i.e. a ratio `1/w ≥ 1` between the weights ("the critical ratio of
the two weights 1/0.0456911 ≈ 21.8861"), and its Theorem 2's term `1/(w+1)·cos(3π/14)` is the
survey's `W/(W+1)·cos(3π/14)` with `W = 1/w`.  So both read `1 ≤ weight` in the model's
convention.  `Assemble/Search.lean`: `WeightOk axes w := axes.goal = .weighted → 1 ≤ w.weight`,
the last conjunct of `WellFormed` (`WellFormed.speedProfile`, `.weightOk`, `weightOk_of_one`,
`weightOk_of_ne`).  No Models file changed.  Consumers fixed: `LinearSearch/Proofs`,
`EvacuationLineNative/WirelessLower`, `EvacuationRows/{Polygons, Priority, TwoExits, DiskLower,
DiskFaultLower, DiskPairLower, DiskF2FLower}` (DiskLower: `wf_weighted_two`,
`weighted_admissible`).  `scratch/restored-refute110.lean` no longer type-checks (its instance
has weight `-101/100`).  Rows stay STATED ONLY (no longer false as generated); every booked
evacuation row builds; the new `EvacuationRows` modules not imported by `MobilityMatters.lean`
(`Broadcast`, `DiskByzantineF2F`, `DiskCrashF2F`, `DiskFaultLower`, `DiskPairLower`,
`DiskSpread`) built with `lake build +…`.  Tracker: `verify/survey/evacuation-tracker.md`.

## 9. Fix-queue item 3: every-team move lower bounds (uniform deployment rows 5, 7, 16, 18)

`NeedsOmegaTimeEveryTeam` moved verbatim to `Formalization/TeamFromInstance.lean`;
`scripts/formalize.py`: reviewed table `EVERY_TEAM_MOVES` (exactly the four obligations, with an
exact-input check and a used-entries check) emitting
`∀ r : ℕ, NeedsOmegaTimeEveryTeam M.onMoves (fun w => M.team w * M.size w) (fun w => M.size w ≤ r * (M.size w - M.team w))`
for rows 5, 16 and `(ClaimT M.onMoves …) ∧` that for rows 7, 18.  `Claims.lean` regenerated:
the diff is exactly those four statements (plus four comment lines each).  `MovesLower.lean`:
rows bound to `static_ring_moves_lower_everyTeam`, `dynamic_ring_almost_moves_lower_everyTeam`,
`…_knows_n_moves_lower_everyTeam` (definitional match of `ratioClass r`); the weak forms kept as
`static_ring_moves_lower_weak`, `dynamic_ring_almost_moves_lower_weak`.  Rows rebooked PROVED
(WEAKENED) → PROVED; counts: 16 PROVED, 2 VACUOUS, 2 STATED ONLY.

## 10. Checks (11 Nov 2026, end of session)

* `LEAN_NUM_THREADS=3 lake build MobilityMatters`: "Build completed successfully (9879 jobs)",
  exit 0 (after all three items; no build left running).
* `lake build +MobilityMatters.Survey.EvacuationRows.{Broadcast, DiskByzantineF2F, DiskCrashF2F,
  DiskFaultLower, DiskPairLower, DiskSpread}` (not imported by `MobilityMatters.lean`):
  "Build completed successfully (9055 jobs)", exit 0.
* `lake env lean scripts/audit_axioms.lean`: 50777 theorems, non-standard axioms 0 (no
  `sorry`, no `native_decide`).  Row theorems touched: axioms `propext`, `Classical.choice`,
  `Quot.sound`.
* `scripts/generate_models.py --check`: "every generated file is up to date" (the regeneration
  changed only `Survey/Gathering/Models.lean`: `two-fcom` `terminate := true`,
  `two-fcom-rigid` `keepLight := true`, and their docstrings).
* `scripts/formalize.py --out …`: after items 1 and 2 the dry run was **identical** to the
  installed `Claims.lean`; item 3 installed exactly four changed statements (rows 5, 7, 16, 18
  of uniform deployment).  At the end of the session the dry run differs from the installed
  file **only** by upstream survey-data drift (the data in `MobilityMatters/data` changed
  during the session: a new family `segment-search` ([Kranakis2026Segment]),
  `obligation_Bastide2025Improved_temporal_offline_4`, `obligation_Xin2026Faster_finite_2`,
  `open_finite_treasure_hunt_2`, reworded docstrings of `temporal-offline`); not installed here
  (outside this lane's items).  The four every-team statements are the same in both.
* `site/build_progress.py` then `python -m unittest test_progress_snapshot`: 34 tests OK.
* `scripts/test_formalize_sector.py`, `test_linked_source_drift.py`, `test_formalize_bounds.py`:
  OK.

## 12. Session 2 (11 Nov 2026), item 1: the target on the star leaked into the shape

`proof/linear-search-rows.md`, "Ray lower bound (shape)": `SameShape` and
`SameShapeUpToFaults` (`Assemble/Search.lean`) contained `ray` and `radius`, which on the star
*are* the target (`DomainOk .rays`: `hidden = rayPoint rays ray radius`), so a strategy could
read them, walk straight to the target and claim ratio `1`;
`obligation_lb_BaezaYates1993Searching_rays_0` and `obligation_optimal_time_rays` were false
as generated.  Fix: both predicates drop `ray` and `radius` (they keep `rays`).

Check of the other families of the Search assembler for the same leak (the shape is what the
strategy may read before news): the hidden point itself is never in the shape; the exits only
through their number (`exits.card`); line (side and distance of the target): only in
`hidden`; disk, triangle, square and their boundaries (exit position): only in `hidden` and
`exits`; the exit separation `sep`, the weight, the speeds, the fence and its length are
known to the robots in their sources.  Moving-target search has its own assembler and
`SameKnown` (team, rays, and `d`, `u` only when the variant tells them; not the ray, not the
direction unless known): no leak.  One fidelity note, not a lower-bound leak: in
`chauffeuring` the crashed robot's position (`crashed`) is part of the shape, while in
[Pattanayak2019Chauffeuring] the crash happens during the run ("If a robot crashes and then it
fails to send a message, which determines the position of the crashed robot"); the family has
upper-bound rows only, none proved; recorded, not changed.

Consumers: `Assemble/Search.lean` (`ShapeFor.speeds`, `Admissible.crash_of_none`),
`Survey/EvacuationRows/TwoExits.lean` (`pairInst_sameShape`); comment of
`Survey/LinearSearch/Rays.lean`.  Every tracked module that mentions the shape predicates or
imports the Search assembler builds (58 modules, `lake build +…`, exit 0; the untracked
`Survey/Patrolling/Circle.lean` of the patrolling lane was left out, its errors are its own).
Every booked Search row keeps its status (row 4's spiral never read the target).  The two
rows: no longer false as generated, still STATED ONLY (no theorem proves the `m`-ray lower
bound).  Tracker: `verify/survey/linear-search.md`.

## 13. Session 2, item 2: row 41 — two colours against terminating FCOM programs

**Correction.**  §5's two-colour SSYNC "solver" terminates in the same cycle as its move to
the other robot.  The model's termination (`PlaneEventAdmitted`, as every `terminate` of
[Flocchini2016Constant]) happens at a *Compute* and does **not** move.  With that reading the
program must reach the other robot in one cycle and terminate in a later one, and then the
SSYNC adversary wins: from `(B, A)` both act, the arriving robot is not yet terminated, and
`(B, B)` with both robots running leads to swaps for ever.

**Replays** (`search/plane-async/`, exact `Fraction`s, our event semantics with termination
as in the model; the adversary acts only from configurations with both robots idle, by
*macro moves*: BOTH (an SSYNC round), SOLO i, X(i, s) — both commit, `i` arrives and re-acts
while `j` is seen at the fraction `s` of its move — and Y(i) — `i` acts twice while `j` holds a
stale snapshot; the adversary wins on a fair cycle or a dead end with both robots terminated
apart):
* `two_colour_terminate_macro.py`: all 1296 colour-only programs (new colour, `λ` in
  `{-1, -1/2, 0, 1/4, 1/2, 3/4, 1, 3/2, 2}`, terminate?, for each seen colour) are defeated,
  **by the SSYNC moves alone** (BOTH, SOLO) as well; 0.05 s.
* `two_colour_terminate_bands.py`: programs that read the distance in four bands (unit and
  `δ = 1` known), 2 × 300 random programs, starts `1/3, 3/4, 3/2, 3`: 575 defeated, 25 without
  verdict (macro graph above the cap of 3000 configurations: distances that keep changing),
  **none surviving**; with the SSYNC moves alone: 287 defeated, 13 without verdict, none
  surviving.  CPU ≈ 1.5 min in all.
* `two_colour_terminate.py` (full event-level state graph) does not terminate in reasonable
  time (stale snapshots create unboundedly many ratios); not used.

So no two-colour terminating solver was found, and the evidence points to the lower bound
holding — already with round runs that never activate a terminated robot.

**Adversary design** (mirror frames of scale 1, as `TwoRobotMirror`; rounds over the robots
that have not terminated; a terminating action counts as "stay"):
1. *Certificate* at `d` (every colour seen by both robots at `d` makes a robot stay, terminate
   or go to the other's point): the FSYNC run from two robots of the initial colour at
   distance `d` keeps equal colours; they stay, swap, or terminate **together** (apart). Never
   gathered. (As in Lean, `cert_run`; termination only adds the "both stop" ending.)
2. *No certificate at any distance*: the adaptive run of `TwoRobotMirror` (both robots unless
   they would meet, else one), with two changes: (a) never activate a terminated robot;
   (b) if both robots' views are terminating, activate both (both stop apart, win).
3. *The crux* — a **commit**: robot `p`'s view is terminating, robot `q`'s is not.  Since the
   view is the other robot's colour and there are two colours, the colours differ, and by
   "no certificate at `r`" `q`'s action is a genuine move (neither stay nor to the other).  The
   adversary chooses between activating `q` alone (a genuine move, safe, changes `p`'s view)
   and activating both (`p` stops with its new colour `h`, `q` moves).  After a stop the
   remaining robot is a one-dimensional system: it sees `h` for ever, its distances follow
   `r ↦ g_h(r)`, and it gathers iff some `g_h`-orbit point is a "go to the other" view.  The
   claim to prove: one of the two choices always leads to an orbit that never hits a
   go-to-other view, or back to a configuration where both robots still run.  The replays
   find such a choice in every case examined; a proof for every distance-reading program is
   **open** (it is the missing lemma of a Lean port: `TwoRobotMirror` plus the commit lemma).

Row 41 stays **STATED ONLY**; nothing is booked.  The routing of termination in `two-fcom`
stands: the evidence is that the row is true in the routed model, not false.

## 11. Progress log

* 11 Nov 2026: inventory, sources read, design fixed; model, routing, rebinding (§§2–7);
  evacuation weight domain (§8); every-team move bounds (§9).
* 11 Nov 2026 (session 2): the star's target removed from the Search shape (§12); row 41
  replays, correction of §5 and adversary design (§13); tracker rows for the three
  pattern-formation open questions (rows 27–29) and the four oblivious-exploration
  placeholders booked VACUOUS (`verify/survey/pattern-formation.md`,
  `verify/survey/oblivious-exploration.md`; `scratch/placeholder-audit/audit.py` now finds all
  255 placeholders booked VACUOUS).
* Session 2 checks: `LEAN_NUM_THREADS=3 lake build MobilityMatters` "Build completed
  successfully (9885 jobs)", exit 0; the 58 tracked Search consumers (`lake build +…`) exit 0;
  audit 51086 theorems, non-standard axioms 0; `generate_models.py --check` up to date;
  `formalize.py` dry run equal to the installed `Claims.lean` except the upstream survey-data
  drift of §10 (not installed); site progress + snapshot test 34 OK; the three script tests
  OK.
