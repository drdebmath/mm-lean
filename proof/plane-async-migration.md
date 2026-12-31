# Plane ASYNC migration to event runs (11 Nov 2026)

User decision (11 Nov 2026): migrate the plane assembler's ASYNC runs to the event model of
`Assemble/PlaneAsync.lean`, clean start (every robot idle at time 0). FSYNC/SSYNC untouched.
Generator and obligation names unchanged.

## Design (being implemented)
- New base module `Assemble/PlaneEventModel.lean`: the generic event model (moved out of
  `PlaneAsync.lean` so that `Assemble/Plane.lean` can import it).
- `Assemble/Plane.lean`: `assembleWith (atomic : Bool)`; `assemble := assembleWith false`.
  Fields `goal`, `Solves`, `time`, `timeBounded` branch on `axes.scheduler = .async ∧ ¬atomic`:
  event runs (`PlaneEventRun`, crash data, fairness of the correct robots, frames per event,
  goal read at every event time, epochs = every correct robot looks and completes) versus the old
  round runs. For non-async axes the fields reduce definitionally to the old ones.
  `atomic = true` keeps the old atomic-round reading of ASYNC: the `_ssync` theorems live there.
- Transfer lemma: an admitted fair round run of an async fault-free model embeds (`roundRun`)
  into an admitted event run; for subsample-closed goals (gathering, scattering) the event goal
  gives the round goal, so round counter-executions refute event-level `Solves`.

## Status
- [x] PlaneEventModel.lean split (+ Ev.robot, EpochOn/EpochsOn, StayInv, ERun.pos_const)
- [x] assembler branch: PlaneAxes.atomicAsync (default false), PlaneAxes.EventAsync, PlaneAxes.atomic,
      PlaneEventRun/Crash/Admitted, PlaneGoal.holdsEv/holdsEvFrom, PlaneEventSolves/Meets/TimeBound,
      planeEventTime; assemble fields branch; PlaneArbitraryLights.assembleT branches;
      solves_ofAlgo / PlaneArbitraryLights.solves_of_runs get `hev : ¬ EventAsync := by decide`;
      transfer: PlaneGoal.holds_subsample, PlaneEventAdmitted.roundRun, PlaneEventSolves.holds_round,
      assemble_solves_holds_round; idle: idlePlaneAlgo_stay, idle_event_pos.
- [x] fixed generic lemmas: TwoRobotNormalised/SelfStabTeamTwo not_solves_of_wins (async via event),
      LightsAsyncOneColour, PF Scope (randomized home run, idle_two_solves), MV idle_two_solves_faultFree,
      Scattering no_solver/idle_solves_injective, UCF idle (solves + event time bound).
- [x] PF row 21 -> `_ssync` (atomic axes); compass_multiset_claim_team2 -> `_ssync`.
- [x] gathering 31-35 event-level (`HeribanTwoLights.event_gathers`, `algorithm_solves`,
      `algorithmU_solves` via `PlaneArbitraryLights.solves_of_event_runs` and `gathersN`);
      40,43,44 `_ssync`; 42 not restated; 41,45 lower bounds kept, non-vacuity theorems removed;
      60,61 `_ssync`; 62 lower bound kept, `lights_async_small_admitted`; 88,89 `_ssync`;
      Gathering/Proofs `limited_compass_disconnected_question` (event transfer) and
      `limited_compass_disconnected_goal_met` (idle, event case).
- [x] trackers (gathering, PF, MV, UCF, scattering): dated row changes + 11 Nov note.
- [x] site: build_progress.py no longer forces plane ASYNC rows to restricted; test inverted
      (`test_no_plane_row_carries_ssync_semantics`).
- [x] full build `LEAN_NUM_THREADS=3 lake build MobilityMatters`: exit 0 (9842 jobs); audit_axioms: exit 0, 0 non-standard axioms; build_progress.py ok; snapshot unittest 34 OK; test_formalize_sector, test_linked_source_drift, test_formalize_bounds OK.
- [x] rebinding rows
- [x] trackers, site
- [x] full build and tests (see below)


## Row changes (11 Nov 2026)

| family | row | obligation | old | new | reason |
|---|---|---|---|---|---|
| gathering | 31 | `obligation_Das2016Lights_two_lights_0` | PROVED (SSYNC SEMANTICS) | PROVED | colour weakening of 33, event-level |
| gathering | 32 | `obligation_Viglietta2013Rendezvous_two_lights_1` | PROVED (SSYNC SEMANTICS) | PROVED | as 31 |
| gathering | 33 | `obligation_Heriban2018Optimally_two_lights_2` | PROVED (SSYNC SEMANTICS) | PROVED | `gathersN` (event runs, non-rigid, any colours) |
| gathering | 34 | `obligation_lb_Viglietta2013Rendezvous_two_lights_0` | PROVED (SSYNC SEMANTICS) | PROVED | round counter-execution is an event run; witness 33 event-level |
| gathering | 35 | `obligation_optimal_colours_two_lights` | PROVED (SSYNC SEMANTICS) | PROVED | 33 + 34 |
| gathering | 40 | `obligation_Flocchini2016Constant_two_fcom_0` | PROVED (SSYNC SEMANTICS) | STATED ONLY | round proof; `_ssync` kept; δ-known note |
| gathering | 41 | `obligation_lb_Otaka2026TwoState_two_fcom_0` | PROVED (SSYNC SEMANTICS) | PROVED (NON-VACUITY PENDING) | impossibility transfers; witness was round solver |
| gathering | 42 | `obligation_optimal_colours_two_fcom` | PROVED (SSYNC SEMANTICS) | STATED ONLY | combined 40 and 41 |
| gathering | 43 | `obligation_Flocchini2016Constant_two_fcom_rigid_0` | PROVED (SSYNC SEMANTICS) | STATED ONLY | round proof; `_ssync` kept |
| gathering | 44 | `obligation_Masuzawa2026Disorientation_two_fcom_rigid_1` | PROVED (SSYNC SEMANTICS) | STATED ONLY | round proof; `_ssync` kept |
| gathering | 45 | `obligation_lb_Otaka2026TwoState_two_fcom_rigid_0` | PROVED (SSYNC SEMANTICS) | PROVED (NON-VACUITY PENDING) | as 41 |
| gathering | 60 | `obligation_Terai2023Gathering_lights_async_0` | PROVED (SUB-FAMILY: team three; SSYNC SEMANTICS) | STATED ONLY | round proof (compression); `_ssync` kept |
| gathering | 61 | `obligation_Nakai2021Asynchronous_lights_async_1` | PROVED (SUB-FAMILY: team three; SSYNC SEMANTICS) | STATED ONLY | as 60 |
| gathering | 62 | `obligation_lb_Prencipe2007Impossibility_lights_async_0` | PROVED (SSYNC SEMANTICS) | PROVED (NON-VACUITY PENDING) | impossibility transfers; solver half pending |
| gathering | 88 | `obligation_Bhagat2016Faulttolerant_crash_one_axis_opaque_0` | PROVED (SUB-FAMILY: team two) (SSYNC SEMANTICS) | STATED ONLY | round proof; `_ssync` kept; crash note |
| gathering | 89 | `obligation_optimal_colours_crash_one_axis_opaque` | PROVED (SUB-FAMILY: team two) (SSYNC SEMANTICS) | STATED ONLY | upper half was 88 |
| pattern-formation | 11 | `obligation_Flocchini2008Arbitrary_compass_0` | PROVED (TEAM 2) (SSYNC SEMANTICS) | PROVED (TEAM 2) | idle program never moves in event runs |
| pattern-formation | 12 | `obligation_optimal_colours_compass` | PROVED (TEAM 2) (SSYNC SEMANTICS) | PROVED (TEAM 2) | row 11 |
| pattern-formation | 21 | `obligation_Bose2021Opaque_opaque_lights_compass_0` | PROVED (TEAM 2) (SSYNC SEMANTICS) | STATED ONLY | round proof; `_ssync` kept |

Unchanged: gathering 53 (PROVED (VACUOUS), round counter-execution transfers); scattering
refutations of 11, 12, 14, 15 (transfer via home run); MV/UCF (all ASYNC rows STATED ONLY).

## Open sub-decisions (notes, not changes)
1. δ known (Flocchini 2016 Alg. 3 needs it under non-rigid ASYNC; generated models fix δ = 1).
2. Crash faults: implemented as "no event after the crash time"; Byzantine ASYNC unmodelled
   (no generated variant; the Byzantine value is read as crash in the event branch).
3. Row 42 `_ssync` not restated (would need the row-41 lower bound for the atomic reading).
4. Non-vacuity of 41, 45, 62 needs event-level solvers (FCOM two robots; three robots lights).

---

# Session 2 (11 Nov 2026): event-level proofs for the rows left STATED / pending

## Item 1 — FCOM rendezvous (rows 40–45): the generated rows are false under event runs

Findings (sources read in full where relevant):
* Flocchini et al. 2016 (`Flocchini2016Constant`), **Theorem 14**: in ASYNC no FCOM algorithm
  in class L solves rendezvous, whatever the number of colours.  Algorithm 3 (the library's
  three-colour program, `TwoFcomRendezvous.rule`) is in L (colour and destination are functions
  of the other robot's colour).  So the round proof `…_ssync` cannot be lifted: under real ASYNC
  the program fails (the adversary of Theorem 14: both robots compute the midpoint, one robot
  runs ahead while the other's update is pending, and both come back to equal colours apart).
* Their ASYNC algorithms need metric knowledge: Algorithm 2 (Thm 15, 12 colours, rigid) uses
  the robot's **fixed unit distance**; Algorithm 5 (Thm 19, 3 colours, non-rigid) needs **δ
  known**.  Masuzawa 2026 (`Masuzawa2026Disorientation`) improves 12 to 6 colours, again with
  a **fixed unit distance** (VD+FUD).
* Masuzawa 2026, **Theorem 1(ii)**: under **Variable Disorientation** (VD: the frame is
  rotated, reflected *and rescaled* at every Look) **no deterministic rendezvous algorithm
  exists for FCOM under ASYNC, for any number of colours**, even with rigid moves and a
  designated initial colour.  Proof idea: VD normalisation (every snapshot shows the other robot
  at local `(0, 1)`), so a robot's action is a function of the observed colour; then the
  Theorem 14 adversary.
* The generated models `two-fcom`, `two-fcom-rigid` have `frames = none`: every frame at every
  Look is an arbitrary similarity, scale included.  That is VD.

Consequence: rows 40 (≤ 3 colours), 43 (≤ 12), 44 (≤ 6) and 42 (exactly 3) are **false as
generated**; they cannot be proved.  This is a refutation that comes from the frames axis of the
model (the sources assume a fixed unit distance or δ known), so by the standing rule it is **not
booked as a refutation**: the rows stay STATED ONLY with the reason, and the fix is in the
assembler (a fixed-unit-distance reading of the frames, a decision for the user, since it would
change every `frames = none` plane variant).  The lower bounds 41, 45 hold, and with no solver
of any palette they are vacuous: if the impossibility is formalised, they move from NON-VACUITY
PENDING to PROVED (VACUOUS).

Lean plan (diagnostic): `TwoFcomEventImpossible.lean`, the Theorem 1(ii) adversary in the event
model: same-colour configuration, both look; if the destination is not the midpoint, both move
(reflections chosen so they stay apart); if it is the midpoint, robot 0 completes two cycles
while robot 1's snapshot is pending, then robot 1 completes its stale move; repeat.  Fair,
never gathered.

## Item 2 — three robots, full lights, ASYNC (rows 60, 61, witness of 62): design note only

The round solver (`ThreeColourSolves`, Terai's three-colour program) compresses empty rounds;
its proof is per round.  An event-level proof of a three-robot ASYNC gathering algorithm with
lights (Nakai et al. 2021: three colours with chirality; Terai et al. 2023) is a paper-scale
port: the configuration space has three robots with independent phases and stale snapshots, and
the sources' proofs are themselves case analyses over pending moves.  Also to check before any
port: whether the generated `lights-async` frames (chirality with rescaling at every Look) are
the sources' (Nakai assumes chirality; units?).  Not attempted this session.

## Item 3 — pattern formation 21 (two robots, common compass, rigid): event-level port

`CompassTwo.ctProgram`: if the pattern is two distinct points, stay; if one point taken twice,
the lexicographically smaller robot (compass: rotation identity, so the order is frame-invariant,
scale included) stays and the other moves to it.  Event-level proof by modes:
* the leader never moves (its target is its own position; seen positions keep it smaller: the
  follower only moves along segments towards the leader's seen position, and every such point is
  lexicographically larger or equal);
* rigid: the follower's first cycle that looks after time 0 ends exactly at the leader; then
  both see one point and stay.
Two-point patterns: positions constant (target = own position).

## Session 2 results (11 Nov 2026)

### Item 3 — row 21: PROVED (TEAM 2), event level

`CompassTwo.ct_solves_event` (`MobilityMatters/Survey/PatternFormation/CompassTwo.lean`, section
*Event*): the program solves every admitted instance of team two of every fault-free,
deterministic pattern-formation variant with a common compass, no multiplicity detection,
unlimited visibility and **rigid** moves, under the event semantics of ASYNC.

* `ct_compute`, `ct_target`: the target that a *Compute* produces from **any** snapshot (a
  snapshot is any `cf : Fin 2 → Pos × Light`, so stale ones are covered) is
  `moved mv τ (cf i).1 (globalDest F (cf i).1 (cf (oth i)).1)` when the snapshot's frame has the
  compass rotation; `ct_target_nd`: for two distinct pattern points it is the robot's own
  point in **every** frame.
* Two distinct points: `ERun.pos_const` (nobody ever moves).
* One point taken twice: `LInv a l` — robot `a` (lexicographically smaller start, `l`) is at
  `l`; every robot is at `l` or lexicographically after it (`Rpos`); every held snapshot records
  such a configuration, with compass frames; **every target is `l`** (`target_l`).  `linv_run`:
  every event keeps it (segments towards `l` keep the order, `lex_of_segment`).
  `ct_event_doubled`: the follower's first completed *Move* ends at `l` (`EState.pos_arrive`) and
  a robot at `l` stays there (`stay_run`).
* New generic lemmas in `Assemble/PlaneEventModel.lean`: `EState.pos_run`, `EState.phase_run`
  (how one event changes one robot's position and phase), `EState.pos_arrive`.
* Rows: `TeamShapes.obligation_Bose2021Opaque_opaque_lights_compass_0_team2` and
  `Proofs.proof_Bose2021Opaque_opaque_lights_compass_0_team2`
  (`ClaimT model_opaque_lights_compass (Bound.exact 2) (≤ 3 colours) .finite .finite`, on the
  generated, event-ASYNC model).  `ct_solves_any` covers both readings; `Proofs.ct_claim_team2`
  now takes `hrig` (rigid moves) instead of `hmin`/`hatom`.  The non-rigid twin
  (`axes_compass`, `compass_multiset_claim_team2_ssync`) stays atomic-round only: with non-rigid
  moves the same invariant holds, but the liveness needs the per-cycle `δ` progress of the
  follower in the event run (not done).
* Axioms: `propext`, `Classical.choice`, `Quot.sound`.

### Item 1 — rows 40, 42, 43, 44: false as generated; 41, 45 unchanged

Exact reasons, recorded in `verify/survey/gathering.md`:
* **Algorithm 3 fails under event runs** (with any frames: it is in class L).  Clean start, both
  colours A at distance `d`, every *Move* to its target; period of 21 events: `look 0, look 1,
  compute 0, arrive 0, look 0, compute 0, arrive 0, compute 1, arrive 1` (robot 0 goes to the
  midpoint twice while robot 1's snapshot is pending; robot 1 completes its stale move: both B,
  gap `d/4`), `look 0, look 1, compute 0, arrive 0, compute 1, arrive 1` (both C), `look 0,
  look 1, compute 0, compute 1, arrive 0, arrive 1` (both A, positions swapped).  The run returns
  to both A, idle, gap `d/4`: fair and never gathered (`search/plane-async/alg3_async.py`,
  exact arithmetic).  This is Flocchini et al.'s Theorem 14.
* **No algorithm exists in the generated models**: their frames (`frames = none`) rescale at
  every *Look* (variable disorientation); Masuzawa 2026 Theorem 1(ii): under VD no deterministic
  FCOM ASYNC rendezvous algorithm exists, for any number of colours, even rigid.  The sources'
  ASYNC algorithms need `δ` known (Algorithm 5, row 40) or a fixed unit distance (Algorithm 2,
  row 43; Masuzawa's 6 colours, row 44).
* So 40, 42, 43, 44 are false as generated; the refutation comes from the frames axis, so it is
  **not booked** (standing rule); they stay STATED ONLY.  41 and 45 stay PROVED (NON-VACUITY
  PENDING): in fact vacuous in these models; formalising Theorem 1(ii) would book them PROVED
  (VACUOUS) — not done (it would only cement the frames mismatch).
* **User decision needed**: a frames reading with a fixed unit distance (or programs that read
  `δ`) in the plane assembler; it changes every `frames = none` plane variant, so it is a
  generator change (`scripts/*`, not this lane).

### Item 2 — rows 60, 61, 62: the round witness fails under event runs

The library's three-colour program (`ThreeColourWitness.threeColourRule`, the round witness of
rows 60, 61 and of the solver half of 62) is **not** an ASYNC algorithm: three robots of colour
A at (0,0), (4,0), (1,3); the run `look 1, look 2, compute 1, look 0, compute 0, compute 2,
arrive 0, look 0, compute 0, arrive 0, arrive 1, arrive 2` — robot 2 turns B on a stale
snapshot that shows no B robot; robot 0 first goes to robot 1, then (seeing two B robots and
no A) to the centre of the two occupied points — ends with robot 0 (A) at (5/2, 3/2), the
midpoint of the two B robots, and from there every cycle of every robot changes nothing
(robot 0's centre of the seen points is itself; the B robots see an A and a B and stay).  Fair,
never gathered (`search/plane-async/three_async.py`, exact replay; found by a depth-12 search
of the event runs).  Under atomic rounds robot 2 would have seen the B robot and moved to it.
An event-level proof of rows 60, 61 therefore needs the sources' own ASYNC algorithms (Terai et
al. 2023; Nakai et al. 2021) and their proofs over pending moves: a paper-scale port, not
attempted.  Rows stay STATED ONLY; 62 stays PROVED (NON-VACUITY PENDING).


### Follow-up (11 Nov 2026): the frames decision of Item 1 is implemented

`proof/plane-unit-distance-fix.md`: the assembler has a unit of distance (`PlaneUnit`), routed
from the sources — `two-fcom`, `two-fsta`: `known` (δ known); `two-fcom-rigid`, `two-fsta-rigid`,
`two-fsta-async`: `fixed` (VD + fixed unit).  Rows 40, 42–44, 46, 48–50, 52 are no longer false as
generated; the lower bounds 41, 45, 47, 51, 53 lost their (rescaling) proof and are STATED ONLY.
