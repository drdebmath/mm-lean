# A true ASYNC execution model for robots in the plane (prototype)

Phase 3 foundation project of `proof/replan-2026-11-10.md` (G5 of `proof/replan-2026-11-06.md`).
Written 10 November 2026. **Prototype only.** The generator, the assemblers, the models,
`Claims.lean` and the trackers are untouched. No row changes status because of this work.

## 0. Status in one paragraph

A true asynchronous execution model for the plane now exists in Lean
(`MobilityMatters/Assemble/PlaneAsync.lean`). In it, *Look*, *Compute* (with the start of the
*Move*), progress along the path, and the end of the *Move* are separate events of single
robots. A robot's snapshot is kept from its *Look* to its *Compute*, robots are seen while
they move, and colours change at the *Compute*. The adversary chooses the interleaving and the
frames, fairness means every robot completes infinitely many cycles, and a non-rigid move stops
only after at least δ. Every round execution embeds into it. So impossibilities proved on round
runs stay valid, and ASYNC solvability and ASYNC time bounds imply the round (SSYNC) ones. A
re-targeting theorem lets an event-level gathering proof discharge a row of the current
assembler without changing the generator.

The example is Heriban's two-colour rendezvous, the algorithm of gathering row 33. Three
results:

* **The existing proof does not survive.** A concrete 12-event run gathers the two robots at
  time 10 and separates them at time 12. The round-model lemmas the existing proof rests on,
  `gathered_step` ("a gathered pair stays gathered") and `gap_step_le` ("the distance never
  grows"), are both false under real ASYNC (`sep_gathered_then_apart`).
* **The algorithm is nevertheless correct under real ASYNC, and this is now proved in full**
  (`heriban_async`). In every fair event run of the generated system of row 33 (full lights,
  two colours, non-rigid moves with δ = 1, any frames, any stopping points), the robots end at
  one point and stay there. The start is arbitrary: any positions, any colours, every robot
  waiting. The proof is by modes. With non-rigid moves the mode graph has a cycle, and a
  measure closes it: one turn of the cycle lowers `⌈d⌉` by one, where `d` is the distance at a
  black-to-white desynchronisation (`double_h_bound`, §5.4).
* The same theorem re-targets to the current assembler (`heriban_current_async_runs`): every
  fault-free run that the generated model admits under ASYNC gathers. An earlier proof for
  rigid moves only (`heriban_async_rigid`, §5.3) is now a special case.

## 1. The problem

`Assemble/Plane.lean` admits an ASYNC run (`PlaneAsync.holdsRun`) when its round schedule is fair
and the run is the trace, at the round boundaries, of a fair execution of `Common/Async.lean`.
Every fair round run is such a trace (`Execution.toAsync_conf`). So the admitted ASYNC runs are
exactly the fair round runs, in which a robot's Look, Compute and Move are one atomic step. No
robot ever moves on a stale snapshot, and no robot is ever seen in the middle of a move. Every
plane ASYNC upper bound proved on these runs is therefore booked "(SSYNC SEMANTICS)". The 6 Nov
dashboard counted 62 STATED and 15 RESTRICTED ASYNC upper or optimality rows in five families.

Two facts show that the qualifier matters and is not pedantry:

* [Okumura2017Rendezvous] (Fig. 2, Lemma 3 and the text after it): Viglietta's two-colour
  algorithm solves rendezvous under SSYNC from any colours. Under ASYNC with rigid moves and
  both robots starting black, it only converges, and under non-rigid ASYNC it fails even from
  white.
* §5.2 below: in Heriban's algorithm, a pair that is gathered at some instant can be separated
  later by a decision taken on a stale snapshot.

## 2. The event model (`MobilityMatters/Assemble/PlaneAsync.lean`)

The model is generic over a Look–Compute–Move system `sys : System (Fin n)` of
`Common/Round.lean` and an algorithm `alg`. It only adds **paths** (`Paths sys`: `on x y z`
says that `z` lies on the path from `x` towards `y`). For the plane the path is the segment
(`planePaths`).

**State** (`EState`): the configuration (position, colour and internal state of every robot)
and a **phase** for each robot (`Phase`):

| phase | meaning |
|---|---|
| `idle` | waiting, holding nothing |
| `looked adv seen` | holding a snapshot: the adversary's choice at the *Look* (frames, travel) and the positions and colours it saw |
| `moving target` | has computed. It moves towards `target`, the point its *Move* ends at |

**Events** (`Ev`) and their effect (`EState.run`). An out-of-order event does nothing.

| event | precondition | effect |
|---|---|---|
| `look i` | `i` idle | `i` records the current positions and colours (moving robots are seen where they are, with their current colours) and the adversary's choice of this instant |
| `compute i` | `i` holds a snapshot | `i` runs the program on the snapshot. It sets its colour and state now, and starts moving: `target := sys.move adv seen i act` |
| `progress i q` | `i` moving, `q` on the path from `i`'s position to its target | `i` is now at `q` |
| `arrive i` | `i` moving | `i` is at its target and waits again |

**Runs** (`ERun`): an initial configuration (every robot waiting), the event at each time and
the adversary's choice at each time. **Fairness** (`ERun.Fair`): every robot completes
infinitely many cycles. This rules out the frozen run, and every move ends.

### Design choices and why they lose nothing

1. **Compute and Move-start are one event.** A delay between them is a stretch of the move with
   no progress.
2. **The stopping point is fixed at the Compute**, from the adversary's choice recorded at the
   Look (`target = sys.move adv seen i act`, which in the plane is `stopPoint` with the travel
   the adversary chose). The algorithms are deterministic and the adversary knows them. So any
   execution in which the stopping point is decided later is the same trace as one in which it
   is decided at the Compute, and the set of traces is unchanged. Non-rigid moves keep the
   guarantee of the round model: the robot travels at least δ or reaches its destination
   (`stopPoint_reaches_or_far`).
3. **Continuous motion is a sequence of `progress` events.** Positions are only ever observed at
   *Look* instants. The positions a moving robot shows at successive Looks lie on its segment,
   in order, and `progress` allows exactly that, because each step stays on the segment from
   the current point to the target. Durations are irrelevant: only the order of events matters
   to what robots see.
4. **Frames are chosen per cycle, at the Look.** This is the self-inconsistent model of the
   assembler. Self-consistent frames, or frames in a group (compass, chirality), are
   constraints on the adversary's choices. `framesOk` gives the assembler's frame axis read on
   one choice.
5. **Lights.** A robot's colour changes at its *Compute* and is visible from that instant, also
   while it moves ([Das2016Lights] §1). The light-access axis is unchanged: FSTA, FCOM and full
   lights are what `sys.look` lets the robot read (`planeLightSystem`), and the event model
   reads it through `sys.look` at the Look instant.
6. **Clean start.** Every robot starts waiting. Self-stabilisation from corrupted phases, as
   in Heriban's own proof, would be a different initial state and is not modelled.
7. **Faults are not modelled** in the prototype (crash and Byzantine robots of
   `Common/Faults.lean`). A crash is easy to add: a robot that is never scheduled again.
   Byzantine robots need a relaxed `run` like `RelaxedExecution`.
8. **Restricted ASYNC** (LC-atomic, Move-atomic, k-bounded; `Common/Schedule.lean`) are
   predicates on the event sequence. They are not stated yet.

### Comparison with `Common/Async.lean`

The shared bridge already has events `look`, `compute`, `move`, and its *Move* applies a stale
action in the configuration seen at the Look. It differs in two ways. A move there is
instantaneous, so no robot is ever seen in the middle of one. And the assembler only uses it
through round boundaries. The new model adds observation while moving and
non-rigid progress, and it is meant to *be* the run of an ASYNC variant rather than a witness
behind a round run.

## 3. Relation to the round model

**Embedding** (`roundRun`, `roundRun_state`). Round `t` of a round execution occupies the times
`3nt, …, 3nt+3n-1`. First the active robots look, then they compute, then they arrive. Every
Look of the round sees the configuration of the start of the round, and every Move is computed
from it. So at time `3nt` the event run has the configuration of round `t` and every robot
waits. The schedule is arbitrary, so this covers FSYNC, SSYNC, the sequential scheduler and
the atomic-round ASYNC of the current assembler. A fair schedule gives a fair event run
(`roundRun_fair`). SSYNC is therefore the special case of event runs whose cycles come in
blocks: all looks, then all computes, then all arrivals, with no progress events.

Consequences, all proved:

| statement | Lean |
|---|---|
| a goal that holds in the event run from time `A` holds in the round run from any round `T` with `A ≤ 3nT` | `roundRun_holdsFrom` |
| **ASYNC solvability ⇒ round solvability** (every fair event run from `c₀` meets the goal ⇒ every fair round run from `c₀` does) | `round_solves_of_event`, with an adversary constraint: `round_solves_of_event_ok` |
| **a round run that never meets the goal is an event run that never meets it**: impossibilities on round runs stay valid under true ASYNC | `not_solves_of_round` |
| `m` round epochs are `m` event epochs | `roundRun_epoch`, `roundRun_epochs` |
| **an ASYNC time bound in epochs is a round time bound in epochs** | `doneWithin_round_of_event` |
| the embedding preserves constraints on the adversary (frames, rigid travel) | `roundRun_adv_ok` |

## 4. Goals and the time measure

* **Goal.** `ERun.HoldsFrom G T` means that there is a witness `x` (the gathering point, the
  final configuration, …) with `G x` true of the configuration at every event time from `T`
  on. It is the event-level form of the assembler's `holdsRunFrom`, which is read at round
  boundaries, and it is stronger: it also constrains the configurations in the middle of
  cycles. The family goals are already predicates on configurations, so they port unchanged.
  The terminating readings ("every robot stopped from `T`") should also require that no robot
  is moving or holds a snapshot whose target differs from its position. That condition is
  easy to state on `EState` and is not in the prototype.
* **Epoch.** `ERun.Epoch s u` means that within the times `s, …, u-1` every robot looks and
  then completes a cycle. `ERun.EpochsBetween m s t` counts consecutive epochs, and
  `ERun.DoneWithin G m` says the goal holds from every time by which `m` epochs are complete.
  This is the survey's ASYNC epoch, "the smallest interval in which every robot completes a
  full cycle", read on the event run and no longer on the round schedule of the run. It is
  the same shape as the assembler's `EpochsBetween` and `PlaneGoal.doneWithin`, so a time
  claim keeps its form.

## 5. The example: Heriban's two-colour rendezvous

Files: `Survey/Gathering/HeribanTwoLightsAsync.lean` (semantics and the separating run) and
`Survey/Gathering/HeribanTwoLightsAsyncRigid.lean` (the rigid theorem and the mode machinery),
`Survey/Gathering/HeribanTwoLightsAsyncNonRigid.lean` (the non-rigid theorem, row 33). The program is the
library's `HeribanTwoLights.planeAlgorithm` in the generated system
`PlaneAlgo.system axes_two_lights planeAlgorithm` (full lights, two colours, non-rigid with
δ = 1, arbitrary frames).

### 5.1 Semantics in global coordinates

* `compute_eq`: a *Compute* sets the colour and the target that Heriban's rule gives **on the
  snapshot** (`HeribanTwoLights.native_rule`, similarity invariance).
* `abs_run`: the event model of the program is simulated by a global transition system `GS` /
  `gstep` (positions in `P`, colours in `Fin 2`, the snapshot in global coordinates and the
  recorded travel). All later reasoning happens there.

Technical note for future ports: `Common.Configuration` is a semireducible definition, so
terms `Function.update s.conf i v` are not type-correct at instance transparency and `simp`
and `rw` fail on them. The global-system detour avoids this. Every port should build its own
`abs_run` first.

### 5.2 The existing proof does not survive (`sep_gathered_then_apart`)

Both robots start black at `(0,0)` and `(2,0)`, with identity frames and full travel. Robot 0
looks (black, black). Robot 1 looks, turns white and looks again (robot 0 black: go to robot
0). Robot 0 turns white and looks: robot 1 is white at `(2,0)`, so robot 0 decides "black, go
to the midpoint". Robot 1 now reaches `(0,0)`. **At time 10 both robots are at the origin.**
Robot 0 then executes its stale decision. **At time 12 it is at `(1,0)` and robot 1 at the
origin.**

The library's proof (`HeribanTwoLightsConvergence.rendezvous_gathers`) is a per-round potential
argument. It uses `gap_step_le` (the distance never increases in a round), `gathered_step` (a
gathered configuration stays gathered) and a colour rank. Both lemmas are false at the event
level, as this run shows, so the proof cannot be lifted. It has to be replaced.

### 5.3 The new proof under rigid moves (`heriban_async_rigid`)

> **Theorem.** Let `r` be a fair event run of Heriban's program in which the adversary always
> chooses full travel (`RunRigid r`). Then there are a point `p` and a time `T` such that both
> robots are at `p` at every time from `T` on. The start is arbitrary: any positions, any
> colours, and every robot waiting.

Proof by **modes**. A mode is a predicate on the global state. Each mode is preserved by every
event until the state enters a later mode, and a designated robot's next phase transition,
which fairness forces, leaves it (`exit`, `exit_phase`). The modes follow Heriban's
configuration graph, specialised to rigid moves, where it has no cycle:

| mode | meaning | leads to |
|---|---|---|
| `G p` | both at `p`; every pending destination and target is `p` | absorbing (`g_step`) |
| `Frz b p` | colours frozen: `b` black heading to or at `p`, the other white | `G p` (`frz_reach`: `b` settles, the white robot's next fresh cycle reaches `p`) |
| `ConvB m` | both converging on the midpoint `m` | `G m`, or `Frz` when a white robot at `m` sees the other still moving |
| `HH x m` | `x` white with a pending "black, go to `m`"; the other black heading to `m` | `ConvB m` |
| `E1b z q` | both white; `z` committed to the other's position `q` | `G q`, or `Frz` (the other's stale midpoint decision: the separating run) |
| `E1a z a q` | both white, `z` not committed | `E1b`, `HH`, `Frz` |
| `D1 z a q` | `z` white, the other black at `q` with a pending switch to white | `E1a`, `E1b` |
| `BB u` | both black | `Frz`, `D1` |

The four start cases are: equal positions (`G`), mixed colours (`Frz`), both white (`E1a`) and
both black (`BB`). The transfer to rounds (`heriban_rounds_rigid`) follows from the embedding:
every fair round execution with full travel gathers. This exercises the "ASYNC ⇒ SSYNC"
direction on a real algorithm.

### 5.4 Non-rigid moves: row 33's actual statement (`heriban_async`)

> **Theorem** (`HeribanTwoLightsAsyncNonRigid.heriban_async`, `gathersN`). In every fair event run
> of `PlaneAlgo.system axes_two_lights planeAlgorithm` there are a point `p` and a time `T`
> such that both robots are at `p` at every time from `T` on. The adversary is unrestricted:
> any interleaving, any frames, and any stopping points (`stopPoint` with an arbitrary travel
> reaches every legal non-rigid stop, that is the destination or any point at distance at least
> δ = 1 along the segment). The start is arbitrary positions and colours, with every robot
> waiting.

So the statement **holds**. With non-rigid moves the mode graph of §5.3 gets a cycle:

```
E1N (both white) ──► HHN (one robot white, about to go to its midpoint; the other black on its way)
   ▲                    │
   │                    ▼
D1N (one robot white, ◄── BBM (both black at their stopping points)
     the other black about to turn white)
```

The exits go to `Frz` (frozen colours) and `G` (gathered). New and changed pieces:

* `Frz` liveness by induction on `⌈dist⌉`: a fresh white cycle reaches the black robot or
  comes at least 1 closer (`frz_reachN`).
* `E1N z a q`, the both-white frame. The other robot is at `q`. Robot `z` started at `a`, stays
  on `[q, a]`, moves only towards `q`, and has a *budget*: it is still at `a`, or at `q`, or it
  has already moved at least 1 towards `q` (`Bud`). A stale snapshot of `z` taken at `w`
  satisfies `pos z ∈ [q, w]` (the robot only moves towards `q`).
* `double_h_bound`, the measure. When both robots go to "their" midpoint, `z` towards
  `mid(e, q)` and the other towards `mid(q, w)` (with `w` stale), the two stopping points are
  within `N − 1` for every natural `N ≥ dist(q, a)`. On the line through `q` and `a` this is
  the real inequality `cycle_real`: `|ν − μ|·d ≤ N − 1`. There are two cases: `z` never moved
  (`e = w = a`, bound `max(0, d − 2)`), or `z` moved by at least 1 (bound `max(d − 1, d/2)`,
  and then `d > 1` forces `N ≥ 2`).
* `HHN`, then `BBM`, then `D1N`, which closes the cycle at distance `≤ N − 1`. A cycle at
  `N = 1` can only end in `G` or `Frz`. `e1n_reachG` is a strong induction on `N`.

The structure follows Heriban et al.'s Lemmas 7–9, but the bound is different. Their Lemma 7
states "min(x/2, 3δ)", read off their graph; the Lean bound is `max(d − 1, d/2)` per turn, or
gathering. Two scope limits remain. First, **clean start**: the paper's self-stabilisation
also allows corrupted phases (pending snapshots at time 0), which the event model does not
start from (§2, item 6). Second, δ is fixed to 1, as in the generated model. Any δ > 0
follows by scaling, but this is not formalised.

## 6. Re-targeting existing statements (generator unchanged)

* **Proofs can target the event model today.** `gathers_of_event` takes a proof that every fair
  event run of a plane algorithm, from the start and with frames the axes allow, gathers. From
  it, it discharges the gathering goal on every fault-free run that the *current* assembler
  admits under ASYNC (`PlaneAsync.holdsRun`). It uses the embedding and `NoFaults.toExecution`.
  The same pattern works for every family goal, with one lemma per goal reader. So a row can
  be re-proved at the event level without waiting for the migration. Its status stays "(SSYNC
  SEMANTICS)" until the model itself changes, but its proof then survives the migration
  unchanged.
* **Lower bounds need nothing.** `not_solves_of_round`: an impossibility witnessed by a fair
  round run is witnessed by a fair event run. The ASYNC lower bounds proved by an SSYNC or
  round adversary stay valid.
* **The migration proper** (not done) replaces the run of the `async` value of the scheduler
  axis by `ERun` in the assembler. The goal readers become `HoldsFrom` and the time readers
  `DoneWithin`, so the obligation shapes and names do not change. The scheduler axis would get
  `async` = event runs. A `ssync-semantics` reading of the old kind could be kept for the
  rows the survey itself states only under atomic cycles (for example LC-atomic results).

## 7. Migration estimate per family

Source: a read-only sweep of the five trackers on 10 Nov (counts from the dashboard rule of the
6 Nov replan, unchanged today): **77 ASYNC upper or optimality rows, 62 STATED ONLY and 15
restricted**. By family: gathering 17 + 12, pattern formation 20 + 3, mutual visibility
11 + 0, uniform circle formation 10 + 0, scattering 4 + 0. Counting every ASYNC row,
including lower bounds and the gathering variants without a generated model, there are 90
rows. Of these, 12 are PROVED (SSYNC SEMANTICS) (all in gathering), 7 are PROVED
(restricted; SSYNC SEMANTICS), 1 is PROVED (VACUOUS) and 70 are STATED ONLY. **No ASYNC row is
plain PROVED.**

| family | booked proofs on ASYNC rows | after migration to event runs |
|---|---|---|
| **gathering** | 31, 32, 33, 35 (Heriban upper rows, colour weakenings, optimal colours), 34 (one colour impossible) | **Become plain.** `heriban_async` is the event-level proof of 33, and 31 and 32 are colour weakenings of it. 34's impossibility is a round run (`not_solves_of_round`) and its non-vacuity solver is Heriban. 35 combines 33 and 34. What remains is glue only, re-doing `solves_of_runs` and `claimT_*` over the event model: roughly 200–400 lines |
| | 40, 42 (FCOM, non-rigid, Flocchini 2016 Alg. 3), 43, 44 (FCOM, rigid) | **Break.** The proofs reuse a per-round measure (`TwoFcomConvergence.rendezvous_gathers`). 43 and 44 (rigid) need a new event-level proof, about the size of Heriban's. For 40 and 42 the source needs δ known under non-rigid ASYNC, so the generated statement (δ = 1 fixed, the program not reading δ) may be false under true ASYNC. This must be decided before any proof attempt (§8) |
| | 41, 45 (FCOM one colour impossible) | the impossibility transfers; the non-vacuity witness needs an event-level FCOM solver (from 43/44), otherwise VACUOUS |
| | 60, 61 (three robots, lights, team three), 62 (one colour impossible) | **Break.** The proof compresses empty rounds and applies the SSYNC three-colour proof. An event-level three-robot proof is a research-scale port. 62's impossibility transfers, but its non-vacuity witness is this solver |
| | 88, 89 (crash, one axis, opaque, team two) | **Break.** Per-step invariants and a distance potential, plus the event model needs crash faults (§2, item 7). Moderate size |
| | 53 (FSTA one colour, VACUOUS) | unchanged (a round counter-execution, which transfers) |
| **pattern formation** | 11, 12 (compass, team two: an idle program, the configuration never changes) | **Become "PROVED (TEAM 2)"** without the SSYNC qualifier. Idle robots never move in the event model either: tens of lines |
| | 21 (opaque lights compass, team two) | **Breaks.** A per-round invariant and a follower-distance potential; a two-robot event-level proof of moderate size, comparable to the rigid Heriban proof |
| **mutual visibility** | none booked (the exact-two `TeamTwo` proofs of rows 14, 15, 23, 24 are deliberately not booked) | no status change; a port would follow the Heriban pattern |
| **uniform circle formation** | none | no change |
| **scattering** | rows 11, 12, 14, 15 are refuted "false as generated" by round runs | the refutations transfer (`not_solves_of_round`) |

Summary: after migration, **5 gathering rows (31–35) and 2 pattern-formation rows (11, 12) can
lose the qualifier with glue only**. 10 booked proofs break and need new event-level proofs
(gathering 40, 42–44, 60–62, 88, 89 and pattern formation 21). The lower-bound halves (34, 41,
45, 62 and 53) keep their impossibility, but 41, 45 and 62 need event-level solvers for their
non-vacuity. The 62 STATED rows are unaffected in status. Their eventual proofs should be
written against the event model, which `gathers_of_event` makes possible today.

## 8. Decisions needed

| # | decision | recommendation |
|---|---|---|
| 1 | Approve the event semantics of §2, in particular: the stopping point is committed at the *Compute* (argued without loss of generality), frames are chosen per cycle, and lights change at the *Compute* | approve after a referee pass on §2 |
| 2 | **Clean start or corrupted phases.** The survey's "self-stabilising" (rows 31–35, `lights-ssync-selfstab`) may mean arbitrary pending snapshots at time 0, as in Heriban's paper. The model and the proof start with every robot waiting | keep the clean start for the migration; corrupted phases are a separate, larger extension |
| 3 | **Migration route.** (A) The assembler lane replaces the run of the `async` scheduler value by `ERun`, with goals and time read by `HoldsFrom` and `DoneWithin`; generator and obligation names unchanged. (B) An interim status "PROVED (EVENT-LEVEL)" for rows whose proof targets the event model while the model is still round-based. (C) Wait | (A), done once by the owner of `Assemble/Plane.lean`. Meanwhile allow (B) only as a note: the row status should stay "(SSYNC SEMANTICS)" until the model changes |
| 4 | **δ in non-rigid ASYNC.** The generated models fix δ = 1 and programs never read δ. Sources that need δ known (Flocchini 2016 Alg. 3, rows 40 and 42) may then be false under true ASYNC | review rows 40 and 42 before migrating; possibly model "δ known" as a program input |
| 5 | **Crash faults in the event model**, needed for rows 88, 89 and the crash variants | add after (A); small for crash, larger for Byzantine robots |
| 6 | Which ports next | the glue for rows 31–35 and the idle rows PF 11 and 12 first (cheap, 7 rows); then FCOM rigid 43 and 44 |
| 7 | Keep `HeribanTwoLightsAsyncRigid.lean`? It is subsumed by the non-rigid theorem | keep it as the simpler worked example, or delete it to save about 1650 lines of build; the non-rigid file only imports its general lemmas (step kinds, `exit` machinery, rule facts, `Frz`), so those would need moving first |

## 9. Files and builds

New files only:

| file | lines | content |
|---|---:|---|
| `MobilityMatters/Assemble/PlaneAsync.lean` | 684 | event model, embedding, fairness, goals, epochs, transfers, `gathers_of_event` |
| `MobilityMatters/Survey/Gathering/HeribanTwoLightsAsync.lean` | 401 | Heriban semantics, `abs_run`, separating run |
| `MobilityMatters/Survey/Gathering/HeribanTwoLightsAsyncRigid.lean` | 1651 | the rigid ASYNC theorem by modes, and the shared mode machinery |
| `MobilityMatters/Survey/Gathering/HeribanTwoLightsAsyncNonRigid.lean` | 1542 | the non-rigid theorem (row 33): geometry, cycle measure, `heriban_async`, `heriban_current_async_runs` |
| `proof/plane-async-prototype.md` | — | this report |
| `proof/plane-async-prototype-progress.md` | — | working log |

`MobilityMatters.lean` needs these imports (not added, as instructed):

```
import MobilityMatters.Assemble.PlaneAsync
import MobilityMatters.Survey.Gathering.HeribanTwoLightsAsync
import MobilityMatters.Survey.Gathering.HeribanTwoLightsAsyncRigid
import MobilityMatters.Survey.Gathering.HeribanTwoLightsAsyncNonRigid
```

(The last import is enough; it pulls in the other three.)

Builds (each run alone, `LEAN_NUM_THREADS=2`): `lake build MobilityMatters.Assemble.PlaneAsync`,
`… .Survey.Gathering.HeribanTwoLightsAsync`, `… .HeribanTwoLightsAsyncRigid`, and
`… .HeribanTwoLightsAsyncNonRigid`. All exit 0. There is no `sorry` and no `native_decide`.
`#print axioms` on every main theorem (`roundRun_state`, `roundRun_fair`, `roundRun_epochs`,
`doneWithin_round_of_event`, `round_solves_of_event(_ok)`, `not_solves_of_round`,
`gathers_of_event`, `abs_run`, `sep_gathered_then_apart`, `heriban_async_rigid`,
`heriban_rounds_rigid`, `double_h_bound`, `heriban_async`, `heriban_current_async_runs`) gives
only `propext`, `Classical.choice` and `Quot.sound`.

## References

[Okumura2017Rendezvous]: https://doi.org/10.1007/978-3-319-72050-0_21
[Das2016Lights]: https://arxiv.org/abs/1503.04544
