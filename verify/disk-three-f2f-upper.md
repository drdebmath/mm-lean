# Three face-to-face robots: disk evacuation by 3 + 2π/3

## Status

**One source upper-bound row is proved**, over both the hand-written unit-disk
model and the **unchanged generated model**, for every original well-formed
native instance: `Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_three_f2f_0`.
The native export strengthens this same row, without increasing the claim count.
The lower bound and optimality remain open. The positive-team generalization is
now proved separately in `verify/disk-many-f2f-upper.md`, under the same A4 owner.

Endpoints: `MobilityMatters.Survey.EvacuationDisk.ThreeSector.source_upper`
and `MobilityMatters.Survey.EvacuationDisk.ThreeSector.Assembled.source_upper`.
Library directory: `MobilityMatters/Survey/EvacuationDiskThreeSector/`.

## Source and protocol

Read the local `Czyzowicz2014Evacuating.pdf`, §1.2 and §4.1, printed pp. 2 and 8.
Algorithm A4 and Theorem 8 describe the protocol for general `k`; this file
specializes it to three robots. The A4 box mistakenly says “wireless”, but the
section, actual centre rendezvous and Theorem 8 explicitly concern local
communication. The survey `disk-three-f2f` row records the same exact constant.

Robots have prearranged labeled roles, common centre start and timing, maximum
speed one, and face-to-face information exchange. Interior radial movement,
boundary motion and waiting are permitted. There is one unknown boundary exit.
No anonymous, changing-frame or bounded-memory implementation theorem is asserted.

Let `L=2π/3`, `S=1+L`, `M=2+L`, `B=3+L`.

1. Robot `i` goes radially to boundary angle `i*L`, arriving at time one.
2. Each scans an increasing-angle sector of length `L`, until time `S`.
   A robot that finds the exit remembers it but finishes its prescribed scan.
3. Every robot returns radially to the centre, arriving at `M` and exchanging
   any discovered exit location.
4. All move radially to the exit, arriving at `B`, then remain there.

Increasing mathematical angle reflects the paper's clockwise convention; the
coverage and time are unchanged. The final direction is not known in advance:
actual discovery and actual centre co-location justify the information exchange.

## Artifact/evidence map

All theorem names below are under `Survey.EvacuationDisk.ThreeSector`.

| File | Evidence |
|---|---|
| `Plan.lean` | Concrete piecewise trajectories, assigned angles and exact phase times |
| `Geometry.lean: sector_coverage` | Every boundary exit is in a scanned closed sector, including 0 and 2π representatives |
| `baseline_scan`, `path_discovery_window` | Actual discovery in `[1,S]`, including both branch endpoints |
| `path_meetingTime` | Every robot is at the centre at `M` |
| `path_all_at_bound`, `path_permanent` | Simultaneous arrival at `B` and permanent occupancy afterward |
| `Motion.lean: Motion.speedBounded_concat` | Cross-phase speed estimate from matching positions at each join |
| `path_speedBounded`, `path_mem_unitDisk` | Unit speed and disk confinement at every nonnegative physical time |
| `Bridge.lean: path_causal` | Exit-independent histories before `M`; after `M`, an actual discovery already exists |
| `path_f2f` | Explicit actual-world discovery time, discovering robot and subsequent centre-meeting witnesses |
| `strategy_goal`, `source_upper` | One strategy solves every admitted exit by the exact real source bound |
| `uniform_solver` | Universal feasibility, not per-exit algorithm selection |
| `NativePlan.lean` | The same concrete trajectories packaged as a native `SearchStrategy` with team three and reliable detection reports |
| `NativeFacts.lean: actual_exit`, `exit_set` | Every native well-formed instance projects its actual hidden boundary point and actual singleton exit set; fallback is excluded |
| `native_origin`, `native_speed`, `native_containment`, `native_reports_reliable` | Concrete native physicality and reliability for all legal instances and all coin choices |
| `NativeCommunication.lean: native_commOk` | Actual discovery and centre co-location **in the first world**, discharging the asymmetric native communication condition |
| `Assembled.lean: native_admissible`, `solver_solves`, `solver_goal` | Closed native admissibility, original timed task and separate untimed goal over every original well-formed world |
| `solver_cost`, `Assembled.source_upper` | Exact real constant-expectation cost and the original source upper row in the generated model |
| `native_permanent`, `Assembled.uniform_solver`, `nonvacuous` | Permanent native arrival, one fixed solver for all worlds and an explicit admitted-world witness |

The proof does not assume the headline bound, speed, coverage or informedness as
hypotheses. The required properties are established for the concrete path.

## Model boundaries

The hand-written model's `GoalAll` asks separate visits; the proved simultaneous
and permanent completion is stronger. Negative-time trajectories need not stay
in the disk, but remain exit-independent, satisfying the unrestricted past-time
comparison; physical speed and confinement are required on nonnegative times.

The strategy's real cost is its **claimed deadline**, not a computed first-hit
makespan. Actual arrival by that deadline is proved independently. Exact declared
cost is not optimality or equality of realized time on every exit.

The general `FaceToFaceComm` predicate is weaker than a full local-history
implementation semantics. This witness does not exploit that weakness: the
exit-dependent part begins only after an actual finder has met every robot.
Remembering and reporting that location implements precisely source A4.
Model `bits=0` is an interface assignment, not a zero-memory proof.

## Full generated-model export

The four `Native*`/`Assembled` files extend this same protocol; they do not change
`Assemble/Search.lean`, generated axes, worlds, algorithms, admission, tasks or
measures. `native_world_semantics` exposes the entire original well-formed
subtype, not an embedding-restricted replacement. Native well-formedness proves
team three, centre start, unit disk, actual boundary hidden point and singleton
exit set. The `ofSearch` fallback therefore never selects a different exit.

Communication requires care. Native `CommOk` uses the **first world's** paths for
its meeting witness even when discovery may be in either world. A generic transfer
of the source `FaceToFaceComm` disjunction would not justify that. The concrete
proof instead finds an actual first-world finder before `M`, proves native
`Found` by `M`, and supplies an actual first-world centre meeting at `M`. Motion
cannot differ between exits until strictly after `M`. No second-world meeting or
reflexive self-knowledge shortcut is used.

`native_admissible` discharges all eight clauses, including communication; no
headline hypothesis remains. `solver_solves` proves the actual `TaskWithin`
with exit-set membership and deadline witnesses. The distinct `solver_goal`
proves team equality and untimed evacuation. Every legal native world has team
three and is admitted by the fixed algorithm. Auxiliary world fields are not
restricted further; they are simply irrelevant to these concrete trajectories.
The concrete example demonstrates nonvacuity but does not limit the universal
proof. A two-robot embedding lemma is used only to construct that example's disk
fields, never to assume two-robot well-formedness for arbitrary three-robot worlds.

On a disk, `.oneWay` does not add a movement restriction. Native real cost is the
expectation of a constant deadline, hence exactly `3+2*pi/3`; it is **not** the
natural ceiling assigned to the separate time field. Actual arrival and
permanence are proved independently of the cost declaration. This is correctness
of one protocol in both models, not general equivalence of the algorithm classes.

## Verification

- Targeted one-worker Lean checks passed for the original four modules and the
  four new native-export modules.
- Printed physicality, communication, simultaneous/permanent completion, exact
  source upper and feasibility endpoints use only `propext`, `Classical.choice`,
  `Quot.sound`, without `sorryAx`.
- Two independent read-only Sol referees approved the integrated code, source
  A4 correspondence, cross-phase bounds, endpoint coverage and actual
  discovery–meeting information flow. Three further independent read-only Sol
  reviews, including two final integrated-code referees, approved the full-world
  native bridge, asymmetric first-world communication proof, goal/`Solves`
  separation, native cost and nonvacuity. They did not run Lean.
- Both backend source endpoints and native physicality, communication, timed
  task, permanence, cost and nonvacuity pass standard-only axiom audits.
- The root now imports `Assembled`. Root import and focused export checks use
  cached dependencies; no clean
  full-library rebuild or source-certificate promotion is claimed.

## Counting

Count the named three-robot disk upper row once, within the current total
of 55 discharged rows. The canonical A4 endpoint is now the all-positive-team
`Sector.Assembled.all_teams_upper`; this three-robot theorem is its specialization
export. `path_three_eq` is definitional equality and coverage delegates to the
general theorem. Geometry, kinematics, communication, permanence and the
two backend exports are components/exports, not additional survey claims.
The many-robot upper row is separately discharged only with its full all-k real
bound, with the previously unconstrained generated obligation repaired to preserve that
numerical family. No lower bound,
optimality, wireless or fault-tolerant claim is promoted automatically.
