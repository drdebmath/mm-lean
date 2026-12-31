# The sender/receiver disk evacuation in time π + 2, over the generated model

## 0. Status

* **The row `Claims.evacuation.obligation_Georgiou2022Asymmetric_disk_two_sr_0` is proved**
  (`evacuation-disk.md` row 24). The Lean term is
  `MobilityMatters.Survey.EvacuationRows.DiskSenderReceiverRow.Georgiou2022Asymmetric_disk_two_sr_upper`
  in the new file `MobilityMatters/Survey/EvacuationRows/DiskSenderReceiverRow.lean`.
* The bound is exact (`π + 2`, no approximation). There is one strategy for every exit, and
  the exit positions are not restricted. The generated model is unchanged.
* `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`,
  `admit`, `native_decide` or new `axiom`.
* The new module is **not yet imported** by `MobilityMatters.lean`. The brief forbids editing
  that file, so the coordinator must add the import. Only a targeted build was run (§5).

## 1. The model

The model is the generated `Models.model_disk_two_sr = assemble axes_disk_two_sr familyGoal`,
with communication `sr`, no faults, equal speeds, deterministic strategies, the disk, one
exit, the goal `all` and two robots. The obligation unfolds to

`RClaim model_disk_two_sr finite finite finite (RBound.atMost (π + 2))`.

So some `SearchStrategy` `A` must satisfy all of the following.

* `A` is `Admissible axes_disk_two_sr`:
  * it has two robots;
  * the robots start at the centre;
  * the robots move at unit speed (`SpeedBounded 1`) and stay in the unit disk;
  * it satisfies `CommOk .sr` for every pair of well-formed instances: if robot `i` is at
    different points at time `s` in two runs `w`, `w'`, then **in one of the two runs** some
    robot `j` found that run's exit at a time `u ≤ s`, and `i` learnt it from `j` in
    **that same run**. The channel is `j = i`, a meeting in `[u, s]`, or `j` a sender and
    `i` a receiver (repaired condition, `proof/search-commok-repair.md`);
  * its reports are reliable, its runs do not depend on the coins, and its nominal speed
    is `1`.
* Its cost `dist.expect (fun _ => T)` is at most `π + 2`.
* It admits some instance.
* For every admitted instance, every robot is at the exit at some time `t ∈ [0, T]`.

## 2. The literature

| paper | model | result | answers the row? |
|---|---|---|---|
| Georgiou, Giachoudis, Kranakis, *Evacuation from a Disk for Robots with Asymmetric Communication*, ISAAC 2022 (local copy `papers/Georgiou2022Asymmetric.pdf`), Theorem 4 (Algorithm 1, Lemma 5 with Claims 6–9, Lemmas 10–11) | two unit-speed robots at the centre of the unit disk; one sender and one receiver, face to face always; exit anywhere on the boundary | evacuation in time `2 + π` | yes: this file ports it |

**Verdict:** the result is the paper's, and this is a port (confidence: high). The speed bound
of phase S4 (Lemma 11), which the paper argues with computer help, was already proved exactly
in `DiskSenderSpeed.lean` (`proof/disk-sender-speed.md`). No further literature search was
made, and no journal version was looked for.

## 3. The method

The plan is in the header comment of the Lean file. Write `P = (1 - π/2, 0) = meetingPoint 0`
and `M_t = meetingPoint t`.

**The runs without news** (`senderBase`, `receiverBase`) are the same for every exit.

* **Sender:**
  * S1: the segment from `0` to `cycle 1`, during `[0, 1]`;
  * S2: the arc `cycle t`, counter-clockwise, during `[1, π]`;
  * S3: the segment from `cycle π` to `P`, during `[π, 2 + π/2]`;
  * S4: `senderCurve` clamped to `[0, π/2]` (`senderS4`), during `[2 + π/2, 2 + π]`.
* **Receiver:**
  * R1: the same segment as S1;
  * R2: the arc `cycle (2 - t)`, clockwise, for `t ≥ 1`.

**The exit** is `cycle θ` with `θ ∈ (-π, π]` (`exitAngle`, `exitAngle_spec`). There are three
cases (`senderRun`, `receiverRun`):

* **(A) `1 ≤ θ ≤ π`** (the paper's Claim 7).
  * The Sender reaches the exit at time `θ` and stays there.
  * The Receiver learns of the exit at `θ` through the Sender's wireless message. It then
    travels straight to the exit, a distance of at most `2`.
* **(B) `0 ≤ θ < 1`** (Claim 8).
  * The Receiver reaches the exit at time `2 - θ`. It goes straight to `P`, at distance at
    most `π/2` (`dist_P_circle_le`, which holds for every `θ`), and waits there.
  * The Sender reaches `P` at `2 + π/2`, and the two robots meet.
  * Both then travel straight to the exit, a distance of at most `π/2`.
* **(C) `θ = -t` with `0 < t < π`** (Claim 9).
  * The Receiver reaches the exit at time `2 + t` and follows `receiverR4 t` to `M_t`.
  * The Sender is at `M_t` at `meetingTime t` (`senderBase_meeting`).
  * Both return to the exit, a distance of `travelTime t`.

**The point of the proof of `CommOk`** is the lemma `deviation_witness`. If a robot in the
run of `w` is off its base run at time `s`, then the run of `w` itself contains a discovery at
some `u ≤ s` and a channel that brings it to the robot:

* the robot itself, for whichever robot finds the exit;
* the Sender's wireless message, for the Receiver in case (A);
* the meeting at `P` at time `2 + π/2`, or at `M_t` at `meetingTime t`, for the Sender in
  cases (B) and (C).

Two runs that differ at `s` cannot both be on the base run. The witness from the run that is
off it goes into the matching branch (`Or.inl` or `Or.inr`) of `CommOk`.

## 4. The result

**Theorem** (`Georgiou2022Asymmetric_disk_two_sr_upper`): the generated obligation holds. Every
step is proved; the Lean names and the status of each step are below.

| step | Lean | status |
|---|---|---|
| geometry | `P`, `P_eq`, `dist_P_circle_le` (`|P − cycle θ| ≤ π/2` for every `θ`), `dist_circle_pi_P` (`= 2 − π/2`), `dist_le_two`, `exists_angle_Ioc`, `exitAngle`, `exitAngle_spec` | proved |
| base runs | `radial`, `senderS4`, `senderS3`, `senderS2`, `senderBase`, `receiverBase`; `senderS4_speed` (from `DiskSenderSpeed.senderCurve_dist_le`, i.e. Lemma 11), `senderBase_speed`, `receiverBase_speed`, `senderBase_arc`, `senderBase_P`, `senderBase_meeting`, `receiverBase_arc`, `*_mem` | proved |
| (a) start, speed, disk | `senderRun_speed`, `receiverRun_speed`, `receiverB_speed`, `senderRun_mem`, `receiverRun_mem`, `senderRun_zero`, `receiverRun_zero` | proved |
| (b) deadline | `senderRun_deadline`, `receiverRun_deadline`, `strategy_at_deadline`: both robots are **at the exit at the time `π + 2`**, for every well-formed instance | proved, exact |
| (c) communication | `sender_dev`, `receiver_dev` (geometric form), `deviation_witness` (in the model's `Learns .sr` and `Found`), and the fifth clause of `strategy_admissible` | proved |
| (d) admissibility | `strategy` (`k = 2`, `senders = {0}`, `T = π + 2`, `reports = some hidden`), `strategy_admissible : Admissible Models.axes_disk_two_sr strategy` | proved |
| (e) row | `solver`, `solver_solves`, `solver_cost` (`= π + 2`), **`Georgiou2022Asymmetric_disk_two_sr_upper`** | proved |

The theorems this file reuses are:

* from `DiskSenderReceiver`: `meetingPoint`, `meetingTime`, `travelTime`, `receiverR4` with
  `receiverR4_speedBounded`, `_discovery`, `_meeting` and `_return`, and
  `meetingPoint_exit_distance_closed`;
* from `DiskSenderSpeed`: `senderCurve_dist_le`, `senderCurve_meeting_closed` and
  `meetingPoint_norm_le_one`;
* the clamped `travel` and its lemmas, from `EvacuationDiskTwoWireless.Motion`;
* `speedBounded_concat`, from `EvacuationDiskThreeSector.Motion`;
* `Tour.disk_facts`.

**Deviations from the paper: none of substance.**

* The paper's time-`t` statements become exact positions at the single time `π + 2`. All the
  bounds the paper uses are kept: `θ + 2 ≤ π + 2` in (A), `2 − θ + π/2 ≤ 2 + π/2` and
  `2 + π/2 + π/2` in (B), and `meetingTime t + travelTime t = π + 2` in (C).
* In (A) the paper's sharper `π + 2 sin 1` is not needed. The chord bound `≤ 2` suffices.
* The angle convention `(-π, π]` puts the exit `(-1, 0)` in case (A): the Sender finds it at
  time `π`. The paper's cases overlap there, and either choice works.

## 5. Computer checks

* `LEAN_NUM_THREADS=3 lake build MobilityMatters.Survey.EvacuationRows.DiskSenderReceiverRow`
  ends with `Build completed successfully (9044 jobs)`, exit status 0. The run was repeated
  after a `touch`, and it reports no warning in the new file.
* `#print axioms Georgiou2022Asymmetric_disk_two_sr_upper` is at the end of the file. It gives
  `[propext, Classical.choice, Quot.sound]`.
* The full library was not rebuilt, and `scripts/audit_axioms.lean` was not run. The module
  is not imported by `MobilityMatters.lean` yet.
* No numerical experiment was needed.

## 6. Caveats

* `strategy` is an `abbrev`. This is needed so that `Fin strategy.k` reduces to `Fin 2` for
  numerals and rewriting. It is otherwise an ordinary `SearchStrategy`.
* For an instance whose hidden point is off the circle (not well formed), `exitAngle` falls
  back to `0`. Nothing about such instances is used or claimed.
* The deadline `π + 2` is attained exactly in case (C) (the paper's Claim 9: "the evacuation
  time equals `2 + π`"). This file proves only the upper bound, which is what the row asks.

## 7. What remains open

* The import of the new module into `MobilityMatters.lean`, and the tracker updates: row 24
  of `verify/survey/evacuation-disk.md` and the matching lines of
  `verify/survey/evacuation-tracker.md`. These are the coordinator's, since the brief forbids
  editing them.
* After that, the full build and the axiom audit.
* Mathematically nothing remains for the row. The gap between the lower bound
  `1 + 2π/3 + √3` (row 25) and `π + 2` is the survey's open question (row 26).
