# Evacuation: the remaining STATED rows, proof lane (11 Nov 2026)

Progress log (a session can be cut off; updated as the work goes).

## Inventory (11 Nov 2026)

`site/build_progress.family_rows("evacuation")` over the four trackers (later tables override):
51 proved, 13 restricted, 26 vacuous, **38 STATED**.  All 38 are real statements (none is a
`True` placeholder).  Row numbers are those of `verify/survey/evacuation-tracker.md` (or
`evacuation-disk.md` for the `disk-two-f2f` rows, which have no tracker row).

## Ranking by effort (sources read with `pdftotext`)

| rank | rows | statement | route | effort |
|---|---|---|---|---|
| 1 | 73a `lb_Czyzowicz2017Faulty_disk_three_crash_0` | `RNeeds (1 + 4π/3)` | `DiskFaultLower.fault_lower` (Georgiou Thm 1 at `f = 1`, `k = 3`) — only `fInst_wf` is written for `robots = any`; re-prove it for `robots = three`. Solver: `Tour` (three robots). | low |
| 2 | 86 `Georgiou2023WeightedLine_line_priority_wireless_0` | `RClaim … atMost (1 + √2)` | [Georgiou2023WeightedLine] Thm 6.1 (wireless = Thm 3.2 at `w → ∞`): servant `t`, queen `-(√2-1)t`; servant finds at `x`: queen arrives `(2 + √2 - 1)x = (1+√2)x`; queen finds at `x/(√2-1) = (1+√2)x`. Exact. | low (new line-plan tools) |
| 3 | 87 `Georgiou2023WeightedLine_line_priority_f2f_0` | `RClaim … atMost (2 + √5)` | Thm 6.2: queen `-(√5-2)t`, servant `t`; servant finds at `x`, turns, meets the queen at `M = 2x/(1-r)`, queen goes: `x + 2(1+r)x/(1-r) = (2+√5)x`; queen finds at `(2+√5)x`. Exact. | low |
| 4 | `Czyzowicz2021GroupEvacuation_line_sr_0` | `RClaim … atMost (3 + 2√2)` | [Czyzowicz2021GroupEvacuation] Thm 1: receiver `-t`, sender `(√2-1)t`; sender finds: transmits; receiver finds: chases the sender (meets at `(2+√2)x`), both go: `(3+2√2)x`. Exact. | low |
| 5 | 30 `Georgiou2023WeightedLine_line_weighted_f2f_0` | `Claim … finite` | both robots on the doubling path, stopped at a hit time (`T = 9`). WEAKENED (generated time unconstrained). | low |
| 6 | 97 `lb_…_line_weighted_wireless_0`, 99 `lb_…_line_weighted_f2f_0` | `RNeedsAt` per weight `1 + √(2w/(1+w))` | [Georgiou2023WeightedLine] Thm 3.6, reorganised (see below). Solver: the stopped doubling path (both models). | medium |
| 7 | 29 `Georgiou2023WeightedLine_line_weighted_wireless_0`, 98 `optimal_time_line_weighted_wireless` | `RClaimAt … (1 + √(2w/(1+w)))` | **defective**: the cost of an algorithm is the constant `alg.T`, the bound depends on the weight; one algorithm must have `T ≤ f(1) = 2` and solve the weight-2 instances, which needs `T ≥ f(2) > 2` (row 97's argument). Give the machine-checked negation and the fix. | low after 6 |
| — | 61 `Czyzowicz2017Faulty_disk_three_byzantine_0` (`1+4π/3+√3`), 73 three-crash upper `6.310`, 74 three-byzantine lower `5.947` | | [Czyzowicz2017Faulty] algorithms/adversaries; numeric | high |
| — | 75/76 `line-crash` (`4+2√2`, `5.232`) | | [Czyzowicz2021NearMajority], [Kupavskii2018Lower] | high |
| — | `lb_…_line_sr_0`, `optimal_time_line_sr` (`3+2√2`) | | [Czyzowicz2021GroupEvacuation] Thm 10 (lower) | high |
| — | `lb_Bampas2019Speeds_line_f2f_0`, `lb_Chrobak2015GroupSearch_line_f2f_1`, `optimal_time_line_f2f` (`9`) | | [Bampas2019Speeds] Thm 3.11 | high |
| — | 77–81 `disk-priority-*` | | numeric source algorithms / LP | high |
| — | 82/83 triangle/square two f2f uppers | | Equal-Travel with Detour, numeric | high |
| — | `disk-two-f2f` ×5 | | interior detours, numeric | high |
| — | `lb_…_disk_three_f2f_0` (4.518), `lb_…_disk_three_wireless_0` (4.158) | | Lemma 6 for `k = 3` | high |
| — | 110 `lb_…_disk_weighted_wireless_1` | | LP relaxation of [Georgiou2025WeightedDisk] | high |
| — | 10 `Leonardos2023Symmetric_disk_byzantine_wireless_0` | | skipped (table-checked search) | high |
| — | 69/70/71 `two-exits` | | 69 false as generated (recorded); 70/71 the separation is not fixed | gate |

### The lower bound of row 97, reorganised

`D = (T-1)(1+W)`; `ref` = the motion before any discovery (well defined from `CommOk`: two
runs of the same shape agree until a discovery, and nothing beyond distance `t` is visited
by `t`).  (a) An exit `z`, `|z| ≥ 1`, not visited by `ref` up to `τ`: in its run the robots
are at `ref τ` at `τ`, and each stays at the exit only after `τ + |z - ref_i τ|`, so
`T|z|(1+W) ≥ (1+W)τ + |z - a| + W|z - b|`.  (b) Exits `±(τ+ε)`: `|b(τ)| ≤ (D/W - 1)τ` for
`τ ≥ 1`.  (c) Exits `Z > ` every visited point and `-Z' <` every visited point: the
positions cancel, `(T-1)(Z + Z') ≥ 2τ`.  (d) If the light robot visited `-la` and `ra` by
`τ`, then `τ ≥ la + ra + min(la, ra)`, so `max(ra, B) + max(la, B) ≤ τ + B` with `B` the
heavy robot's extent `≤ max(1, σ⁺τ)`.  Hence `(T-1)(1+σ⁺)τ + (T-1) ≥ 2τ` for every large
`τ`, so `(T-1)(1+σ⁺) ≥ 2`, which gives `T ≥ 1 + √(2W/(1+W))`.  No intermediate-value
argument is needed (the paper's Lemma 3.5 is replaced by (d)).

## Status

* `EvacuationRows/DiskThreeCrashLower.lean` (new, builds): **PROVED** row 73a
  `lb_Czyzowicz2017Faulty_disk_three_crash_0` (`fInst_wf_three`, `family_of_three`,
  `DiskFaultLower.fault_lower` at `k = 3`); non-vacuity `three_crash_nonvacuous` (tour of
  three), `three_crash_smaller_cost` (idle).  Axioms: propext, Classical.choice, Quot.sound.
* `EvacuationRows/LinePlan.lean` (new, builds): `chase`, `follow`, `leg2`, `Lip1`,
  `linePlan`, `linePlan_admissible`, `linePlan_commOk`, `learns_self`, `line_facts`.
* `EvacuationRows/LineRows.lean` (new, builds, no sorry): split plan; **PROVED** row 86
  `Georgiou2023WeightedLine_line_priority_wireless_0` (`1 + √2`), row 87
  `Georgiou2023WeightedLine_line_priority_f2f_0` (`2 + √5`), `Czyzowicz2021GroupEvacuation_line_sr_0`
  (`3 + 2√2`); **PROVED (WEAKENED)** row 30 `Georgiou2023WeightedLine_line_weighted_f2f_0`
  (stopped doubling, ratio 9); `stoppedDoublingWireless` (solver of the wireless weighted
  model); `weighted_wireless_per_weight` (the survey's bound for one weight at a time, exact).
* `EvacuationRows/WeightedLower.lean` (new, builds, no sorry): **PROVED** row 97
  `lb_Georgiou2023WeightedLine_line_weighted_wireless_0` and row 99
  `lb_Georgiou2023WeightedLine_line_weighted_f2f_0` (`lower`, the argument above; only the
  found clause of `CommOk` is read, `hyp_of`); non-vacuity `weighted_nonvacuous`.
  Rows 29 and 98: **false as generated**, machine-checked
  (`not_Georgiou2023WeightedLine_line_weighted_wireless_0`, `not_optimal_time_line_weighted_wireless`);
  the per-weight form is proved (`weighted_wireless_rclaim_per_weight`).

## Where it stands (end of session, 11 Nov 2026)

Booked: **PROVED** rows 73a (and `evacuation-disk.md` row 18, same obligation), 27/86, 28/87,
97, 99, `evacuation-line.md` row 13 (`Czyzowicz2021GroupEvacuation_line_sr_0`);
**PROVED (WEAKENED)** row 30.  Rows 29 and 98 stay STATED ONLY with the machine-checked
negation and the fix.  `site/build_progress.family_rows("evacuation")`: 57 proved,
14 restricted, 26 vacuous, **31 stated** (was 51 / 13 / 26 / 38).

**The defect of rows 29/98 and its fix.**  `RClaimAt M … (fun _ => True) f` asks one algorithm
for every weight, and the assembled measure of an algorithm is the constant `alg.T`
(`taskMeasure`), while `f` depends on the weight; so `T ≤ f(1) = 2` and the weight-2 instances
need `T ≥ f(2) > 2`.  The source's algorithm depends on the known weight.  Fix: generate the
upper bound per weight, `∀ W ≥ 1, RClaimAt M … (fun w => M.realParam .weight w = W) f` (proved:
`WeightedLower.weighted_wireless_rclaim_per_weight`), or give `SearchStrategy` a weight-indexed
measure read by `taskMeasure`/`taskDeadline` for the goal `weighted` (as `raysBound`).  The
lower bounds (rows 97, 99) are per weight already and are proved as generated.

**Not done** (reasons in the ranking table): row 10 (skipped); 61 (three Byzantine, the
source's case analysis of disputed claims under the generated Byzantine `CommOkF`); 73, 74;
75/76 (`line-crash`; note: the generated `4 + 2√2` is the limit `f → ∞` of
[Czyzowicz2021NearMajority], above the source's `≈ 7.437` for `(3,1)`, so row 75 is not expected
to hold for the generated team of three, but this was not checked); `line-sr` lower and
optimality ([Czyzowicz2021GroupEvacuation] Thm 10 needs the `limsup` rates `µ` and Lemmas 26/29,
and the face-to-face bound 9 for one case); `line-f2f` lower bounds (Bampas Thm 3.11);
`disk-priority-*`, triangle/square two-robot f2f uppers, `disk-two-f2f` (numeric source
algorithms); disk three-robot lower bounds; row 110 (LP); `two-exits` rows (gated).

**Imports to add to `MobilityMatters.lean`** (not edited here):
`import MobilityMatters.Survey.EvacuationRows.DiskThreeCrashLower` and
`import MobilityMatters.Survey.EvacuationRows.WeightedLower` (imports `LineRows`, `LinePlan`).

**Checks.** `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.EvacuationRows.LineRows
MobilityMatters.Survey.EvacuationRows.WeightedLower MobilityMatters.Survey.EvacuationRows.DiskThreeCrashLower`
(exit 0).  No `sorry`, no `native_decide`; `#print axioms` of every row theorem, the
non-vacuity witnesses and the negations: `propext`, `Classical.choice`, `Quot.sound`.
