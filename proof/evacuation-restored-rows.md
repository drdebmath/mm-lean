# Evacuation: the rows restored by G7 (11 Nov 2026), implementation lane

Progress log (a session can be cut off; updated as the work goes).

## Inventory and ranking (11 Nov 2026)

Rows (generated statements in `Formalization/Claims.lean`, measure = the deadline `T`):

| rank | row | bound | strategy (source) | cost |
|---|---|---|---|---|
| 1 | `Georgiou2023OptimalCircle_disk_search_crash_0` | `∀ k ≥ 2`, `1 + 2π(1+1)/k` | k robots spread at `2πi/k`, each walks an arc `4π/k`: every point of the circle seen by two distinct robots by `1 + 4π/k`; goal `search` needs one non-faulty finder; no communication | low |
| 1 | `Georgiou2023OptimalCircle_disk_search_byzantine_0` | `∀ k ≥ 2`, `1 + 4π/k` | the same tour (goal `search`, a non-faulty visitor) | low |
| 2 | `Bagheri2019Triangles_triangle_many_wireless_1` | `∀ k ≥ 8`, `1 + √3/3` | [Bagheri2019] Thm 5.2 / [Czyzowicz2015Wireless] (6 robots, `r = 1`): two robots per vertex at `√3/3`, explore the two half-sides; broadcast; extra robots duplicate | medium |
| 2 | `optimal_time_triangle_many_wireless` | upper `∀ k ≥ 8` + lower (proved) | as above | — |
| 3 | `Leonardos2023Symmetric_disk_crash_f2f_0` | `∀ k ≥ 2`, `3 + 4π/k` (`f = 1`) | double cover (1 + 4π/k), all back to the centre (meet at `2 + 4π/k`), a non-faulty finder tells, go (`+1`) | medium |
| 4 | `Czyzowicz2014Evacuating_disk_many_wireless_0` | `∃ C, ∀ k ≥ 1`, `3 + π/k + C k^{-4/3}` | [Czyzowicz2014] A5, simplified (no inward extremal robots): `m = ⌈k^{2/3}⌉` robots on an arc `π - 2s`, the rest on `π + 2s` and then to the centre | high |
| 5 | byzantine wireless / f2f (`3 + 4π/k`, `+ 2 sin(π/k)`) | | the double cover does not identify the exit (two runs with the same messages exist when both candidate points are seen by the same pair); needs [Leonardos2023]'s algorithm | high |
| — | 16 new rows (lower bounds, optimalities) | | the search lower bound `1 + 4π/k` needs a covering-measure argument | high |

## Status

* `EvacuationRows/Broadcast.lean` (new): `Explore k` (exit-independent unit-speed motions),
  `Explore.explore` + `explore_admissible` (any communication, any faults), the wireless
  broadcast `Explore.wireless` + `wireless_admissible` (fault-free wireless), and
  `wRun_reach_of` (a witness time `τ` with every robot within `T - τ` of the exit suffices).
  Builds.
* `EvacuationRows/DiskSpread.lean` (new): the spread exploration `spread k` (to `2πi/k`, then
  counter-clockwise), `spread_double_cover` (two distinct robots by `1 + 4π/k`, `k ≥ 2`);
  **PROVED**: `Georgiou2023OptimalCircle_disk_search_crash_0`,
  `Georgiou2023OptimalCircle_disk_search_byzantine_0` (axioms: propext, Classical.choice,
  Quot.sound).
* `EvacuationRows/TriangleSix.lean` (new): six explorers (two per vertex, each along one side),
  robot `i` runs explorer `i mod 6`; `explorers_close` (two explorers at parameter `t ≤ 1/2` are
  within `1 - t`, via `lineMap_dist_sq` and three vertex cases); **PROVED**
  `Bagheri2019Triangles_triangle_many_wireless_1` and `optimal_time_triangle_many_wireless`
  (upper half for every `k ≥ 6`; lower half `Polygons.optimal_time_triangle_many_wireless_weakened`).
  Axioms clean.
* `EvacuationRows/DiskCrashF2F.lean` (new): double cover until `1 + 4π/k`, back to the centre,
  meet at `2 + 4π/k`, go (`+1`); `CommOkF .crash .f2f` via a non-faulty finder of the run of
  `w` and the meeting at the centre; **PROVED** `Leonardos2023Symmetric_disk_crash_f2f_0`.

### Plans recorded (11 Nov 2026)

* **disk-many-wireless** (simplified A5, without the inward-moving extremal robots): `u = k^{1/3}`,
  `s = √π/u`, `m = ⌈u²⌉` robots split the arc `[0, π - 2s]` (pieces `aα = (π-2s)/m ≤ s²`),
  `n = k - m ≥ u³/2` robots split `[π - 2s, 2π]` (pieces `aβ = (π+2s)/n`) and then walk to the
  centre.  Witness bound `max(3 + aβ, 1 + aα + 2cos s, 2 + aα)`; with `cos s ≤ 1 - s²/2 + 5s⁴/96`
  (`Real.cos_bound`) the first two are `≤ 3 + π/k + (4π+8)/u⁴` for `u ≥ 4`; small `k < 64` use the
  spread broadcast `3 + 2π/k`, and `π/k ≤ (4π+8)k^{-4/3}` there.  `C = 4π + 8`.
* **byzantine-f2f** (`3 + 4π/k + 2 sin(π/k)`, Leonardos Alg. 3): double cover, meet at the
  centre at `M = 2 + 4π/k`, then visit the candidates consistent with the transcript of the
  messages on `[0, M]` (at most two; two candidates lie in one piece of length `2π/k`, so their
  chord is `≤ 2 sin(π/k)`).  Combinatorics: every robot that sees `p` or `q` is in
  `F(v) ∪ F(v')`; three candidates force two faulty robots in one run.
* **byzantine-wireless** (`3 + 4π/k`): needs the provable `(n,1)`-search of
  [Georgiou2023OptimalCircle] (Lemmas 1–3, recursive `x_k`, computer-checked tables for
  `n = 5..8`); with the double cover alone two runs with the same messages exist (both
  candidates seen by the same pair).  Not attempted.
* `EvacuationRows/DiskManyWireless.lean` (new): **PROVED**
  `Czyzowicz2014Evacuating_disk_many_wireless_0` with `C = 4π + 8` (two groups for `k ≥ 64`,
  `many_bound`; spread broadcast below 64).  Axioms clean.
* `EvacuationRows/DiskByzantineF2F.lean` (new): transcript `tr` of the messages on `[0, M]`,
  candidates `Cand` (exits of well-formed instances with that transcript), `cand_pair` (two
  candidates lie in one piece: chord `≤ 2 sin(π/k)`), `cand_triple` (no three); the robots meet
  at `M = 2 + 4π/k` and visit `P1`, then `P2`; **PROVED**
  `Leonardos2023Symmetric_disk_byzantine_f2f_0`.  Axioms clean.
* `EvacuationRows/DiskFaultLower.lean` (new): `FaultFamily` (runs indexed by the exit and the
  silent faulty robot), `fault_grid_bound` (the pair `(exit, faulty robot)` whose first
  non-faulty discovery is **last** gives one run in which every grid exit is reached by two
  distinct robots; `counting_bound` per robot), `lower_of_grid` (`M → ∞`), `family_of` (from
  `CommOkF` with crash faults or silent Byzantine robots, `news_found`).  **PROVED**:
  `lb_Georgiou2023OptimalCircle_disk_{search_crash,search_byzantine,byzantine_wireless,
  byzantine_f2f,crash_f2f}_0` and `optimal_time_disk_search_{crash,byzantine}`.  Axioms clean.
* `EvacuationRows/DiskPairLower.lean` (new; second session, 11 Nov 2026: two `rw`-through-`let`
  errors fixed): `AllFamily`, `antipodal_grid_bound`, `lower_of_pairs`; **PROVED**
  `lb_Czyzowicz2014Evacuating_disk_many_wireless_0` and
  `lb_Czyzowicz2014Evacuating_disk_byzantine_wireless_1` (`3 + π/k`, per team).  Axioms clean.

## Second session (11 Nov 2026): inventory

All eight new modules build (`lake build …DiskPairLower …DiskManyWireless …TriangleSix`, exit
0); the 16 row theorems state `Claims.evacuation.obligation_*` in their own models; `#print
axioms`: propext, Classical.choice, Quot.sound only.  Every tracker edit of the first session is
backed.  Rows 95 and 101 booked.

### Weighted rows: false as generated (second session)

Rows 97, 98, 99 (`line-weighted-*`, `1 + √(2w/(1+w))`), row 29 (its upper half) and row 110
(`disk-weighted-wireless`, `… + w/(w+1)·cos(3π/14)`): `WellFormed` does not constrain the
field `weight` (only the task reads `1 ≤ w.weight →`), the cost is the constant `alg.T`, and
the bound is a function of the instance's weight.  At `weight = -1 - δ`, `2w/(1+w) =
2(1+δ)/δ → ∞` (at `-2` it is `4`, bound `3`), so every `RNeedsAt` row asks `T ≥` an unbounded
quantity of a solving algorithm with finite `T` — **false** (a solver exists: any strategy
meets the task, which is vacuous below weight `1`, e.g. both robots on the same doubling
tour).  The `RClaimAt` upper half (row 29) is also false: at `weight = 0` it asks `T ≤ 1`,
which no algorithm solving the weight-`1` instances meets.  Model gate (assembler: `1 ≤
weight` in `WellFormed` of the goal `weighted`, or the bound as the domain `D`); not
attempted.

### f2f lower bounds `3 + 2π/k - C k⁻²` (rows 96, 103, 105): PROVED

`EvacuationRows/DiskF2FLower.lean` (new): finite form of [Czyzowicz2014Evacuating] Lemma 1 /
Theorem 9 with `C = 4π` and no limit.  `F2FFamily` (runs by exit, `Cone.F2FCausal` in its
weakest reading); `τ = 1 + (2π - 3π/k)/k`.
* `early_antipode`: `F(p) < 3 ⇒ T ≥ F(p) + 2` (cone lemma at `-p`: a diverging robot is
  within `s - 1` of `-p`, the finder of `p` is within `F(p) - s` of `p`).
* `late_late`: `F(p), F(q) ≥ 3 ⇒ T ≥ 3 + |pq|`; `early_count`: a `d`-separated set of exits
  with `F < τ` has at most `k(τ - 1 + d)/d` points (`counting_bound_points` in the run of the
  one found last).
* `main` (`k ≥ 5`): no exit in `[τ, 3)`; grid `Q j` of `M = 16k²` points anchored at a late
  exit; either a late `Q j` with `16k ≤ j ≤ M - 16k`, or late windows `x, y < 16k` on both sides
  and every other grid point early, and `count_contra` (`(M - n - 1 - k)·2 sin(π/M) > 2π -
  3π/k` for `n < 16k`) forces `x + y ≥ 16k`: `T ≥ 3 + 2 sin(π/k) ≥ 3 + 2π/k - 4π/k²`.
* `deadline`: `k ≤ 4` from `DiskPairLower.all_lower`.
Rows: `lb_Czyzowicz2014Evacuating_disk_{many_f2f_0, crash_f2f_1, byzantine_f2f_1}` (faults:
the instances `fInst k p k`, faulty index outside the team).  Axioms clean.  Same-model
solvers: `Sector.Assembled.all_teams_upper`, `DiskCrashF2F…`, `DiskByzantineF2F…`.

### Row 110: machine-checked counterexample

`scratch/restored-refute110.lean` (not part of the library): `¬ obligation_lb_Georgiou2025-
WeightedDisk_disk_weighted_wireless_1` — the solver `DiskLower.weightedSolver` (`T = 1 + 2π/3 +
√3`) solves every instance, and at the well-formed instance `{exitInstance (circlePoint 0) with
weight := -101/100}` the bound is `1 + π/7 + 5 sin(π/7) + 101 cos(3π/14) > 72`.  Compiles with
`lake env lean`.

## Where it stands (end of second session, 11 Nov 2026)

Booked PROVED (all exact, axioms clean): rows 5, 7, 12, 13, 14, 25, 26, 59, 60, 95, 96, 100,
101, 102, 103, 104, 105, 106, 107, 108, 109 of `evacuation-tracker.md`; row 15 of
`evacuation-disk.md`.
Not done:
* row 10 (`disk-byzantine-wireless`, `3 + 4π/k`): [Leonardos2023Symmetric] Thm 3 is the
  exit-identifying `(n,1)`-search of [Georgiou2023OptimalCircle] (Thm 2, `1 + 4π/n`) plus the
  diameter; that search's proof needs Lemmas 1–3, a recursive `x_k` and computer-checked tables
  for `n = 5..8`.  The double cover alone does not identify the exit.
* rows 29, 97, 98, 99, 110: false as generated (unconstrained `weight`), model gate.
Final build: `LEAN_NUM_THREADS=2 lake build` of the nine new modules, exit 0.
