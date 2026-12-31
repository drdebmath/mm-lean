module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpTwo
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with links and rungs `2 ^ min(j, n - j)`, a rule with thresholds, `ϑ ≤ 3`

Hub task #7902 (continues `EstimatesFanAboveHumpTwo`, #7885), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task** (where the rule of #7885 fails with shorter second links) is a computation, see below.
**Item (2)** (second links in `(0, 2 ^ min(j, n - j)]` for some `ϑ > 56/25`) **is not proved**.  Only second links of at least `ϑ/3` times the full size are covered (Result 3).
**Item (3) is proved for `ϑ ≤ 3`**, so for the explicit value `ϑ = 3` in `(14/5, 941/251)`: full-size links, ratio at most `199/100` for every length.  It is not proved for `3 < ϑ < 941/251`.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  The size of column `i` and of gap `i` is `2 ^ min(i, n - i)`.

1. `fanAboveHumpShort_ratio`.  Let `n ≥ 1`, `ϑ ≥ 1`, `μ > 0`, `κ ϑ ≤ 3`.  The lower end of each rung and of **both** side links of each gap lies between `μ` and `κ μ` times its size; upper ends are `ϑ` times the lower ends; `s`, `t` are any two different nodes.
   Then the rule `fanAboveLastRule (199/100)`, which follows an online plan with ratio `199/100` if there is one, explores the graph and has ratio at most `199/100` for all weights; such a plan is the one below.  The bound does not depend on the length.
2. `fanAboveHumpShort_below`: with all lower ends equal to the sizes this holds for all `2 < ϑ ≤ 3`, and `199/100 = min(ϑ, 2) - 1/100`.
3. `fanAboveHumpShort_second`: for `2 < ϑ ≤ 3` the same if the rungs and one side link of each gap have the full size and the other side link, on any side, has a lower end between `ϑ/3` times the size and the size.  At `ϑ = 12/5` these are second links in `[4/5, 1]` times the size.  This is Result 1 with `μ = ϑ/3`, `κ = 3/ϑ`; it says nothing about much shorter links.

`EstimatesFanAboveHumpTwo` had `κ ϑ ≤ 14/5` and `μ = 1`.

## The rule

As in `EstimatesFanAboveHumpTwo` the robot makes a round trip from `s` over the first column, then finishes column after column, and ends with a round trip over the last column; `x > y` is read from the other end.  `D` is the way back between the two nodes of a finished column.  New are the **thresholds**.  They are arbitrary in the plan (`fanAboveHumpShort_plan`), and chosen as follows; `size` is that of the column the robot enters.

* **A gap before column `y`** (`fanAboveHumpShortGo`, `fanAboveHumpShortOwn`): the robot goes back to the other node and crosses there only if this is cheaper by more than a threshold.
  If the ladder is read in its own direction, the threshold is `1/2` size for the columns `i + 1 < n / 2` (whole part), and `0` for the others.
  If it is read from the other end, it is `0`, except at the column `i + 1 = n / 2`: there it is `1` size if `n` is even and `t` lies in the next column, and `-1/2` size if not.
* **The gap before column `y`** (`fanAboveHumpShortStop`, `fanAboveHumpShortHold`): the robot goes to the node opposite `t`, unless this costs more than `3` sizes more than the way to `t`; if `y` is the last column, `3/2` sizes.
* **`x = y`**: the rule of `EstimatesFanAboveHumpTwo` (`fanAboveHumpTwo_loop_plan`).

## Proof

The proof has the form of `EstimatesFanAboveHumpTwo`: potentials that are linear in the size, in `D` and in `max (D - 2 size) 0`, by induction over the columns (`fanAboveHumpShort_rest`, `fanAboveHumpShort_tail`, `fanAboveHumpShort_trips`), and one linear inequality for each kind of gap, checked by the kernel with integer multipliers.  What differs:

*Zones.*  A column has one of `14` zones (`fanAboveHumpShortZone`): its distance from the nearer end up to `4`, on which side of the middle it lies, and whether it is the middle one, right before it, or the last one.
There are four tables of potentials: two directions, and whether `t` lies right behind the middle column of a ladder with even `n`.
*From short ladders to all ladders.*  Each gap of any ladder has the same type, zones and threshold as a gap of a ladder with fewer than `20` gaps (`fanAboveHumpShort_short`).  So it is enough that the lists of cases contain all gaps of those (`fanAboveHumpShort_fits_small`).  This replaces the case analysis of the earlier file.
*The scale `μ`.*  All inequalities are homogeneous, so a common factor of the sizes changes nothing.
The potentials and multipliers were found by a linear program outside Lean; the proof does not rest on it.

## By computation (no theorem rests on this)

Local Python and C++, about 60 CPU-minutes for all searches of this task by estimate; this is more than the 30 that the task allows.

* **Item (1): where the rule of #7885 fails at `ϑ = 51/20` with a shorter second link.**  Local search over the weights; each ratio was evaluated for explicit weights, so it is attained, but the worst case may be larger.
  It fails already for `n = 1`: `s = (true, 1)`, `t = (false, 0)`, rungs `1` and `2.55`, side links `0.625` (lower end `1/2`) and `1`.  The rule pays `7.1`, the best tour `3.25`, ratio `2.18`.
  Worst found for `n = 1, 2, 3, 4`: with the factor `1/2` for the shorter link `2.18`, `2.21`, `2.18`, `2.40`; with `0.001` it is `3.00`, `2.81`, `3.18`, `3.66`.
  The rule of this file fails there too (`2.02` for `n = 1`, `2.21` for `n = 2`, factor `1/2`).
* **Why, and what a better rule does.**  If one row of links is nearly free, the other row has weights equal to the way back `D`, and the rungs are dear, then a rule that finishes each column pays the way back twice for each gap, and a tour that walks along both rows pays the row once.
  So a rule for very short second links has to leave a column unfinished and follow the row; other thresholds do not seem to help.  No such rule is given here.
  Rules that see the weights reach `1.451` for `n ≤ 2` at `ϑ = 51/20` (a value from #7885, with weights at the two ends only, so a lower estimate).
* **`ϑ = 3`, full-size links.**  The rule of #7885 has ratio `2.05` for `n = 4` (`s = (true, 4)`, `t = (true, 1)`); for the rule here the same search found at most `1.95` for `n ≤ 5`.
* **Beyond `ϑ = 3`.**  On a grid of weights, for `n = 6`, read from the other end, no thresholds of the kind used here were found that work at `ϑ = 16/5` for `t` in the last column.  With choices that depend on all of `D` and the two links, and on `s` and `t`, the same recursion found ratios below `199/100` at `ϑ = 13/4` (`n = 7`, all `s`, `t`), but not for all `s`, `t` at `ϑ = 7/2`.  Neither is a proof.

## Status

"Ladder" means `RungsLadder`; "near" means `FanAboveHumpShortNear`: all rungs and side links between `μ` and `3 μ` times their sizes, `μ ≥ 0`; "numbers" means `FanAboveHumpShortWeights`, the same for real numbers together with the recursion of the way back; "passages" means `FanAboveHumpTwoTours`.

| source | Lean | status |
|---|---|---|
| (none) boxes | `fanAboveHumpShortTop`, `FanAboveHumpShortBox`; `fanAboveHumpShort_top` | DEFINED; PROVED (hypotheses: sizes `≥ 0` and the box) |
| (none) tables | `fanAboveHumpShortMults`, `fanAboveHumpShortPots`, `fanAboveHumpShortTails`, `fanAboveHumpShortLefts`, `fanAboveHumpShortPot`, `fanAboveHumpShortTail`, `fanAboveHumpShortLeft`, `fanAboveHumpShortSteps`, `fanAboveHumpShortLasts`, `fanAboveHumpShortRounds`, `fanAboveHumpShortFirsts` | DEFINED |
| (none) one check | `fanAboveHumpShortHolds`; `fanAboveHumpShort_holds` | DEFINED; PROVED (hypotheses: the check, sizes `≥ 0`, the box, three conditions with value `≥ 0`) |
| (none) the forms that are checked | `fanAboveHumpShortVal`, `fanAboveHumpShortStep`, `fanAboveHumpShortLast`, `fanAboveHumpShortRound`, `fanAboveHumpShortTrip`, `fanAboveHumpShortStart`, `fanAboveHumpShortZero`, `fanAboveHumpShortPair` | DEFINED |
| (none) **the finite checks** | `fanAboveHumpShort_step_ok`, `fanAboveHumpShort_last_ok`, `fanAboveHumpShort_round_ok`, `fanAboveHumpShort_trip_ok`, `fanAboveHumpShort_start_ok`, `fanAboveHumpShort_zero_ok`, `fanAboveHumpShort_pair_ok`, `fanAboveHumpShort_first_ok`, `fanAboveHumpShort_first_left` | PROVED (finite, by the kernel; at most two passages of each link) |
| (none) zones, types of gaps, thresholds in half sizes | `fanAboveHumpShortZone`, `fanAboveHumpShortKind`, `fanAboveHumpShortLean`, `fanAboveHumpShortFits` | DEFINED |
| (none) **the lists cover all gaps of all ladders** | `fanAboveHumpShort_fits_small`, `fanAboveHumpShort_short`, `fanAboveHumpShort_fits`, `fanAboveHumpShort_zone_last`, `fanAboveHumpShort_zone_zero`, `fanAboveHumpShort_type` | PROVED (the first by the kernel, `K < 20`; hypothesis of the others: gap `i < K`; for `fanAboveHumpShort_zone_zero` `K > 0`; `fanAboveHumpShort_zone_last` has none) |
| (none) values of the forms | `FanAboveHumpShortAt`; `fanAboveHumpShort_val`, `FanAboveHumpShortAt.box`, `FanAboveHumpShortAt.flat` | DEFINED; PROVED (hypotheses: `D` on the right side of the kink; for the last two `FanAboveHumpShortAt`) |
| (none) one gap, for real weights | `fanAboveHumpShort_step`, `fanAboveHumpShort_last`, `fanAboveHumpShort_round`, `fanAboveHumpShort_trip`, `fanAboveHumpShort_start`, `fanAboveHumpShort_pair`, `fanAboveHumpShort_zero` | PROVED (hypotheses: gap in the list of its kind, at most two passages, an allowed move, `FanAboveHumpShortAt`; for the first two the choice of the robot; at the last column joined and right parity; for start and pair `D` at most the rung and at most the way over the gap; for the last one only `D` between one and three times the size) |
| (none) weights of a ladder, what the robot pays | `FanAboveHumpShortWeights`, `fanAboveHumpShortGo`, `fanAboveHumpShortStop`, `fanAboveHumpShortRest`, `fanAboveHumpShortOwn`, `fanAboveHumpShortHold` | DEFINED |
| (none) sizes, bounds of the way back, one gap, first column | `FanAboveHumpShortWeights.type`, `FanAboveHumpShortWeights.back`, `FanAboveHumpShortWeights.next`, `FanAboveHumpShortWeights.gap`, `FanAboveHumpShortWeights.start` | PROVED (hypotheses: numbers; column `≤ K` or gap `< K`) |
| (none) **potentials along the ladder** | `fanAboveHumpShort_tail`, `fanAboveHumpShort_rest`, `fanAboveHumpShort_trips_zero`, `fanAboveHumpShort_trips` | PROVED (hypotheses: numbers, at most two passages, the tour joined and of right parity from there on, or up to there; for the third only numbers, at most two passages of each rung, `K > 0`) |
| (none) **the price of the rule against a tour** | `fanAboveHumpShort_total`, `fanAboveHumpShort_loop` | PROVED (hypotheses: numbers, passages; `x < y ≤ K`; or `x = y ≤ K`, `K > 0`, direction `false`) |
| (none) **the plan with any thresholds** | `fanAboveHumpShortPrice`; `fanAboveHumpShort_plan`, `fanAboveHumpShort_ahead_plan` | DEFINED; PROVED (hypotheses: ladder, `y ≤ K`) |
| (none) near ladders | `FanAboveHumpShortNear`; `FanAboveHumpShortNear.weights`, `FanAboveHumpShortNear.turn` | DEFINED; PROVED (hypotheses: near) |
| (none) **the plan has ratio `199/100`** | `fanAboveHumpShort_before`, `fanAboveHumpShort_beside`, `fanAboveHumpShort_any` | PROVED (hypotheses: ladder, weights `≥ 0`, near; `x < y ≤ K`; or one column, `K > 0`; or any two different nodes, `K > 0`) |
| (none) **the ratio for every length** (item (3), `ϑ ≤ 3`) | `fanAboveHumpShort_ratio` | PROVED (hypotheses: `n ≥ 1`, `μ > 0`, `θ ≥ 1`, `κ θ ≤ 3`, lower ends of all rungs and of both side links in `[μ, κ μ]` times their sizes, `x, y ≤ n`, two different nodes) |
| (none) **`2 < ϑ ≤ 3`, lower ends equal to the sizes** | `fanAboveHumpShort_below` | PROVED (hypotheses: `n ≥ 1`, `2 < θ ≤ 3`, `x, y ≤ n`, two different nodes) |
| (none) `2 < ϑ ≤ 3`, second links a little shorter | `fanAboveHumpShort_second` | PROVED (hypotheses: `n ≥ 1`, `2 < θ ≤ 3`, rungs and one side link equal to their sizes, the other one in `[θ/3, 1]` times the size, `x, y ≤ n`, two different nodes) |
| (none) second links in `(0, 2 ^ min(j, n - j)]` for some `ϑ > 56/25` (item (2)) | none | NOT STATED: no rule proved, and no lower bound |
| (none) full-size links, `3 < ϑ < 941/251` (rest of item (3)) | none | NOT STATED: no rule proved, and no lower bound |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **A second side link shorter than `ϑ/3` times its size, for `56/25 < ϑ < 941/251`** (item (2)); for `ϑ > 3` a second link shorter than its size at all.  Neither a rule with ratio below `2` for all lengths nor a lower bound.  The rules here and in `EstimatesFanAboveHumpTwo` fail for the factor `1/2` at `ϑ = 51/20` by the computation above; fixed walks fail for `ϑ ≥ 51/20` (`fanAboveHumpLook_three_blind`).
2. **`3 < ϑ < 941/251` for these ladders**, also with equal side links: no rule for all lengths, and no lower bound.
3. **Lower ends that differ by more than the factor `3/ϑ`** relative to the sizes, on rungs or side links.
4. **A lower bound for every rule** at some `ϑ < 941/251`.
5. **Whether a fixed walk is enough** for equal side links and `56/25 < ϑ ≤ 3`: not known here.
6. **Factors other than `2`** (`q ^ min(j, n - j)`, `q ≠ 2`).
7. The case `s = t`, and the ladder with one column (`n = 0`).
8. The constant `199/100` is not optimised.
9. The growing ladder (task #7871); graphs that are not ladders; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpShort
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesComplete
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesSparse
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesRungs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesOpposite
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLongRungs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesShortSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGate
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTwoGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanManyGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanHubs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanChange
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanWays
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanApart
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanEnds
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanMany
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanShared
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLight
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanSizes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLong
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGrow
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanMiddle
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanVary
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanStates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanBell
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAbove
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHump
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLook
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpTwo

/-! ## The finite check for weights up to three times the sizes -/

section Numbers

/-- The largest value of a linear form if `D`, `F`, `G`, `R` lie between `d₁`, `d₂`; `2 g`, `6 g`; `2 g`, `6 g`; `2 s`, `6 s` units. -/
def fanAboveHumpShortTop (x : FanAboveHumpTwoLin) (d₁ d₂ g s : ℤ) : ℤ :=
  x.k + max (x.d * d₁) (x.d * d₂) + (max (x.f * 2) (x.f * 6) + max (x.g * 2) (x.g * 6)) * g + max (x.r * 2) (x.r * 6) * s

/-- **The box of a cell**: where the variables lie. -/
structure FanAboveHumpShortBox (d₁ d₂ g s : ℤ) (u D F G R : ℝ) : Prop where
  u0 : 0 ≤ u
  d1 : d₁ * u ≤ D
  d2 : D ≤ d₂ * u
  f1 : 2 * g * u ≤ F
  f2 : F ≤ 6 * g * u
  g1 : 2 * g * u ≤ G
  g2 : G ≤ 6 * g * u
  r1 : 2 * s * u ≤ R
  r2 : R ≤ 6 * s * u

/-- A linear form is at most its largest value. -/
theorem fanAboveHumpShort_top (x : FanAboveHumpTwoLin) {d₁ d₂ g s : ℤ} {u D F G R : ℝ} (g0 : 0 ≤ g) (s0 : 0 ≤ s) (b : FanAboveHumpShortBox d₁ d₂ g s u D F G R) : x.ev u D F G R ≤ fanAboveHumpShortTop x d₁ d₂ g s * u := by
  have gu : 0 ≤ (g : ℝ) * u := mul_nonneg (by exact_mod_cast g0) b.u0
  have su : 0 ≤ (s : ℝ) * u := mul_nonneg (by exact_mod_cast s0) b.u0
  have a1 := fanAboveHumpTwo_one (a := x.d) b.d1 b.d2 b.u0
  have a2 := fanAboveHumpTwo_one (a := x.f) (p := 2) (q := 6) (X := F) (by push_cast; linarith [b.f1]) (by push_cast; linarith [b.f2]) gu
  have a3 := fanAboveHumpTwo_one (a := x.g) (p := 2) (q := 6) (X := G) (by push_cast; linarith [b.g1]) (by push_cast; linarith [b.g2]) gu
  have a4 := fanAboveHumpTwo_one (a := x.r) (p := 2) (q := 6) (X := R) (by push_cast; linarith [b.r1]) (by push_cast; linarith [b.r2]) su
  unfold FanAboveHumpTwoLin.ev fanAboveHumpShortTop
  push_cast at a1 a2 a3 a4 ⊢
  linarith

/-- The multipliers that are tried, in units of `1/1000`. -/
def fanAboveHumpShortMults : List (ℤ × ℤ × ℤ) := [(0, 0, 0), (0, 4300, 0), (2000, 0, 0), (4000, 4000, 0), (0, 990, 0), (0, 0, 2000), (1000, 0, 0), (0, 1990, 0), (0, 8650, 0), (3980, 0, 970), (0, 0, 1000), (2000, 9000, 0), (1000, 2000, 0), (0, 0, 3350), (1990, 0, 1980), (1000, 0, 900), (2000, 1450, 0), (0, 2650, 0), (0, 0, 250), (2000, 5000, 0), (4000, 0, 0), (0, 6500, 0), (0, 0, 2500), (0, 500, 0), (1490, 490, 0), (0, 0, 3500), (0, 0, 3250), (0, 3400, 0), (0, 0, 700), (1000, 1000, 0), (2000, 0, 3000), (2030, 1940, 0), (1000, 0, 2500), (1000, 6500, 0), (0, 650, 0), (0, 4700, 0), (0, 1260, 0), (500, 0, 200), (4000, 500, 0), (1000, 0, 550), (0, 0, 2400), (0, 4100, 0), (0, 2150, 0), (0, 3250, 0), (0, 350, 0), (1500, 550, 0), (0, 750, 0), (1000, 0, 2000), (1500, 1000, 0), (3950, 0, 0), (0, 0, 100000), (0, 10000, 0), (6300, 100, 0), (0, 1850, 0), (0, 2400, 0), (1010, 970, 0), (0, 0, 600), (1000, 0, 600), (0, 1100, 0), (1000, 2750, 0), (2000, 3200, 0), (0, 3600, 0), (750, 0, 0), (250, 0, 0), (1000, 0, 1000), (0, 1750, 0), (1500, 0, 0), (1000, 1950, 0), (0, 1150, 0), (0, 450, 0), (0, 1900, 0), (1200, 1150, 0), (0, 2500, 0), (1000, 0, 250)]

/-- **The potentials**, in units of `1/1000`: for each zone (rows) and state (columns, `3 * odd + even`) the numbers `a`, `b`, `c` of `a s + b D + c max(D - 2 s, 0)`.  The first argument is the direction, the second one says whether `t` lies in the column right behind the middle one.  The entry `(90000, 0, 0)` belongs to cases that do not occur. -/
def fanAboveHumpShortPots : Bool → Bool → List (List (ℤ × ℤ × ℤ))
  | false, false => [[(1942, -2980, 3960), (90000, 0, 0), (1942, 1000, 3960), (90000, 0, 0), (90000, 0, 0), (-38, 990, 0)],
    [(1447, -1495, 1485), (1480, -22, -978), (1457, -10, 0), (1447, -1500, 1500), (467, -1010, 1010), (1490, -27, 17)],
    [(1194, -2000, 2000), (2184, -1495, 1485), (-841, 763, -773), (2932, -3743, 5485), (5932, -5242, 9475), (-1987, 1086, -96)],
    [(437, -1500, 1500), (-3801, 995, -1005), (922, -495, 485), (-563, -1000, 0), (4679, -4616, 8227), (1922, -995, 985)],
    [(3400, -4958, 7915), (4895, -5705, 10400), (932, -505, 505), (3538, -5101, 8203), (6791, -6728, 11571), (1432, -1000, 1990)],
    [(-6414, 1498, -2498), (78, -2498, 2995), (-1454, 1007, -17), (588, -3008, 4015), (588, -3008, 4015), (588, -1018, 4015)],
    [(-615, -2026, 2053), (-615, -2026, 2053), (-1642, 990, -298), (358, -3000, 4000), (358, -3000, 4000), (-3662, 2000, -1010)],
    [(-426, -2306, 2612), (-6539, 1000, -1194), (-1773, 1000, -10), (247, -3000, 4000), (585, -3169, 4337), (-1733, 990, 0)],
    [(-5224, 0, 0), (-241, -2491, 2982), (-1818, 1000, 36), (293, -3046, 3046), (-8012, 2214, -3214), (333, -1076, 4131)],
    [(-90000, -90000, -90000), (-90000, -90000, -90000), (-90000, -90000, -90000), (-90000, -90000, -90000), (-90000, -90000, -90000), (-90000, -90000, -90000)],
    [(4030, -4836, 7672), (1689, -1000, 0), (2020, -841, 1177), (4020, -4831, 7662), (7020, -6331, 11652), (4030, -2846, 5682)],
    [(3389, -4571, 7141), (4131, -4942, 8874), (1379, -576, 896), (3379, -4566, 7131), (5879, -5816, 9748), (3389, -2581, 4901)],
    [(-563, -1000, 0), (1991, -3858, 6705), (214, -16, 6), (-563, -1000, 0), (2214, -4006, 6928), (2066, -1942, 3932)]]
  | true, false => [[(2820, -3860, 5720), (90000, 0, 0), (-40, 2980, 0), (90000, 0, 0), (90000, 0, 0), (-40, 990, 0)],
    [(2708, -2262, 2525), (1448, 0, -958), (945, 990, -995), (1193, -1248, 742), (4807, -3307, 4615), (2450, -15, 15)],
    [(2648, -2718, 3436), (7168, -4978, 8812), (1015, 906, -722), (2638, -2708, 3416), (8861, -5819, 9639), (930, 990, -989)],
    [(2738, -2763, 3526), (3561, -1000, -3349), (975, 990, -540), (975, -1000, 0), (3556, -1000, -3334), (975, 990, -582)],
    [(3668, -3693, 5386), (3561, -1000, 0), (1491, 474, 469), (2356, -2381, 2762), (3556, -1000, 0), (2950, -990, 2925)],
    [(4181, -3305, 4611), (1570, -2000, 2000), (2921, -1181, 3476), (750, -1000, 0), (2441, -2691, 3381), (2565, -1005, 3990)],
    [(-2837, 768, -1151), (2314, -2000, 2000), (2045, -562, 1936), (-2160, 0, 0), (-2160, 0, 0), (4125, -1821, 5189)],
    [(2587, -2198, 2397), (2437, -2124, 2247), (1424, -222, 1611), (1389, -1000, -177), (2212, -2000, 2000), (4406, -2102, 5795)],
    [(-1839, 0, 228), (-1839, 0, 153), (1239, 0, 1130), (2566, -2177, 2354), (-1788, 0, 0), (239, 0, 3656)],
    [(-90000, -90000, -90000), (-90000, -90000, -90000), (-90000, -90000, -90000), (-90000, -90000, -90000), (-90000, -90000, -90000), (-90000, -90000, -90000)],
    [(930, -1000, 0), (6450, -4260, 7376), (3920, -1500, 3740), (3020, -2590, 3181), (8243, -5202, 8403), (930, 990, -989)],
    [(-3025, 1000, -2000), (7147, -4586, 7172), (3860, -1440, 3842), (2648, -2218, 2481), (6900, -4344, 6688), (3728, -1763, 4466)],
    [(1161, -1000, 0), (7333, -4586, 7172), (1450, 990, -1985), (1450, -1000, 0), (5970, -3879, 5758), (4062, -1912, 4102)]]
  | true, true => [[(862, -2000, 2000), (90000, 0, 0), (1842, 1000, 3960), (90000, 0, 0), (90000, 0, 0), (164, 687, 605)],
    [(-2653, 1000, -2000), (4450, -3052, 6103), (2680, 151, -464), (2842, -2000, 2000), (3332, -1000, 0), (2270, 67, -67)],
    [(4756, -5000, 8000), (9526, -7385, 13950), (736, 1000, -634), (6736, -6980, 11960), (13372, -10298, 18596), (1089, 657, 85)],
    [(5188, -5216, 8432), (1289, -1000, -3533), (972, 990, -840), (7168, -7196, 12392), (2279, -1000, 0), (972, 990, -673)],
    [(8952, -8980, 15960), (9586, -9297, 16594), (952, 1000, -850), (972, -1000, 0), (9566, -8287, 14574), (972, 990, -673)],
    [(90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0)],
    [(90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0)],
    [(90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0)],
    [(90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0)],
    [(3025, -2678, 3357), (5128, -3730, 7460), (3005, -1173, 3185), (2525, -2683, 3367), (7505, -5173, 8347), (4020, -1683, 3433)],
    [(2412, -2000, 2000), (5869, -3728, 6638), (1590, -344, 2544), (1590, -2334, 2667), (9226, -6152, 10304), (5892, -3490, 7724)],
    [(2289, -2000, 2000), (2289, -2000, 2000), (1779, -500, 2824), (-4701, 1495, -2495), (5759, -4480, 6960), (5769, -3490, 7970)],
    [(2566, -2170, 2339), (2566, -2170, 2339), (2056, -670, 3319), (2056, -2660, 3319), (2056, -2660, 3319), (1397, 990, -990)]]
  | false, true => [[(1922, -2960, 3920), (90000, 0, 0), (-38, 2980, 0), (90000, 0, 0), (90000, 0, 0), (-38, 990, 0)],
    [(1457, -1505, 1505), (4470, -3011, 6023), (1487, -30, 30), (1942, -1995, 2985), (982, -1515, 2505), (1959, -495, 1485)],
    [(2134, -2429, 3114), (3609, -3167, 5323), (1419, -239, 239), (190, -1000, 0), (5180, -4490, 7975), (-997, 591, 399)],
    [(-3719, 995, -1990), (859, -1293, 1283), (932, -338, 338), (-5204, 1404, -2404), (4008, -3904, 6803), (2927, -1664, 2654)],
    [(8927, -9654, 17311), (9513, -9947, 18591), (3589, -2995, 5652), (5589, -6985, 11970), (8589, -8485, 15965), (2927, -1664, 2654)],
    [(90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0)],
    [(90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0)],
    [(90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0)],
    [(90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0), (90000, 0, 0)],
    [(4822, -4870, 8234), (7835, -6376, 11741), (1986, -529, 1027), (6322, -5875, 10244), (4362, -4895, 9264), (4375, -2911, 5786)],
    [(3048, -3858, 5716), (5553, -5111, 9211), (2548, -1368, 2497), (4538, -5348, 8696), (7538, -6848, 12439), (4538, -3358, 6477)],
    [(2932, -3986, 5972), (4171, -4605, 8201), (2432, -1496, 2604), (-54, -1000, 0), (6737, -6633, 11719), (4422, -3486, 6584)],
    [(-224, -2500, 3000), (-1724, -1000, 990), (-2724, 990, 10), (1266, -3990, 5980), (-734, -2990, 5970), (1266, -2000, 4990)]]

/-- The same for the round trip behind `t`, in units of the size of the column: for each zone the five states. -/
def fanAboveHumpShortTails : Bool → List (List ℤ)
  | false => [[-8935, -8935, -2955, -2965, -2965], [-10418, -10418, -4438, -4448, -4448], [-11159, -11159, -5179, -5189, -5189], [-21054, -21054, -15074, -13094, -13094], [-11529, -11529, -5549, -5559, -5559], [-7448, -7448, -1468, -2472, -2472], [-8189, -8189, -2209, -3214, -3214], [-8559, -8559, -2579, -3584, -3584], [-8745, -8745, -2765, -3770, -3770], [-7448, -7448, -1468, -2472, -2472], [-8189, -8189, -2209, -3214, -3214], [-8559, -8559, -2579, -3584, -3584], [-8745, -8745, -2765, -3770, -3770]]
  | true => [[-8935, -8935, -2955, -2965, -2965], [-9428, -9428, -3448, -3458, -3458], [-9674, -9674, -3694, -3704, -3704], [-23549, -23549, -11589, -11609, -11609], [-9797, -9797, -3817, -3827, -3827], [-4468, -4468, -1478, -1482, -1482], [-4714, -4714, -1724, -1729, -1729], [-4837, -4837, -1847, -1852, -1852], [-4898, -4898, -1908, -1913, -1913], [-4468, -4468, -1478, -1482, -1482], [-4714, -4714, -1724, -1729, -1729], [-4837, -4837, -1847, -1852, -1852], [-4898, -4898, -1908, -1913, -1913]]

/-- The same for the round trip before `s`. -/
def fanAboveHumpShortLefts : Bool → List (List ℤ)
  | false => [[3005, -90000, -2975, -90000, -985], [-1475, -1475, -3470, -45988, -1480], [-1722, -3715, -3718, -23981, -1728], [-1846, -3839, -3841, -1975, -1851], [-1846, -3839, -3841, -1975, -1851], [-3445, -7430, -5445, -27665, -3455], [-3692, -7678, -5692, -11855, -3702], [-3816, -7801, -5816, -3950, -3826], [-3816, -7801, -5816, -3950, -3826], [-1475, -1475, -3470, -45988, -1480], [-1722, -3715, -3718, -23981, -1728], [-1846, -3839, -3841, -12978, -1851], [-1908, -3901, -3903, -1975, -1913]]
  | true => [[3005, -90000, -2975, -90000, -985], [-1465, -4455, -4460, -46978, -2470], [-2208, -6690, -5202, -25466, -3212], [-2579, -7061, -5574, -3955, -3584], [-2579, -7061, -5574, -3955, -3584], [-4435, -7420, -6435, -29645, -4445], [-5178, -8162, -7178, -13835, -5188], [-5549, -8534, -7549, -5930, -5559], [-5549, -8534, -7549, -5930, -5559], [-1465, -4455, -4460, -46978, -2470], [-2208, -6690, -5202, -25466, -3212], [-2579, -7061, -5574, -14711, -3584], [-2764, -7247, -5759, -3955, -3769]]

/-- **The test of a cell**: is `x ≤ 0` where `h₁, h₂, h₃ ≥ 0`?  One of the multipliers must show it. -/
def fanAboveHumpShortHolds (x h₁ h₂ h₃ : FanAboveHumpTwoLin) (d₁ d₂ g s : ℤ) : Bool :=
  fanAboveHumpShortMults.any fun l => decide (fanAboveHumpShortTop (((x.plus l.1 h₁).plus l.2.1 h₂).plus l.2.2 h₃) d₁ d₂ g s ≤ 0) && (decide (0 ≤ l.1) && decide (0 ≤ l.2.1) && decide (0 ≤ l.2.2))

/-- The test is right. -/
theorem fanAboveHumpShort_holds {x h₁ h₂ h₃ : FanAboveHumpTwoLin} {d₁ d₂ g s : ℤ} (h : fanAboveHumpShortHolds x h₁ h₂ h₃ d₁ d₂ g s = true) {u D F G R : ℝ} (g0 : 0 ≤ g) (s0 : 0 ≤ s) (b : FanAboveHumpShortBox d₁ d₂ g s u D F G R)
    (e1 : 0 ≤ h₁.ev u D F G R) (e2 : 0 ≤ h₂.ev u D F G R) (e3 : 0 ≤ h₃.ev u D F G R) : x.ev u D F G R ≤ 0 := by
  obtain ⟨l, -, hl⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨t, ⟨l1, l2⟩, l3⟩ := hl
  have k := fanAboveHumpShort_top (((x.plus l.1 h₁).plus l.2.1 h₂).plus l.2.2 h₃) g0 s0 b
  have t' : (fanAboveHumpShortTop (((x.plus l.1 h₁).plus l.2.1 h₂).plus l.2.2 h₃) d₁ d₂ g s : ℝ) * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast t) b.u0
  simp only [FanAboveHumpTwoLin.ev_plus] at k
  have k1 := mul_nonneg (show (0 : ℝ) ≤ l.1 by exact_mod_cast l1) e1
  have k2 := mul_nonneg (show (0 : ℝ) ≤ l.2.1 by exact_mod_cast l2) e2
  have k3 := mul_nonneg (show (0 : ℝ) ≤ l.2.2 by exact_mod_cast l3) e3
  linarith


/-! ### The cells -/

/-- The numbers of a zone and a state. -/
def fanAboveHumpShortPot (t w : Bool) (z e : ℕ) : ℤ × ℤ × ℤ := ((fanAboveHumpShortPots t w).getD z []).getD e (0, 0, 0)

/-- The number for the round trip behind `t`. -/
def fanAboveHumpShortTail (t : Bool) (z e : ℕ) : ℤ := ((fanAboveHumpShortTails t).getD z []).getD e 0

/-- The number for the round trip before `s`. -/
def fanAboveHumpShortLeft (t : Bool) (z e : ℕ) : ℤ := ((fanAboveHumpShortLefts t).getD z []).getD e 0

/-- The potential as a linear form: `X` is the way back, `s` the size of the column (two units each), `k` says whether `X ≥ 2 s`. -/
def fanAboveHumpShortVal (P : ℤ × ℤ × ℤ) (X : FanAboveHumpTwoLin) (s : ℤ) (k : Bool) : FanAboveHumpTwoLin :=
  ((⟨2 * s * P.1, 0, 0, 0, 0⟩ : FanAboveHumpTwoLin).plus P.2.1 X).plus (if k then P.2.2 else 0) (X.plus (-4 * s) ⟨1, 0, 0, 0, 0⟩)

/-- One step: is the price of the step and the next potential at most the potential?  The robot goes back to the other node (`c = true`) only if this saves more than `l` half sizes of the next column. -/
def fanAboveHumpShortStep (t w : Bool) (T z z' : ℕ) (l : ℤ) (e x y n : ℕ) (c v k' k : Bool) : Bool :=
  let S := fanAboveHumpTwoType t T
  let X := fanAboveHumpTwoBack v
  let J := fanAboveHumpTwoJoin (e % 3 == 2) x y n
  let e' := if c then fanAboveHumpTwoState (x + n) (y + n) J else fanAboveHumpTwoState (y + n) (x + n) J
  fanAboveHumpShortHolds ((((((fanAboveHumpTwoO.plus 1000 (fanAboveHumpTwoCross c)).plus 1000 X).plus 1 (fanAboveHumpShortVal (fanAboveHumpShortPot t w z' e') X S.2.2 k')).plus (-1) (fanAboveHumpShortVal (fanAboveHumpShortPot t w z e) fanAboveHumpTwoD S.1 k))).plus (-1) (fanAboveHumpTwoTour x y n))
    (((fanAboveHumpTwoCross (!c)).plus (-1) (fanAboveHumpTwoCross c)).plus (if c then -l * S.2.2 else l * S.2.2) ⟨1, 0, 0, 0, 0⟩) (fanAboveHumpTwoSign (!v) (fanAboveHumpTwoS.plus (-1) fanAboveHumpTwoR)) (fanAboveHumpTwoSign k' (X.plus (-4 * S.2.2) ⟨1, 0, 0, 0, 0⟩))
    (if k then 4 * S.1 else 2 * S.1) (if k then 6 * S.1 else 4 * S.1) S.2.1 S.2.2

/-- The steps that occur: type, zone, next zone, and the number `l`. -/
def fanAboveHumpShortSteps : Bool → Bool → List (ℕ × ℕ × ℕ × ℤ)
  | false, false => [(0, 0, 9, 0), (0, 0, 1, 0), (1, 1, 5, 0), (0, 0, 1, 1), (0, 1, 10, 0), (2, 10, 5, 0), (0, 1, 2, 0), (1, 2, 6, 0), (2, 6, 5, 0), (0, 1, 2, 1), (0, 2, 11, 0), (2, 11, 6, 0), (0, 2, 4, 0), (1, 4, 7, 0), (2, 7, 6, 0), (0, 2, 4, 1), (0, 4, 12, 0), (2, 12, 7, 0), (0, 2, 3, 1), (0, 3, 4, 0), (1, 4, 8, 0), (2, 8, 7, 0), (0, 3, 4, 1), (2, 12, 8, 0), (0, 3, 3, 1), (2, 8, 8, 0)]
  | true, false => [(0, 0, 9, -1), (0, 0, 1, -1), (1, 1, 5, 0), (0, 0, 1, 0), (0, 1, 10, -1), (2, 10, 5, 0), (0, 1, 2, -1), (1, 2, 6, 0), (2, 6, 5, 0), (0, 1, 2, 0), (0, 2, 11, -1), (2, 11, 6, 0), (0, 2, 4, -1), (1, 4, 7, 0), (2, 7, 6, 0), (0, 2, 4, 0), (0, 4, 12, -1), (2, 12, 7, 0), (0, 2, 3, 0), (0, 3, 4, -1), (1, 4, 8, 0), (2, 8, 7, 0), (0, 3, 4, 0), (2, 12, 8, 0), (0, 3, 3, 0), (2, 8, 8, 0)]
  | true, true => [(0, 0, 9, 2), (0, 0, 1, 0), (0, 1, 10, 2), (0, 1, 2, 0), (0, 2, 11, 2), (0, 2, 4, 0), (0, 4, 12, 2), (0, 2, 3, 0), (0, 3, 4, 0), (0, 3, 3, 0)]
  | false, true => [(0, 0, 9, 0), (0, 0, 1, 1), (0, 1, 10, 0), (0, 1, 2, 1), (0, 2, 11, 0), (0, 2, 4, 1), (0, 4, 12, 0), (0, 2, 3, 1), (0, 3, 4, 1), (0, 3, 3, 1)]

/-- The last steps that occur: type, zone, next zone (`13`: `t` lies in the last column). -/
def fanAboveHumpShortLasts : Bool → Bool → List (ℕ × ℕ × ℕ)
  | false, false => [(1, 0, 13), (0, 0, 9), (0, 0, 1), (1, 1, 5), (2, 5, 13), (0, 1, 10), (0, 1, 2), (1, 2, 6), (2, 6, 5), (0, 2, 11), (0, 2, 4), (1, 4, 7), (2, 7, 6), (0, 4, 12), (0, 2, 3), (0, 3, 4), (1, 4, 8), (2, 8, 7), (0, 3, 3), (2, 8, 8)]
  | true, false => [(1, 0, 13), (0, 0, 9), (0, 0, 1), (1, 1, 5), (2, 5, 13), (0, 1, 10), (0, 1, 2), (1, 2, 6), (2, 6, 5), (0, 2, 11), (0, 2, 4), (1, 4, 7), (2, 7, 6), (0, 4, 12), (0, 2, 3), (0, 3, 4), (1, 4, 8), (2, 8, 7), (0, 3, 3), (2, 8, 8)]
  | true, true => [(2, 9, 13), (2, 10, 5), (2, 11, 6), (2, 12, 7), (2, 12, 8)]
  | false, true => [(2, 9, 13), (2, 10, 5), (2, 11, 6), (2, 12, 7), (2, 12, 8)]

/-- **All steps are right.** -/
theorem fanAboveHumpShort_step_ok : ∀ t w : Bool, ∀ E ∈ fanAboveHumpShortSteps t w, ∀ (e : Fin 6) (x y n : Fin 3), fanAboveHumpTwoMoves e x y = true → ∀ c v k' k : Bool, fanAboveHumpShortStep t w E.1 E.2.1 E.2.2.1 E.2.2.2 e x y n c v k' k = true := by decide +kernel

/-- The last gap before `t`; `a` says that `t` lies on the other side, `c = a` that the robot arrives at `t`.  Then it pays the way back once more. -/
def fanAboveHumpShortLast (t w : Bool) (T z q e x y n : ℕ) (a c v k : Bool) : Bool :=
  let S := fanAboveHumpTwoType t T
  let J := fanAboveHumpTwoJoin (e % 3 == 2) x y n
  let Q := if q = 13 then fanAboveHumpTwoO.plus 1000 fanAboveHumpTwoR else ⟨2 * S.2.2 * fanAboveHumpShortTail t q (fanAboveHumpTwoSame (x + n + if a then 0 else 1) (y + n + if a then 1 else 0) J), 0, 0, 0, 0⟩
  let l := if q = 13 then 3 * S.2.2 else 6 * S.2.2
  fanAboveHumpShortHolds ((((fanAboveHumpTwoO.plus 1000 (fanAboveHumpTwoCross c)).plus (if c == a then 1000 else 0) (fanAboveHumpTwoBack v)).plus 1 Q).plus (-1) (fanAboveHumpShortVal (fanAboveHumpShortPot t w z e) fanAboveHumpTwoD S.1 k) |>.plus (-1) (fanAboveHumpTwoTour x y n))
    (((fanAboveHumpTwoCross (!c)).plus (-1) (fanAboveHumpTwoCross c)).plus (if c == a then -l else l) ⟨1, 0, 0, 0, 0⟩) (fanAboveHumpTwoSign (!v) (fanAboveHumpTwoS.plus (-1) fanAboveHumpTwoR)) fanAboveHumpTwoO
    (if k then 4 * S.1 else 2 * S.1) (if k then 6 * S.1 else 4 * S.1) S.2.1 S.2.2

/-- **All last steps are right.** -/
theorem fanAboveHumpShort_last_ok : ∀ t w : Bool, ∀ E ∈ fanAboveHumpShortLasts t w, ∀ (e : Fin 6) (x y n : Fin 3), fanAboveHumpTwoMoves e x y = true → ∀ a : Bool, (x.1 + n + if a then 0 else 1) % 2 = (y.1 + n + if a then 1 else 0) % 2 →
    (E.2.2 = 13 → fanAboveHumpTwoJoin (e.1 % 3 == 2) x y n = true ∧ (x.1 + n + if a then 0 else 1) % 2 = 0) → ∀ c v k : Bool, fanAboveHumpShortLast t w E.1 E.2.1 E.2.2 e x y n a c v k = true := by decide +kernel

/-- One gap of the round trip behind `t` (`q' = 13`: the last gap, with the last rung). -/
def fanAboveHumpShortRound (t : Bool) (T q q' e x y n : ℕ) : Bool :=
  let S := fanAboveHumpTwoType t T
  let Q := if q' = 13 then fanAboveHumpTwoO.plus 1000 fanAboveHumpTwoR else ⟨2 * S.2.2 * fanAboveHumpShortTail t q' (fanAboveHumpTwoSame (x + n) (y + n) (fanAboveHumpTwoJoin (e == 2 || e == 4) x y n)), 0, 0, 0, 0⟩
  fanAboveHumpShortHolds ((((⟨0, 0, 1000, 1000, 0⟩ : FanAboveHumpTwoLin).plus 1 Q).plus (-1) ⟨2 * S.1 * fanAboveHumpShortTail t q e, 0, 0, 0, 0⟩).plus (-1) (fanAboveHumpTwoTour x y n)) fanAboveHumpTwoO fanAboveHumpTwoO fanAboveHumpTwoO 2 6 S.2.1 S.2.2

/-- The gaps that occur: type, part, next part. -/
def fanAboveHumpShortRounds : List (ℕ × ℕ × ℕ) := [(1, 0, 13), (0, 0, 9), (2, 9, 13), (0, 0, 1), (1, 1, 5), (2, 5, 13), (0, 1, 10), (2, 10, 5), (0, 1, 2), (1, 2, 6), (2, 6, 5), (0, 2, 11), (2, 11, 6), (0, 2, 4), (1, 4, 7), (2, 7, 6), (0, 4, 12), (2, 12, 7), (0, 2, 3), (0, 3, 4), (1, 4, 8), (2, 8, 7), (2, 12, 8), (0, 3, 3), (2, 8, 8)]

/-- **All gaps of the round trip behind `t` are right.** -/
theorem fanAboveHumpShort_round_ok : ∀ t : Bool, ∀ E ∈ fanAboveHumpShortRounds, ∀ (e : Fin 5) (x y n : Fin 3), fanAboveHumpTwoOuter e x y = true → (E.2.2 = 13 → fanAboveHumpTwoJoin (e.1 == 2 || e.1 == 4) x y n = true ∧ (x.1 + n) % 2 = 0) →
    fanAboveHumpShortRound t E.1 E.2.1 E.2.2 e x y n = true := by decide +kernel

/-- One gap of the round trip before `s` (`q' = 13`: the last gap, if `s` and `t` lie in the last column). -/
def fanAboveHumpShortTrip (t : Bool) (T q q' e x y n : ℕ) : Bool :=
  let S := fanAboveHumpTwoType t T
  fanAboveHumpShortHolds ((⟨2 * S.1 * fanAboveHumpShortLeft t q e - (if q' = 13 then 0 else 2 * S.2.2 * fanAboveHumpShortLeft t q' (fanAboveHumpTwoSame (x + n) (y + n) (fanAboveHumpTwoJoin (e == 2 || e == 4) x y n))), 0, 1000, 1000, 0⟩ : FanAboveHumpTwoLin).plus (-1) (fanAboveHumpTwoTour x y n)) fanAboveHumpTwoO fanAboveHumpTwoO fanAboveHumpTwoO 2 6 S.2.1 S.2.2

/-- **All gaps of the round trip before `s` are right.** -/
theorem fanAboveHumpShort_trip_ok : ∀ t : Bool, ∀ E ∈ fanAboveHumpShortRounds, ∀ (e : Fin 5) (x y n : Fin 3), fanAboveHumpTwoOuter e x y = true → (E.2.2 = 13 → (x.1 + n) % 2 = 1) →
    fanAboveHumpShortTrip t E.1 E.2.1 E.2.2 e x y n = true := by decide +kernel

/-- **The start at a column behind the first one**, after the round trip before it.  `F`, `G` are the links of the last gap of the trip on the side of the robot and on the side of `s`, `z` is the zone of the column of `s`. -/
def fanAboveHumpShortStart (t w : Bool) (T q z e x y n : ℕ) (k : Bool) : Bool :=
  let S := fanAboveHumpTwoType t T
  fanAboveHumpShortHolds (((⟨2 * S.1 * fanAboveHumpShortLeft t q e, 0, 1000, 1000, 0⟩ : FanAboveHumpTwoLin).plus 1 (fanAboveHumpShortVal (fanAboveHumpShortPot t w z (fanAboveHumpTwoState (x + n) (y + n + 1) (fanAboveHumpTwoJoin (e == 2 || e == 4) x y n))) fanAboveHumpTwoD S.2.2 k)).plus (-1) (fanAboveHumpTwoTour x y n))
    (fanAboveHumpTwoR.plus (-1) fanAboveHumpTwoD) ⟨6 * S.1, -1, 1, 1, 0⟩ fanAboveHumpTwoO (if k then 4 * S.2.2 else 2 * S.2.2) (if k then 6 * S.2.2 else 4 * S.2.2) S.2.1 S.2.2

/-- The starts that occur: type, part of the column before, zone of the column of `s`. -/
def fanAboveHumpShortFirsts : Bool → Bool → List (ℕ × ℕ × ℕ)
  | false, false => [(0, 0, 9), (0, 0, 1), (1, 1, 5), (0, 1, 10), (2, 10, 5), (0, 1, 2), (1, 2, 6), (2, 6, 5), (0, 2, 11), (2, 11, 6), (0, 2, 4), (1, 4, 7), (2, 7, 6), (0, 4, 12), (2, 12, 7), (0, 2, 3), (0, 3, 4), (1, 4, 8), (2, 8, 7), (2, 12, 8), (0, 3, 3), (2, 8, 8)]
  | true, false => [(0, 0, 9), (0, 0, 1), (1, 1, 5), (0, 1, 10), (2, 10, 5), (0, 1, 2), (1, 2, 6), (2, 6, 5), (0, 2, 11), (2, 11, 6), (0, 2, 4), (1, 4, 7), (2, 7, 6), (0, 4, 12), (2, 12, 7), (0, 2, 3), (0, 3, 4), (1, 4, 8), (2, 8, 7), (2, 12, 8), (0, 3, 3), (2, 8, 8)]
  | true, true => [(0, 0, 9), (0, 0, 1), (0, 1, 10), (0, 1, 2), (0, 2, 11), (0, 2, 4), (0, 4, 12), (0, 2, 3), (0, 3, 4), (0, 3, 3)]
  | false, true => [(0, 0, 9), (0, 0, 1), (0, 1, 10), (0, 1, 2), (0, 2, 11), (0, 2, 4), (0, 4, 12), (0, 2, 3), (0, 3, 4), (0, 3, 3)]

/-- **All starts are right.** -/
theorem fanAboveHumpShort_start_ok : ∀ t : Bool, ∀ w : Bool, ∀ E ∈ fanAboveHumpShortFirsts t w, ∀ (e : Fin 5) (x y n : Fin 3) (k : Bool), fanAboveHumpTwoOuter e x y = true → fanAboveHumpShortStart t w E.1 E.2.1 E.2.2 e x y n k = true := by decide +kernel

/-- The start at column `0`: the robot pays the rung `D`, the tour uses it `n` times. -/
def fanAboveHumpShortZero (t w : Bool) (n : ℕ) (k : Bool) : Bool :=
  fanAboveHumpShortHolds ((⟨0, 1000 - 1990 * n, 0, 0, 0⟩ : FanAboveHumpTwoLin).plus 1 (fanAboveHumpShortVal (fanAboveHumpShortPot t w 0 (fanAboveHumpTwoState n (n + 1) (n != 0))) fanAboveHumpTwoD 1 k)) fanAboveHumpTwoO fanAboveHumpTwoO fanAboveHumpTwoO (if k then 4 else 2) (if k then 6 else 4) 1 1

/-- **It is right.** -/
theorem fanAboveHumpShort_zero_ok : ∀ (t w : Bool) (n : Fin 3) (k : Bool), fanAboveHumpShortZero t w n k = true := by decide +kernel

/-- **`s` and `t` in one column**, first direction: the round trip before it, the way back, the round trip behind it. -/
def fanAboveHumpShortPair (T q q' e x y n : ℕ) : Bool :=
  let S := fanAboveHumpTwoType false T
  fanAboveHumpShortHolds ((⟨2 * S.1 * fanAboveHumpShortLeft false q e + 2 * S.2.2 * fanAboveHumpShortTail false q' (fanAboveHumpTwoSame (x + n + 1) (y + n + 1) (fanAboveHumpTwoJoin (e == 2 || e == 4) x y n)), 1000, 1000, 1000, 0⟩ : FanAboveHumpTwoLin).plus (-1) (fanAboveHumpTwoTour x y n))
    (fanAboveHumpTwoR.plus (-1) fanAboveHumpTwoD) ⟨6 * S.1, -1, 1, 1, 0⟩ fanAboveHumpTwoO (2 * S.2.2) (6 * S.2.2) S.2.1 S.2.2

/-- **It is right.** -/
theorem fanAboveHumpShort_pair_ok : ∀ E ∈ fanAboveHumpShortRounds, E.2.2 ≠ 13 → ∀ (e : Fin 5) (x y n : Fin 3), fanAboveHumpTwoOuter e x y = true → fanAboveHumpShortPair E.1 E.2.1 E.2.2 e x y n = true := by decide +kernel

/-- **The first column**: the numbers of the two tables cover the first rung, used `n` times. -/
theorem fanAboveHumpShort_first_ok : ∀ n : Fin 3, 1000 * fanAboveHumpShortTail false 0 (fanAboveHumpTwoSame (n + 1) (n + 1) (n.1 != 0)) ≤ 1990000 * n ∧ ∀ t : Bool, ∀ D ∈ [(2 : ℤ), 6], 1000 * D - 1990 * n * D ≤ 2 * fanAboveHumpShortLeft t 0 (fanAboveHumpTwoSame n n (n.1 != 0)) := by decide +kernel

end Numbers

/-! ## The same for real weights -/

section Reals

/-- **The zone of a column** of a ladder with `K` gaps: `0`–`3` the columns `0`, `1`, `2` and further ones before the middle, `4` such a column (not one of the first three) right before the middle, `5`–`8` the columns behind the middle by their distance from the end, `9`–`12` the middle column if `K` is even, `13` the last column. -/
def fanAboveHumpShortZone (K i : ℕ) : ℕ := if K ≤ i then 13 else if 2 * i = K then 8 + min i 4 else if 2 * i < K then (if 3 ≤ i ∧ K ≤ 2 * i + 2 then 4 else min i 3) else 4 + min (K - i) 4

/-- The type of a gap: sizes growing, equal, shrinking. -/
def fanAboveHumpShortKind (K i : ℕ) : ℕ := if 2 * (i + 1) ≤ K then 0 else if 2 * i < K then 1 else 2

/-- **By how much the robot prefers its own side**, in half sizes of the next column: `w` says whether `t` lies in the column right behind the middle one. -/
def fanAboveHumpShortLean (t w : Bool) (K i : ℕ) : ℤ := if i + 1 = K / 2 then (if t then (if w then 2 else -1) else 0) else if i + 1 < K / 2 then (if t then 0 else 1) else 0

/-- What the finite check needs at gap `i`. -/
def fanAboveHumpShortFits (t w : Bool) (K i : ℕ) : Bool :=
  let T := fanAboveHumpShortKind K i
  let z := fanAboveHumpShortZone K i
  let z' := fanAboveHumpShortZone K (i + 1)
  (decide (z' = 13) || (w && (decide (K % 2 = 1) || T != 0)) || (decide ((T, z, z', fanAboveHumpShortLean t w K i) ∈ fanAboveHumpShortSteps t w) && decide ((T, z, z') ∈ fanAboveHumpShortFirsts t w))) &&
    ((w != decide (2 * i = K)) || decide ((T, z, z') ∈ fanAboveHumpShortLasts t w)) && decide ((T, z, z') ∈ fanAboveHumpShortRounds)

/-- It holds for short ladders. -/
theorem fanAboveHumpShort_fits_small : ∀ K < 20, ∀ i < K, ∀ t w : Bool, fanAboveHumpShortFits t w K i = true := by decide +kernel

/-- **Each gap looks like one of a short ladder.** -/
theorem fanAboveHumpShort_short {K i : ℕ} (hi : i < K) : ∃ K' i', K' < 20 ∧ i' < K' ∧ fanAboveHumpShortKind K i = fanAboveHumpShortKind K' i' ∧ fanAboveHumpShortZone K i = fanAboveHumpShortZone K' i' ∧ fanAboveHumpShortZone K (i + 1) = fanAboveHumpShortZone K' (i' + 1) ∧
    (∀ t w, fanAboveHumpShortLean t w K i = fanAboveHumpShortLean t w K' i') ∧ K % 2 = K' % 2 ∧ (2 * i = K ↔ 2 * i' = K') := by
  have lean : ∀ K' i', (i + 1 = K / 2 ↔ i' + 1 = K' / 2) → (i + 1 < K / 2 ↔ i' + 1 < K' / 2) → ∀ t w, fanAboveHumpShortLean t w K i = fanAboveHumpShortLean t w K' i' := fun K' i' h1 h2 t w => by
    unfold fanAboveHumpShortLean; simp only [h1, h2]
  have kind : ∀ K' i', (2 * (i + 1) ≤ K ↔ 2 * (i' + 1) ≤ K') → (2 * i < K ↔ 2 * i' < K') → fanAboveHumpShortKind K i = fanAboveHumpShortKind K' i' := fun K' i' h1 h2 => by
    unfold fanAboveHumpShortKind; simp only [h1, h2]
  have zone : ∀ {K j K' j' : ℕ}, (K ≤ j ↔ K' ≤ j') → (2 * j = K ↔ 2 * j' = K') → (2 * j < K ↔ 2 * j' < K') → (3 ≤ j ∧ K ≤ 2 * j + 2 ↔ 3 ≤ j' ∧ K' ≤ 2 * j' + 2) → (2 * j ≤ K → min j 4 = min j' 4) → (K < 2 * j → min (K - j) 4 = min (K' - j') 4) →
      fanAboveHumpShortZone K j = fanAboveHumpShortZone K' j' := fun {K j K' j'} h1 h2 h3 h4 h5 h6 => by
    unfold fanAboveHumpShortZone
    simp only [h1, h2, h3, h4]
    split_ifs <;> omega
  by_cases h : 2 * i ≤ K
  · obtain ⟨a, ha⟩ : ∃ a, a = min i 5 := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = if K - 2 * i ≤ 6 then K - 2 * i else 6 + K % 2 := ⟨_, rfl⟩
    have d' : (K - 2 * i ≤ 6 ∧ d = K - 2 * i) ∨ (6 < K - 2 * i ∧ d = 6 + K % 2) := by split_ifs at hd <;> omega
    clear hd
    refine ⟨2 * a + d, a, by omega, by omega, kind _ _ (by omega) (by omega), zone (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), zone (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), lean _ _ (by omega) (by omega), by omega, by omega⟩
  · obtain ⟨a, ha⟩ : ∃ a, a = min (K - i) 6 := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = if 2 * i - K ≤ 6 then 2 * i - K else 6 + K % 2 := ⟨_, rfl⟩
    have d' : (2 * i - K ≤ 6 ∧ d = 2 * i - K) ∨ (6 < 2 * i - K ∧ d = 6 + K % 2) := by split_ifs at hd <;> omega
    clear hd
    refine ⟨2 * a + d, a + d, by omega, by omega, kind _ _ (by omega) (by omega), zone (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), zone (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), lean _ _ (by omega) (by omega), by omega, by omega⟩

/-- **The finite check covers all gaps of all ladders.** -/
theorem fanAboveHumpShort_fits {K i : ℕ} (hi : i < K) (t w : Bool) : (i + 1 < K → (w = true → K % 2 = 0 ∧ 2 * (i + 1) ≤ K) → (fanAboveHumpShortKind K i, fanAboveHumpShortZone K i, fanAboveHumpShortZone K (i + 1), fanAboveHumpShortLean t w K i) ∈ fanAboveHumpShortSteps t w ∧ (fanAboveHumpShortKind K i, fanAboveHumpShortZone K i, fanAboveHumpShortZone K (i + 1)) ∈ fanAboveHumpShortFirsts t w) ∧
    (w = decide (2 * i = K) → (fanAboveHumpShortKind K i, fanAboveHumpShortZone K i, fanAboveHumpShortZone K (i + 1)) ∈ fanAboveHumpShortLasts t w) ∧ (fanAboveHumpShortKind K i, fanAboveHumpShortZone K i, fanAboveHumpShortZone K (i + 1)) ∈ fanAboveHumpShortRounds := by
  obtain ⟨K', i', h1, h2, e1, e2, e3, e4, e5, e6⟩ := fanAboveHumpShort_short hi
  have key := fanAboveHumpShort_fits_small K' h1 i' h2 t w
  unfold fanAboveHumpShortFits at key
  dsimp only at key
  rw [← e1, ← e2, ← e3, ← e4, ← e5] at key
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ← e6] at key
  obtain ⟨⟨k1, k2⟩, k3⟩ := key
  refine ⟨fun h hw => ?_, fun hw => ?_, k3⟩
  · rcases k1 with (k | k) | k
    · exfalso
      unfold fanAboveHumpShortZone at k
      split_ifs at k <;> omega
    · exfalso
      obtain ⟨k1, k2⟩ := k
      obtain ⟨h1, h2⟩ := hw k1
      rcases k2 with k2 | k2
      · omega
      · unfold fanAboveHumpShortKind at k2
        rw [ite_eq_left h2] at k2
        simp at k2
    · exact k
  · rcases k2 with k | k
    · rw [hw] at k; simp at k
    · exact k

/-- The zone `13` is the last column. -/
theorem fanAboveHumpShort_zone_last {K i : ℕ} : fanAboveHumpShortZone K i = 13 ↔ K ≤ i := by
  unfold fanAboveHumpShortZone
  split_ifs <;> omega

/-- **The sizes at a gap** are given by its type. -/
theorem fanAboveHumpShort_type (t : Bool) {K i : ℕ} (hi : i < K) : ∃ u : ℝ, 0 ≤ u ∧ fanAboveHumpTwoSize K i = 2 * (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).1 * u ∧ fanAboveHumpTwoGap t K i = 2 * (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.1 * u ∧ fanAboveHumpTwoSize K (i + 1) = 2 * (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.2 * u := by
  unfold fanAboveHumpShortKind
  by_cases h1 : 2 * (i + 1) ≤ K
  · have s1 : fanAboveHumpTwoSize K i = 2 ^ i := by unfold fanAboveHumpTwoSize; congr 1; omega
    have s2 : fanAboveHumpTwoSize K (i + 1) = 2 * 2 ^ i := by rw [← pow_succ']; unfold fanAboveHumpTwoSize; congr 1; omega
    rw [ite_eq_left h1]
    refine ⟨2 ^ i / 2, by positivity, ?_, ?_, ?_⟩
    · rw [s1]; cases t <;> simp [fanAboveHumpTwoType] <;> ring
    · cases t <;> simp [fanAboveHumpTwoGap, fanAboveHumpTwoType, s1, s2] <;> ring
    · rw [s2]; cases t <;> simp [fanAboveHumpTwoType] <;> ring
  · rw [ite_eq_right h1]
    by_cases h2 : 2 * i < K
    · obtain rfl : K = 2 * i + 1 := by omega
      have s1 : fanAboveHumpTwoSize (2 * i + 1) i = 2 ^ i := by unfold fanAboveHumpTwoSize; congr 1; omega
      have s2 : fanAboveHumpTwoSize (2 * i + 1) (i + 1) = 2 ^ i := by unfold fanAboveHumpTwoSize; congr 1; omega
      have ty : fanAboveHumpTwoType t 1 = (1, 1, 1) := by cases t <;> rfl
      rw [ite_eq_left h2, ty]
      refine ⟨2 ^ i / 2, by positivity, ?_, ?_, ?_⟩
      · rw [s1]; simp; ring
      · cases t <;> simp [fanAboveHumpTwoGap, s1, s2] <;> ring
      · rw [s2]; simp; ring
    · obtain ⟨e, rfl⟩ : ∃ e, K = i + e + 1 := ⟨K - i - 1, by omega⟩
      have s1 : fanAboveHumpTwoSize (i + e + 1) i = 2 * 2 ^ e := by rw [← pow_succ']; unfold fanAboveHumpTwoSize; congr 1; omega
      have s2 : fanAboveHumpTwoSize (i + e + 1) (i + 1) = 2 ^ e := by unfold fanAboveHumpTwoSize; congr 1; omega
      rw [ite_eq_right h2]
      refine ⟨2 ^ e / 2, by positivity, ?_, ?_, ?_⟩
      · rw [s1]; cases t <;> simp [fanAboveHumpTwoType] <;> ring
      · cases t <;> simp [fanAboveHumpTwoGap, fanAboveHumpTwoType, s1, s2] <;> ring
      · rw [s2]; cases t <;> simp [fanAboveHumpTwoType] <;> ring

variable {u D F G R : ℝ}

/-- The potential as a linear form has the right value. -/
theorem fanAboveHumpShort_val (P : ℤ × ℤ × ℤ) (X : FanAboveHumpTwoLin) (s : ℤ) {k : Bool} (hk : if k then 4 * s * u ≤ X.ev u D F G R else X.ev u D F G R ≤ 4 * s * u) : (fanAboveHumpShortVal P X s k).ev u D F G R = 1000 * fanAboveHumpTwoReal P (2 * s * u) (X.ev u D F G R) := by
  unfold fanAboveHumpShortVal fanAboveHumpTwoReal
  rw [FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus]
  cases k
  · simp only [Bool.false_eq_true, ite_false] at hk ⊢
    rw [max_eq_right (by linarith)]
    simp only [FanAboveHumpTwoLin.ev]; push_cast; ring
  · simp only [ite_true] at hk ⊢
    rw [max_eq_left (by linarith)]
    simp only [FanAboveHumpTwoLin.ev]; push_cast; ring



/-- **The weights at one gap**: `a`, `g`, `s` are the sizes of the column, the gap and the next column in units of `5 u`. -/
structure FanAboveHumpShortAt (a g s : ℤ) (u D F G R : ℝ) : Prop where
  a0 : 0 ≤ a
  g0 : 0 ≤ g
  s0 : 0 ≤ s
  u0 : 0 ≤ u
  d1 : 2 * a * u ≤ D
  d2 : D ≤ 6 * a * u
  f1 : 2 * g * u ≤ F
  f2 : F ≤ 6 * g * u
  g1 : 2 * g * u ≤ G
  g2 : G ≤ 6 * g * u
  r1 : 2 * s * u ≤ R
  r2 : R ≤ 6 * s * u

variable {a g s : ℤ}

/-- The two halves of the box. -/
theorem FanAboveHumpShortAt.box (h : FanAboveHumpShortAt a g s u D F G R) : ∃ k : Bool, FanAboveHumpShortBox (if k then 4 * a else 2 * a) (if k then 6 * a else 4 * a) g s u D F G R ∧ if k then 4 * a * u ≤ fanAboveHumpTwoD.ev u D F G R else fanAboveHumpTwoD.ev u D F G R ≤ 4 * a * u := by
  rw [fanAboveHumpTwo_ev.2.1]
  obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rcases le_total (4 * a * u) D with h | h
  · exact ⟨true, ⟨h1, by push_cast; simpa using h, by push_cast; simpa using h3, h4, h5, h6, h7, h8, h9⟩, by simpa using h⟩
  · exact ⟨false, ⟨h1, by push_cast; simpa using h2, by push_cast; simpa using h, h4, h5, h6, h7, h8, h9⟩, by simpa using h⟩

/-- **One step**, for real weights. -/
theorem fanAboveHumpShort_step {t w : Bool} {T z z' : ℕ} {l : ℤ} (hE : (T, z, z', l) ∈ fanAboveHumpShortSteps t w) {e x y n : ℕ} (he : e < 6) (hx : x ≤ 2) (hy : y ≤ 2) (hn : n ≤ 2) (hm : fanAboveHumpTwoMoves e x y = true)
    (h : FanAboveHumpShortAt (fanAboveHumpTwoType t T).1 (fanAboveHumpTwoType t T).2.1 (fanAboveHumpTwoType t T).2.2 u D F G R) {c : Bool} (hc : (if c then D + G else F) ≤ (if c then F else D + G) + (if c then -(l : ℝ) else l) * ((fanAboveHumpTwoType t T).2.2 * u)) {e' : ℕ}
    (he' : e' = if c then fanAboveHumpTwoState (x + n) (y + n) (fanAboveHumpTwoJoin (e % 3 == 2) x y n) else fanAboveHumpTwoState (y + n) (x + n) (fanAboveHumpTwoJoin (e % 3 == 2) x y n)) :
    (if c then D + G else F) + min R (F + G + D) + fanAboveHumpTwoReal (fanAboveHumpShortPot t w z' e') (2 * (fanAboveHumpTwoType t T).2.2 * u) (min R (F + G + D)) ≤ 199 / 100 * (x * F + y * G + n * R) + fanAboveHumpTwoReal (fanAboveHumpShortPot t w z e) (2 * (fanAboveHumpTwoType t T).1 * u) D := by
  obtain ⟨k, hb, hk⟩ := h.box
  obtain ⟨v, v1, v2⟩ := fanAboveHumpTwo_back u D F G R
  obtain ⟨k', hk'⟩ : ∃ k' : Bool, if k' then 4 * (fanAboveHumpTwoType t T).2.2 * u ≤ (fanAboveHumpTwoBack v).ev u D F G R else (fanAboveHumpTwoBack v).ev u D F G R ≤ 4 * (fanAboveHumpTwoType t T).2.2 * u := by
    rcases le_total (4 * (fanAboveHumpTwoType t T).2.2 * u) ((fanAboveHumpTwoBack v).ev u D F G R) with h | h
    · exact ⟨true, by simpa using h⟩
    · exact ⟨false, by simpa using h⟩
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := fanAboveHumpTwo_ev (u := u) (D := D) (F := F) (G := G) (R := R)
  have key := fanAboveHumpShort_step_ok t w _ hE ⟨e, he⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨n, by omega⟩ hm c v k' k
  unfold fanAboveHumpShortStep at key
  dsimp only at key
  rw [← he'] at key
  have := fanAboveHumpShort_holds key h.g0 h.s0 hb (by
    rw [FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, o5, o5]
    have := o7 1
    push_cast at this
    rw [this]
    cases c <;> simp at hc ⊢ <;> linarith) v2 (by
    rw [fanAboveHumpTwo_sign, FanAboveHumpTwoLin.ev_plus]
    have := o7 1
    cases k' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hk' ⊢ <;> push_cast at this ⊢ <;> rw [this] <;> linarith)
  rw [FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, fanAboveHumpShort_val _ _ _ hk, fanAboveHumpShort_val _ _ _ hk', o1, o2, o5, o6, v1] at this
  push_cast at this
  linarith

/-- **The last step**, for real weights: `q = 13` if `t` lies in the last column. -/
theorem fanAboveHumpShort_last {t w : Bool} {T z q : ℕ} (hE : (T, z, q) ∈ fanAboveHumpShortLasts t w) {e x y n : ℕ} (he : e < 6) (hx : x ≤ 2) (hy : y ≤ 2) (hn : n ≤ 2) (hm : fanAboveHumpTwoMoves e x y = true)
    (h : FanAboveHumpShortAt (fanAboveHumpTwoType t T).1 (fanAboveHumpTwoType t T).2.1 (fanAboveHumpTwoType t T).2.2 u D F G R) {a c : Bool} (p1 : (x + n + if a then 0 else 1) % 2 = (y + n + if a then 1 else 0) % 2) (hq : q = 13 → fanAboveHumpTwoJoin (e % 3 == 2) x y n = true ∧ (x + n + if a then 0 else 1) % 2 = 0)
    (hc : if c = a then (if c then D + G else F) + (if q = 13 then 3 / 2 else 3) * (2 * (fanAboveHumpTwoType t T).2.2 * u) ≤ if c then F else D + G else (if c then D + G else F) ≤ (if c then F else D + G) + (if q = 13 then 3 / 2 else 3) * (2 * (fanAboveHumpTwoType t T).2.2 * u)) :
    (if c then D + G else F) + (if c = a then min R (F + G + D) else 0) + (if q = 13 then R else fanAboveHumpShortTail t q (fanAboveHumpTwoSame (x + n + if a then 0 else 1) (y + n + if a then 1 else 0) (fanAboveHumpTwoJoin (e % 3 == 2) x y n)) / 1000 * (2 * (fanAboveHumpTwoType t T).2.2 * u)) ≤
      199 / 100 * (x * F + y * G + n * R) + fanAboveHumpTwoReal (fanAboveHumpShortPot t w z e) (2 * (fanAboveHumpTwoType t T).1 * u) D := by
  obtain ⟨k, hb, hk⟩ := h.box
  obtain ⟨v, v1, v2⟩ := fanAboveHumpTwo_back u D F G R
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := fanAboveHumpTwo_ev (u := u) (D := D) (F := F) (G := G) (R := R)
  have key := fanAboveHumpShort_last_ok t w _ hE ⟨e, he⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨n, by omega⟩ hm a p1 hq c v k
  unfold fanAboveHumpShortLast at key
  dsimp only at key
  have := fanAboveHumpShort_holds key h.g0 h.s0 hb (by
    rw [FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, o5, o5]
    have := o7 1
    push_cast at this
    rw [this]
    by_cases q0 : q = 13 <;> simp only [q0, ite_true, ite_false] at hc ⊢ <;> cases c <;> cases a <;> simp at hc ⊢ <;> linarith) v2 o1.ge
  rw [FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, fanAboveHumpShort_val _ _ _ hk, o1, o2, o5, o6, v1] at this
  by_cases q2 : q = 13
  · rw [ite_eq_left q2, FanAboveHumpTwoLin.ev_plus, o1, o3] at this
    rw [ite_eq_left q2]
    by_cases ca : c = a
    · simp only [ca, beq_self_eq_true, ite_true] at this ⊢; push_cast at this; linarith
    · simp only [beq_eq_false_iff_ne.2 ca, ca, Bool.false_eq_true, ite_false] at this ⊢; push_cast at this; linarith
  · rw [ite_eq_right q2, o7] at this
    rw [ite_eq_right q2]
    by_cases ca : c = a
    · simp only [ca, beq_self_eq_true, ite_true] at this ⊢; push_cast at this; linarith
    · simp only [beq_eq_false_iff_ne.2 ca, ca, Bool.false_eq_true, ite_false] at this ⊢; push_cast at this; linarith

/-- A box without the way back. -/
theorem FanAboveHumpShortAt.flat (h : FanAboveHumpShortAt a g s u D F G R) : FanAboveHumpShortBox 2 6 g s u (2 * u) F G R :=
  ⟨h.u0, by push_cast; exact le_rfl, by push_cast; linarith [h.u0], h.f1, h.f2, h.g1, h.g2, h.r1, h.r2⟩

/-- **One gap of the round trip behind `t`**, for real weights. -/
theorem fanAboveHumpShort_round {t : Bool} {T q q' : ℕ} (hE : (T, q, q') ∈ fanAboveHumpShortRounds) {e x y n : ℕ} (he : e < 5) (hx : x ≤ 2) (hy : y ≤ 2) (hn : n ≤ 2) (p : fanAboveHumpTwoOuter e x y = true) (hq : q' = 13 → fanAboveHumpTwoJoin (e == 2 || e == 4) x y n = true ∧ (x + n) % 2 = 0)
    (h : FanAboveHumpShortAt (fanAboveHumpTwoType t T).1 (fanAboveHumpTwoType t T).2.1 (fanAboveHumpTwoType t T).2.2 u D F G R) :
    F + G + (if q' = 13 then R else fanAboveHumpShortTail t q' (fanAboveHumpTwoSame (x + n) (y + n) (fanAboveHumpTwoJoin (e == 2 || e == 4) x y n)) / 1000 * (2 * (fanAboveHumpTwoType t T).2.2 * u)) ≤ 199 / 100 * (x * F + y * G + n * R) + fanAboveHumpShortTail t q e / 1000 * (2 * (fanAboveHumpTwoType t T).1 * u) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := fanAboveHumpTwo_ev (u := u) (D := 2 * u) (F := F) (G := G) (R := R)
  have key := fanAboveHumpShort_round_ok t _ hE ⟨e, he⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨n, by omega⟩ p hq
  unfold fanAboveHumpShortRound at key
  dsimp only at key
  have := fanAboveHumpShort_holds key h.g0 h.s0 h.flat o1.ge o1.ge o1.ge
  rw [FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, o6, o7, show (⟨0, 0, 1000, 1000, 0⟩ : FanAboveHumpTwoLin).ev u (2 * u) F G R = 1000 * (F + G) by simp [FanAboveHumpTwoLin.ev]; ring] at this
  by_cases q2 : q' = 13
  · rw [ite_eq_left q2, FanAboveHumpTwoLin.ev_plus, o1, o3] at this
    rw [ite_eq_left q2]; push_cast at this; linarith
  · rw [ite_eq_right q2, o7] at this
    rw [ite_eq_right q2]; push_cast at this; linarith

/-- **One gap of the round trip before `s`**, for real weights. -/
theorem fanAboveHumpShort_trip {t : Bool} {T q q' : ℕ} (hE : (T, q, q') ∈ fanAboveHumpShortRounds) {e x y n : ℕ} (he : e < 5) (hx : x ≤ 2) (hy : y ≤ 2) (hn : n ≤ 2) (p : fanAboveHumpTwoOuter e x y = true) (hq : q' = 13 → (x + n) % 2 = 1)
    (h : FanAboveHumpShortAt (fanAboveHumpTwoType t T).1 (fanAboveHumpTwoType t T).2.1 (fanAboveHumpTwoType t T).2.2 u D F G R) :
    fanAboveHumpShortLeft t q e / 1000 * (2 * (fanAboveHumpTwoType t T).1 * u) + F + G ≤ 199 / 100 * (x * F + y * G + n * R) + if q' = 13 then 0 else fanAboveHumpShortLeft t q' (fanAboveHumpTwoSame (x + n) (y + n) (fanAboveHumpTwoJoin (e == 2 || e == 4) x y n)) / 1000 * (2 * (fanAboveHumpTwoType t T).2.2 * u) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := fanAboveHumpTwo_ev (u := u) (D := 2 * u) (F := F) (G := G) (R := R)
  have key := fanAboveHumpShort_trip_ok t _ hE ⟨e, he⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨n, by omega⟩ p hq
  unfold fanAboveHumpShortTrip at key
  dsimp only at key
  have := fanAboveHumpShort_holds key h.g0 h.s0 h.flat o1.ge o1.ge o1.ge
  rw [FanAboveHumpTwoLin.ev_plus, o6] at this
  by_cases q2 : q' = 13
  · simp only [q2, ite_true, FanAboveHumpTwoLin.ev] at this ⊢; push_cast at this; linarith
  · simp only [q2, ite_false, FanAboveHumpTwoLin.ev] at this ⊢; push_cast at this; linarith

/-- **The start behind the first column**, for real weights. -/
theorem fanAboveHumpShort_start {t w : Bool} {T q z : ℕ} (hE : (T, q, z) ∈ fanAboveHumpShortFirsts t w) {e x y n : ℕ} (he : e < 5) (hx : x ≤ 2) (hy : y ≤ 2) (hn : n ≤ 2) (p : fanAboveHumpTwoOuter e x y = true)
    (h : FanAboveHumpShortAt (fanAboveHumpTwoType t T).2.2 (fanAboveHumpTwoType t T).2.1 (fanAboveHumpTwoType t T).2.2 u D F G R) (hD : D ≤ R) (hD' : D ≤ F + G + 6 * (fanAboveHumpTwoType t T).1 * u) :
    fanAboveHumpShortLeft t q e / 1000 * (2 * (fanAboveHumpTwoType t T).1 * u) + F + G + fanAboveHumpTwoReal (fanAboveHumpShortPot t w z (fanAboveHumpTwoState (x + n) (y + n + 1) (fanAboveHumpTwoJoin (e == 2 || e == 4) x y n))) (2 * (fanAboveHumpTwoType t T).2.2 * u) D ≤ 199 / 100 * (x * F + y * G + n * R) := by
  obtain ⟨k, hb, hk⟩ := h.box
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := fanAboveHumpTwo_ev (u := u) (D := D) (F := F) (G := G) (R := R)
  have key := fanAboveHumpShort_start_ok t w _ hE ⟨e, he⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨n, by omega⟩ k p
  unfold fanAboveHumpShortStart at key
  dsimp only at key
  have := fanAboveHumpShort_holds key h.g0 h.s0 hb (by rw [FanAboveHumpTwoLin.ev_plus, o2, o3]; push_cast; linarith) (by simp only [FanAboveHumpTwoLin.ev]; push_cast; linarith) o1.ge
  rw [FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, fanAboveHumpShort_val _ _ _ hk, o2, o6] at this
  simp only [FanAboveHumpTwoLin.ev] at this
  push_cast at this
  linarith

/-- **`s` and `t` in one column**, for real weights, first direction. -/
theorem fanAboveHumpShort_pair {T q q' : ℕ} (hE : (T, q, q') ∈ fanAboveHumpShortRounds) (h3 : q' ≠ 13) {e x y n : ℕ} (he : e < 5) (hx : x ≤ 2) (hy : y ≤ 2) (hn : n ≤ 2) (p : fanAboveHumpTwoOuter e x y = true)
    (h : FanAboveHumpShortAt (fanAboveHumpTwoType false T).2.2 (fanAboveHumpTwoType false T).2.1 (fanAboveHumpTwoType false T).2.2 u D F G R) (hD : D ≤ R) (hD' : D ≤ F + G + 6 * (fanAboveHumpTwoType false T).1 * u) :
    fanAboveHumpShortLeft false q e / 1000 * (2 * (fanAboveHumpTwoType false T).1 * u) + F + G + D + fanAboveHumpShortTail false q' (fanAboveHumpTwoSame (x + n + 1) (y + n + 1) (fanAboveHumpTwoJoin (e == 2 || e == 4) x y n)) / 1000 * (2 * (fanAboveHumpTwoType false T).2.2 * u) ≤ 199 / 100 * (x * F + y * G + n * R) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := fanAboveHumpTwo_ev (u := u) (D := D) (F := F) (G := G) (R := R)
  have key := fanAboveHumpShort_pair_ok _ hE h3 ⟨e, he⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨n, by omega⟩ p
  unfold fanAboveHumpShortPair at key
  dsimp only at key
  have hb : FanAboveHumpShortBox (2 * (fanAboveHumpTwoType false T).2.2) (6 * (fanAboveHumpTwoType false T).2.2) (fanAboveHumpTwoType false T).2.1 (fanAboveHumpTwoType false T).2.2 u D F G R := ⟨h.u0, by push_cast; exact h.d1, by push_cast; exact h.d2, h.f1, h.f2, h.g1, h.g2, h.r1, h.r2⟩
  have := fanAboveHumpShort_holds key h.g0 h.s0 hb (by rw [FanAboveHumpTwoLin.ev_plus, o2, o3]; push_cast; linarith) (by simp only [FanAboveHumpTwoLin.ev]; push_cast; linarith) o1.ge
  rw [FanAboveHumpTwoLin.ev_plus, o6] at this
  simp only [FanAboveHumpTwoLin.ev] at this
  push_cast at this
  linarith

/-- **The start at column `0`**, for real weights. -/
theorem fanAboveHumpShort_zero (t w : Bool) {n : ℕ} (hn : n ≤ 2) (u0 : 0 ≤ u) (d1 : 2 * u ≤ D) (d2 : D ≤ 6 * u) : D + fanAboveHumpTwoReal (fanAboveHumpShortPot t w 0 (fanAboveHumpTwoState n (n + 1) (n != 0))) (2 * u) D ≤ 199 / 100 * (n * D) := by
  have h : FanAboveHumpShortAt 1 1 1 u D D D D := ⟨by norm_num, by norm_num, by norm_num, u0, by simpa using d1, by simpa using d2, by simpa using d1, by simpa using d2, by simpa using d1, by simpa using d2, by simpa using d1, by simpa using d2⟩
  obtain ⟨k, hb, hk⟩ := h.box
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := fanAboveHumpTwo_ev (u := u) (D := D) (F := D) (G := D) (R := D)
  have key := fanAboveHumpShort_zero_ok t w ⟨n, by omega⟩ k
  unfold fanAboveHumpShortZero at key
  have := fanAboveHumpShort_holds key (by norm_num) (by norm_num) (by simpa using hb) o1.ge o1.ge o1.ge
  rw [FanAboveHumpTwoLin.ev_plus, fanAboveHumpShort_val _ _ _ hk, o2] at this
  simp only [FanAboveHumpTwoLin.ev] at this
  push_cast at this
  rw [show 2 * (1 : ℝ) * u = 2 * u by ring] at this
  linarith

end Reals
/-! ## The whole ladder, as numbers -/

section Whole

/-- **The weights of a ladder** with `K` gaps, between `μ` and `3 μ` times their sizes, and the way back `D i` between the two nodes of column `i` over the columns up to `i`. -/
structure FanAboveHumpShortWeights (t : Bool) (μ : ℝ) (K : ℕ) (ρ : ℕ → ℝ) (σ : Bool → ℕ → ℝ) (D : ℕ → ℝ) : Prop where
  pos : 0 ≤ μ
  rung : ∀ i ≤ K, μ * fanAboveHumpTwoSize K i ≤ ρ i ∧ ρ i ≤ 3 * (μ * fanAboveHumpTwoSize K i)
  side : ∀ a, ∀ j < K, μ * fanAboveHumpTwoGap t K j ≤ σ a j ∧ σ a j ≤ 3 * (μ * fanAboveHumpTwoGap t K j)
  zero : D 0 = ρ 0
  succ : ∀ i < K, D (i + 1) = min (ρ (i + 1)) (σ false i + σ true i + D i)

/-- **The choice at a gap** with the thresholds `β`: the robot goes back to the other node and takes the link there if this is cheaper by more than `β i`. -/
noncomputable def fanAboveHumpShortGo (β : ℕ → ℝ) (σ : Bool → ℕ → ℝ) (D : ℕ → ℝ) (i : ℕ) (f : Bool) : Bool := decide (D i + σ (!f) i + β i < σ f i)

/-- **The choice at the last gap before `t`** (`a`: `t` lies on the other side): the way to the other node of this column, unless it costs more than `γ` more. -/
noncomputable def fanAboveHumpShortStop (γ : ℝ) (σ : Bool → ℕ → ℝ) (D : ℕ → ℝ) (i : ℕ) (f a : Bool) : Bool := if fanAboveHumpTwoPay σ D i f (!a) ≤ fanAboveHumpTwoPay σ D i f a + γ then !a else a

/-- **What the robot pays** from the side `f` of column `i`, all columns up to `i` finished, to `t` on the side `b'` of column `i + k + 1`. -/
noncomputable def fanAboveHumpShortRest (K : ℕ) (β : ℕ → ℝ) (γ : ℝ) (ρ : ℕ → ℝ) (σ : Bool → ℕ → ℝ) (D : ℕ → ℝ) (b' : Bool) : ℕ → ℕ → Bool → ℝ
  | 0, i, f => fanAboveHumpTwoPay σ D i f (fanAboveHumpShortStop γ σ D i f (b' != f)) + (if fanAboveHumpShortStop γ σ D i f (b' != f) = (b' != f) then D (i + 1) else 0) + fanAboveHumpTwoBehind K ρ σ (i + 1)
  | k + 1, i, f => fanAboveHumpTwoPay σ D i f (fanAboveHumpShortGo β σ D i f) + D (i + 1) + fanAboveHumpShortRest K β γ ρ σ D b' k (i + 1) (if fanAboveHumpShortGo β σ D i f then f else !f)

/-- **The thresholds of the rule**: half a size of the next column for each unit of `fanAboveHumpShortLean`. -/
noncomputable def fanAboveHumpShortOwn (t w : Bool) (μ : ℝ) (K i : ℕ) : ℝ := (fanAboveHumpShortLean t w K i : ℝ) / 2 * (μ * fanAboveHumpTwoSize K (i + 1))

/-- **The threshold at the last gap**: three sizes of the column of `t`, or `3/2` if this is the last column. -/
noncomputable def fanAboveHumpShortHold (μ : ℝ) (K y : ℕ) : ℝ := (if y = K then 3 / 2 else 3) * (μ * fanAboveHumpTwoSize K y)

variable {t : Bool} {μ : ℝ} {K : ℕ} {ρ : ℕ → ℝ} {σ : Bool → ℕ → ℝ} {D : ℕ → ℝ}

/-- The sizes at a gap, with the factor `μ`. -/
theorem FanAboveHumpShortWeights.type (h : FanAboveHumpShortWeights t μ K ρ σ D) {i : ℕ} (hi : i < K) : ∃ u : ℝ, 0 ≤ u ∧ μ * fanAboveHumpTwoSize K i = 2 * (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).1 * u ∧ μ * fanAboveHumpTwoGap t K i = 2 * (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.1 * u ∧ μ * fanAboveHumpTwoSize K (i + 1) = 2 * (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.2 * u := by
  obtain ⟨u, u0, e1, e2, e3⟩ := fanAboveHumpShort_type t hi
  exact ⟨μ * u, mul_nonneg h.pos u0, by rw [e1]; ring, by rw [e2]; ring, by rw [e3]; ring⟩

/-- The way back lies between the size of the column and its rung. -/
theorem FanAboveHumpShortWeights.back (h : FanAboveHumpShortWeights t μ K ρ σ D) : ∀ i ≤ K, μ * fanAboveHumpTwoSize K i ≤ D i ∧ D i ≤ ρ i
  | 0, hi => by rw [h.zero]; exact ⟨(h.rung 0 hi).1, le_rfl⟩
  | i + 1, hi => by
    rw [h.succ i (by omega)]
    refine ⟨le_min (h.rung _ hi).1 ?_, min_le_left _ _⟩
    obtain ⟨u, u0, e1, e2, e3⟩ := h.type (show i < K by omega)
    obtain ⟨-, -, -, p⟩ := fanAboveHumpTwo_type_pos t (fanAboveHumpShortKind K i)
    have p' : ((fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.2 : ℝ) ≤ 2 * (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.1 + (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).1 := by exact_mod_cast p
    have := mul_le_mul_of_nonneg_right p' (show 0 ≤ 2 * u by linarith)
    have a1 := (h.side false i (by omega)).1
    have a2 := (h.side true i (by omega)).1
    have a3 := (h.back i (by omega)).1
    rw [e2] at a1 a2
    rw [e1] at a3
    rw [e3]
    linarith

/-- The way back at the next column, from either side. -/
theorem FanAboveHumpShortWeights.next (h : FanAboveHumpShortWeights t μ K ρ σ D) {i : ℕ} (hi : i < K) (f : Bool) : D (i + 1) = min (ρ (i + 1)) (σ f i + σ (!f) i + D i) := by
  rw [h.succ i hi, fanAboveHump_sides f fun a => σ a i]

/-- **All that is known at one gap.** -/
theorem FanAboveHumpShortWeights.gap (h : FanAboveHumpShortWeights t μ K ρ σ D) {i : ℕ} (hi : i < K) : ∃ u : ℝ, 0 ≤ u ∧ μ * fanAboveHumpTwoSize K i = 2 * (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).1 * u ∧ μ * fanAboveHumpTwoSize K (i + 1) = 2 * (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.2 * u ∧
    (∀ f, FanAboveHumpShortAt (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).1 (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.1 (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.2 u (D i) (σ f i) (σ (!f) i) (ρ (i + 1))) ∧
    (∀ f, FanAboveHumpShortAt (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.2 (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.1 (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.2 u (D (i + 1)) (σ f i) (σ (!f) i) (ρ (i + 1))) ∧ ∀ f, D (i + 1) ≤ σ f i + σ (!f) i + 6 * (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).1 * u := by
  obtain ⟨u, u0', e1, e2, e3⟩ := h.type hi
  obtain ⟨p1, p2, p3, -⟩ := fanAboveHumpTwo_type_pos t (fanAboveHumpShortKind K i)
  have r := h.rung (i + 1) hi
  have s := fun a => h.side a i hi
  have r0 := h.rung i hi.le
  have d := h.back i hi.le
  have d' := h.back (i + 1) hi
  rw [e1] at r0 d
  rw [e2] at s
  rw [e3] at r d'
  refine ⟨u, u0', e1, e3, fun f => ?_, fun f => ?_, fun f => ?_⟩
  · exact ⟨p1, p2, p3, u0', d.1, by linarith [d.2, r0.2], (s f).1, by linarith [(s f).2], (s _).1, by linarith [(s (!f)).2], r.1, by linarith [r.2]⟩
  · exact ⟨p3, p2, p3, u0', d'.1, by linarith [d'.2, r.2], (s f).1, by linarith [(s f).2], (s _).1, by linarith [(s (!f)).2], r.1, by linarith [r.2]⟩
  · have := min_le_right (ρ (i + 1)) (σ f i + σ (!f) i + D i)
    rw [← h.next hi f] at this
    linarith [d.2, r0.2]

section
variable {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}


/-- **The round trip behind `t`** against the rest of a tour. -/
theorem fanAboveHumpShort_tail (h : FanAboveHumpShortWeights t μ K ρ σ D) (m2 : ∀ a j, m a j ≤ 2) (n2 : ∀ i, n i ≤ 2) (mK : ∀ a, m a K = 0) : ∀ (r i : ℕ) (J : Bool) (d : Bool → ℕ), i + r + 1 = K → FanAboveHumpTwoAhead n m r i J → (∀ a, (d a + m a i) % 2 = 0) → d false % 2 = d true % 2 → (J = true → ∀ a, d a ≠ 0) →
    (∀ a j, i ≤ j → j < K → (m a j + n (j + 1) + m a (j + 1)) % 2 = 0) → fanAboveHumpTwoBehind K ρ σ i ≤ 199 / 100 * fanAboveHumpTwoAfter ρ σ n m r i + fanAboveHumpShortTail t (fanAboveHumpShortZone K i) (fanAboveHumpTwoSame (d false) (d true) J) / 1000 * (μ * fanAboveHumpTwoSize K i)
  | 0, i, J, d, hr, hA, hd, hp, hJ, hE => by
    obtain ⟨u, u0, e1, e2, w1, -, -⟩ := h.gap (show i < K by omega)
    have l2 := (fanAboveHumpShort_fits (show i < K by omega) t false).2.2
    have hJ' : J = true → d false ≠ 0 ∧ d true ≠ 0 := fun j => ⟨hJ j _, hJ j _⟩
    obtain ⟨s1, s2, s3⟩ := fanAboveHumpTwo_same hJ'
    have key := fanAboveHumpShort_round l2 s1 (m2 false i) (m2 true i) (n2 (i + 1)) (fanAboveHumpTwo_outer hJ' (hd _) (hd _) hp hA.1 hA.2.1) (fun _ => ⟨by rw [s3]; exact hA.last, by
      have := hE false i le_rfl (by omega)
      rw [show i + 1 = K by omega, mK] at this
      rw [show i + 1 = K by omega]; omega⟩) (w1 false)
    rw [ite_eq_left (fanAboveHumpShort_zone_last.2 (by omega)), ← e1] at key
    rw [fanAboveHumpTwo_behind (by omega), fanAboveHumpTwo_after_last i false]
    unfold fanAboveHumpTwoBehind
    rw [show i + 1 = K by omega] at key ⊢
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add, Bool.not_false] at key ⊢
    linarith
  | r + 1, i, J, d, hr, hA, hd, hp, hJ, hE => by
    obtain ⟨u, u0, e1, e2, w1, -, -⟩ := h.gap (show i < K by omega)
    have l1 := (fanAboveHumpShort_fits (show i < K by omega) t false).2.2
    have l3 : fanAboveHumpShortZone K (i + 1) ≠ 13 := fun e => absurd (fanAboveHumpShort_zone_last.1 e) (by omega)
    have hJ' : J = true → d false ≠ 0 ∧ d true ≠ 0 := fun j => ⟨hJ j _, hJ j _⟩
    obtain ⟨s1, s2, s3⟩ := fanAboveHumpTwo_same hJ'
    have key := fanAboveHumpShort_round l1 s1 (m2 false i) (m2 true i) (n2 (i + 1)) (fanAboveHumpTwo_outer hJ' (hd _) (hd _) hp hA.1 hA.2.1) (fun e => absurd e l3) (w1 false)
    rw [ite_eq_right l3, ← e1, ← e2, s3] at key
    have ih := fanAboveHumpShort_tail h m2 n2 mK r (i + 1) _ (fun a => m a i + n (i + 1)) (by omega) hA.next (fun a => hE a i le_rfl (by omega)) (by have := hd false; have := hd true; show (m false i + n (i + 1)) % 2 = (m true i + n (i + 1)) % 2; omega) (fun j a => by
      rcases fanAboveHumpTwo_join_pos (g := fun a => m a i) j with h | h
      · show m a i + n (i + 1) ≠ 0; omega
      · have := h a; show m a i + n (i + 1) ≠ 0; omega) (fun a j h1 h2 => hE a j (by omega) h2)
    rw [fanAboveHumpTwo_behind (by omega), fanAboveHumpTwo_after r i false]
    simp only [Bool.not_false] at key ih ⊢
    linarith

/-- **The columns between `s` and `t`** against the rest of a tour. -/
theorem fanAboveHumpShort_rest (h : FanAboveHumpShortWeights t μ K ρ σ D) (m2 : ∀ a j, m a j ≤ 2) (n2 : ∀ i, n i ≤ 2) (mK : ∀ a, m a K = 0) {y : ℕ} {b' w : Bool} (hw : w = decide (2 * y = K + 2)) : ∀ (k i r : ℕ) (f J : Bool) (d : Bool → ℕ), i + k + 1 = y → y ≤ K → i + r + 1 = K → FanAboveHumpTwoAhead n m r i J → (∀ a, (d a + m a i) % 2 = 0) → (d f + d (!f)) % 2 = 1 → (J = true → ∀ a, d a ≠ 0) →
    (∀ a j, i ≤ j → j < K → (m a j + n (j + 1) + m a (j + 1) + if a = b' ∧ j + 1 = y then 1 else 0) % 2 = 0) → fanAboveHumpShortRest K (fanAboveHumpShortOwn t w μ K) (fanAboveHumpShortHold μ K y) ρ σ D b' k i f ≤ 199 / 100 * fanAboveHumpTwoAfter ρ σ n m r i + fanAboveHumpTwoReal (fanAboveHumpShortPot t w (fanAboveHumpShortZone K i) (fanAboveHumpTwoState (d f) (d (!f)) J)) ((μ * fanAboveHumpTwoSize K i)) (D i)
  | 0, i, r, f, J, d, hy, hK, hr, hA, hd, hp, hJ, hE => by
    have hJ' : J = true → d f ≠ 0 ∧ d (!f) ≠ 0 := fun j => ⟨hJ j _, hJ j _⟩
    obtain ⟨s1, s2, s3⟩ := fanAboveHumpTwo_state hJ'
    obtain ⟨u, u0, e1, e2, w1, -, -⟩ := h.gap (show i < K by omega)
    have l2 := (fanAboveHumpShort_fits (show i < K by omega) t w).2.1 (by rw [hw, decide_eq_decide]; omega)
    have hm := fanAboveHumpTwo_moves hJ' (hd _) (hd _) hp (hA.both f).1
    obtain ⟨a, ha⟩ : ∃ a, a = (b' != f) := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = fanAboveHumpShortStop (fanAboveHumpShortHold μ K y) σ D i f a := ⟨_, rfl⟩
    have side : ∀ x : ℕ, (x + if a then 0 else 1) = x + (if f = b' then 1 else 0) ∧ (x + if a then 1 else 0) = x + if (!f) = b' then 1 else 0 := by
      intro x; subst ha; cases b' <;> cases f <;> simp
    have q1 := hE f i le_rfl (by omega)
    have q2 := hE (!f) i le_rfl (by omega)
    have q3 := hd f
    have q4 := hd (!f)
    simp only [show i + 1 = y by omega, and_true] at q1 q2
    have p1 : (m f i + n (i + 1) + if a then 0 else 1) % 2 = (m (!f) i + n (i + 1) + if a then 1 else 0) % 2 := by
      cases a <;> simp <;> omega
    have hold : fanAboveHumpShortHold μ K y = (if fanAboveHumpShortZone K (i + 1) = 13 then 3 / 2 else 3) * (2 * (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.2 * u) := by
      rw [← e2, fanAboveHumpShortHold, show y = i + 1 by omega]
      by_cases h0 : i + 1 = K
      · rw [ite_eq_left h0, ite_eq_left (fanAboveHumpShort_zone_last.2 h0.ge)]
      · rw [ite_eq_right h0, ite_eq_right fun e => h0 (by have := fanAboveHumpShort_zone_last.1 e; omega)]
    have choice : if c = a then (if c then D i + σ (!f) i else σ f i) + (if fanAboveHumpShortZone K (i + 1) = 13 then 3 / 2 else 3) * (2 * (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.2 * u) ≤ if c then σ f i else D i + σ (!f) i else (if c then D i + σ (!f) i else σ f i) ≤ (if c then σ f i else D i + σ (!f) i) + (if fanAboveHumpShortZone K (i + 1) = 13 then 3 / 2 else 3) * (2 * (fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.2 * u) := by
      rw [← hold]
      unfold fanAboveHumpShortStop at hc
      by_cases h1 : fanAboveHumpTwoPay σ D i f (!a) ≤ fanAboveHumpTwoPay σ D i f a + fanAboveHumpShortHold μ K y
      · rw [ite_eq_left h1] at hc
        subst hc
        rw [ite_eq_right (by cases a <;> simp)]
        unfold fanAboveHumpTwoPay at h1
        cases a <;> simpa using h1
      · rw [ite_eq_right h1] at hc
        subst hc
        rw [ite_eq_left rfl]
        unfold fanAboveHumpTwoPay at h1
        cases c <;> simp at h1 ⊢ <;> linarith
    have rest : fanAboveHumpShortRest K (fanAboveHumpShortOwn t w μ K) (fanAboveHumpShortHold μ K y) ρ σ D b' 0 i f = (if c then D i + σ (!f) i else σ f i) + (if c = a then D (i + 1) else 0) + fanAboveHumpTwoBehind K ρ σ (i + 1) := by
      rw [fanAboveHumpShortRest, ← ha, ← hc]; rfl
    rw [rest, h.next (by omega) f]
    rcases r with _ | r
    · have key := fanAboveHumpShort_last l2 s1 (m2 f i) (m2 (!f) i) (n2 (i + 1)) hm (w1 f) p1 (fun _ => ⟨by rw [s3, fanAboveHumpTwo_join_side J fun a => m a i]; exact hA.last, by
        rw [show y = K by omega, mK] at q1
        rw [(side _).1, show i + 1 = K by omega]; exact (by simpa using q1)⟩) choice
      rw [ite_eq_left (fanAboveHumpShort_zone_last.2 (by omega)), ← e1] at key
      rw [fanAboveHumpTwo_after_last i f]
      unfold fanAboveHumpTwoBehind
      rw [show Finset.Ico (i + 1) K = ∅ from by rw [show i + 1 = K by omega]; exact Finset.Ico_self _, Finset.sum_empty, zero_add]
      rw [show ρ K = ρ (i + 1) by rw [show i + 1 = K by omega]]
      linarith
    · have l3 : fanAboveHumpShortZone K (i + 1) ≠ 13 := fun e => absurd (fanAboveHumpShort_zone_last.1 e) (by omega)
      have key := fanAboveHumpShort_last l2 s1 (m2 f i) (m2 (!f) i) (n2 (i + 1)) hm (w1 f) p1 (fun e => absurd e l3) choice
      rw [ite_eq_right l3, ← e1, ← e2, s3, fanAboveHumpTwo_join_side J fun a => m a i] at key
      have ih := fanAboveHumpShort_tail h m2 n2 mK r (i + 1) _ (fun a => m a i + n (i + 1) + if a = b' then 1 else 0) (by omega) hA.next (fun a => by
          have := hE a i le_rfl (by omega)
          simp only [show i + 1 = y by omega, and_true] at this ⊢
          omega) (by
          rw [(side _).1, (side _).2] at p1
          cases f
          · exact p1
          · exact p1.symm) (fun j a => by
          rcases fanAboveHumpTwo_join_pos (g := fun a => m a i) j with h | h
          · show m a i + n (i + 1) + _ ≠ 0; omega
          · have := h a; show m a i + n (i + 1) + _ ≠ 0; omega) (fun a j h1 h2 => by
          have := hE a j (by omega) h2
          rwa [ite_eq_right (by omega), add_zero] at this)
      have e : fanAboveHumpTwoSame (m false i + n (i + 1) + if false = b' then 1 else 0) (m true i + n (i + 1) + if true = b' then 1 else 0) (fanAboveHumpTwoJoin J (m false i) (m true i) (n (i + 1))) = fanAboveHumpTwoSame (m f i + n (i + 1) + if a then 0 else 1) (m (!f) i + n (i + 1) + if a then 1 else 0) (fanAboveHumpTwoJoin J (m false i) (m true i) (n (i + 1))) := by
        have p1' := p1
        rw [(side _).1, (side _).2] at p1' ⊢
        cases f
        · rfl
        · exact fanAboveHumpTwo_same_swap _ p1'.symm
      simp only [e] at ih
      rw [fanAboveHumpTwo_after r i f]
      linarith
  | k + 1, i, r, f, J, d, hy, hK, hr, hA, hd, hp, hJ, hE => by
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hJ' : J = true → d f ≠ 0 ∧ d (!f) ≠ 0 := fun j => ⟨hJ j _, hJ j _⟩
    obtain ⟨s1, s2, s3⟩ := fanAboveHumpTwo_state hJ'
    obtain ⟨u, u0, e1, e2, w1, -, -⟩ := h.gap (show i < K by omega)
    have l1 := ((fanAboveHumpShort_fits (show i < K by omega) t w).1 (by omega) (fun h => by rw [hw, decide_eq_true_eq] at h; omega)).1
    have hm := fanAboveHumpTwo_moves hJ' (hd _) (hd _) hp (hA.both f).1
    obtain ⟨c, hc⟩ : ∃ c, c = fanAboveHumpShortGo (fanAboveHumpShortOwn t w μ K) σ D i f := ⟨_, rfl⟩
    have choice : (if c then D i + σ (!f) i else σ f i) ≤ (if c then σ f i else D i + σ (!f) i) + (if c then -(fanAboveHumpShortLean t w K i : ℝ) else fanAboveHumpShortLean t w K i) * ((fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.2 * u) := by
      have own : fanAboveHumpShortOwn t w μ K i = (fanAboveHumpShortLean t w K i : ℝ) * ((fanAboveHumpTwoType t (fanAboveHumpShortKind K i)).2.2 * u) := by
        rw [fanAboveHumpShortOwn, e2]; ring
      unfold fanAboveHumpShortGo at hc
      cases c
      · have := not_lt.1 (decide_eq_false_iff_not.1 hc.symm)
        rw [own] at this
        simpa using this
      · have := (decide_eq_true_iff.1 hc.symm).le
        rw [own] at this
        simp only [ite_true, neg_mul]
        linarith
    have key := fanAboveHumpShort_step l1 s1 (m2 f i) (m2 (!f) i) (n2 (i + 1)) hm (w1 f) choice rfl
    rw [← e1, ← e2, s3, fanAboveHumpTwo_join_side J fun a => m a i, ← h.next (by omega) f] at key
    have q3 := hd f
    have q4 := hd (!f)
    have ih := fanAboveHumpShort_rest h m2 n2 mK (y := y) (b' := b') hw k (i + 1) r (if c then f else !f) _ (fun a => m a i + n (i + 1)) (by omega) hK (by omega) hA.next (fun a => by
        have := hE a i le_rfl (by omega)
        rwa [ite_eq_right (by omega), add_zero] at this) (by
        cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_not] <;> omega) (fun j a => by
        rcases fanAboveHumpTwo_join_pos (g := fun a => m a i) j with h | h
        · show m a i + n (i + 1) ≠ 0; omega
        · have := h a; show m a i + n (i + 1) ≠ 0; omega) (fun a j h1 h2 => hE a j (by omega) h2)
    rw [fanAboveHumpShortRest, ← hc, fanAboveHumpTwo_after r i f]
    unfold fanAboveHumpTwoPay
    cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_not] at key ih ⊢ <;> linarith
end

end Whole

section Total

variable {t : Bool} {μ : ℝ} {K : ℕ} {ρ : ℕ → ℝ} {σ : Bool → ℕ → ℝ} {D : ℕ → ℝ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}

/-- The first column. -/
theorem FanAboveHumpShortWeights.start (h : FanAboveHumpShortWeights t μ K ρ σ D) : μ ≤ ρ 0 ∧ ρ 0 ≤ 3 * μ ∧ fanAboveHumpTwoSize K 0 = 1 := by
  have := h.rung 0 (Nat.zero_le _)
  have e : fanAboveHumpTwoSize K 0 = 1 := by simp [fanAboveHumpTwoSize]
  rw [e, mul_one] at this
  exact ⟨this.1, this.2, e⟩

/-- Its zone. -/
theorem fanAboveHumpShort_zone_zero (hK : 0 < K) : fanAboveHumpShortZone K 0 = 0 := by
  unfold fanAboveHumpShortZone; split_ifs <;> omega

/-- The numbers of the first column. -/
theorem fanAboveHumpShort_first_left (n : ℕ) (hn : n ≤ 2) (t : Bool) : 1000 - 1990 * (n : ℤ) ≤ fanAboveHumpShortLeft t 0 (fanAboveHumpTwoSame n n (n != 0)) ∧ 3 * (1000 - 1990 * (n : ℤ)) ≤ fanAboveHumpShortLeft t 0 (fanAboveHumpTwoSame n n (n != 0)) := by
  interval_cases n <;> revert t <;> decide

/-- The same at the first column. -/
theorem fanAboveHumpShort_trips_zero (h : FanAboveHumpShortWeights t μ K ρ σ D) (n2 : ∀ i, n i ≤ 2) (hi : 0 < K) :
    fanAboveHumpTwoBefore ρ σ 0 ≤ 199 / 100 * fanAboveHumpTwoUpto ρ σ n m 0 + fanAboveHumpShortLeft t (fanAboveHumpShortZone K 0) (fanAboveHumpTwoSame (fanAboveHumpTwoDeg n m false 0) (fanAboveHumpTwoDeg n m true 0) (fanAboveHumpTwoTied n m 0)) / 1000 * (μ * fanAboveHumpTwoSize K 0) := by
  obtain ⟨r1, r2, r3⟩ := h.start
  have μ0 := h.pos
  obtain ⟨k1, k2⟩ := fanAboveHumpShort_first_left (n 0) (n2 0) t
  rw [fanAboveHumpShort_zone_zero hi, r3]
  simp only [fanAboveHumpTwoBefore, Finset.range_zero, Finset.sum_empty, zero_add, fanAboveHumpTwoUpto, fanAboveHumpTwoDeg, fanAboveHumpTwoTied]
  generalize fanAboveHumpShortLeft t 0 (fanAboveHumpTwoSame (n 0) (n 0) (n 0 != 0)) = L at k1 k2 ⊢
  have c1 : 1000 - 1990 * (n 0 : ℝ) ≤ L := by exact_mod_cast k1
  have c2 : 3 * (1000 - 1990 * (n 0 : ℝ)) ≤ L := by exact_mod_cast k2
  have a1 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ 3 * μ - ρ 0 by linarith)
  have a2 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ ρ 0 - μ by linarith)
  linarith

/-- **The round trip before `s`** against the first part of a tour. -/
theorem fanAboveHumpShort_trips (h : FanAboveHumpShortWeights t μ K ρ σ D) (m2 : ∀ a j, m a j ≤ 2) (n2 : ∀ i, n i ≤ 2) (hA : FanAboveHumpTwoAhead n m (K - 1) 0 (n 0 != 0)) :
    ∀ i < K, (∀ a, ∀ j < i, (fanAboveHumpTwoDeg n m a j + m a j) % 2 = 0) → fanAboveHumpTwoDeg n m false i % 2 = fanAboveHumpTwoDeg n m true i % 2 ∧
      fanAboveHumpTwoBefore ρ σ i ≤ 199 / 100 * fanAboveHumpTwoUpto ρ σ n m i + fanAboveHumpShortLeft t (fanAboveHumpShortZone K i) (fanAboveHumpTwoSame (fanAboveHumpTwoDeg n m false i) (fanAboveHumpTwoDeg n m true i) (fanAboveHumpTwoTied n m i)) / 1000 * (μ * fanAboveHumpTwoSize K i)
  | 0, hi, _ => ⟨rfl, fanAboveHumpShort_trips_zero h n2 hi⟩
  | i + 1, hi, hE => by
    obtain ⟨p, ih⟩ := fanAboveHumpShort_trips h m2 n2 hA i (by omega) fun a j hj => hE a j (by omega)
    have q1 := hE false i (by omega)
    have q2 := hE true i (by omega)
    refine ⟨by show (m false i + n (i + 1)) % 2 = (m true i + n (i + 1)) % 2; omega, ?_⟩
    obtain ⟨u, u0, e1, e2, w1, -, -⟩ := h.gap (show i < K by omega)
    have l1 := (fanAboveHumpShort_fits (show i < K by omega) t false).2.2
    have l3 : fanAboveHumpShortZone K (i + 1) ≠ 13 := fun e => absurd (fanAboveHumpShort_zone_last.1 e) (by omega)
    have A := fanAboveHumpTwo_ahead hA i (K - 1 - i) (by omega)
    have hJ' : fanAboveHumpTwoTied n m i = true → _ := fun j => And.intro (fanAboveHumpTwo_tied j false) (fanAboveHumpTwo_tied j true)
    obtain ⟨s1, s2, s3⟩ := fanAboveHumpTwo_same hJ'
    have key := fanAboveHumpShort_trip l1 s1 (m2 false i) (m2 true i) (n2 (i + 1)) (fanAboveHumpTwo_outer hJ' q1 q2 p A.1 A.2.1) (fun e => absurd e l3) (w1 false)
    rw [ite_eq_right l3, ← e1, ← e2, s3] at key
    unfold fanAboveHumpTwoBefore at ih ⊢
    rw [Finset.sum_range_succ, fanAboveHumpTwoUpto]
    simp only [Bool.not_false] at key
    show _ ≤ _ + (fanAboveHumpShortLeft t (fanAboveHumpShortZone K (i + 1)) (fanAboveHumpTwoSame (m false i + n (i + 1)) (m true i + n (i + 1)) (fanAboveHumpTwoJoin (fanAboveHumpTwoTied n m i) (m false i) (m true i) (n (i + 1)))) : ℝ) / 1000 * _
    linarith

/-- **From `s` to `t`**, `s` in the earlier column. -/
theorem fanAboveHumpShort_total (h : FanAboveHumpShortWeights t μ K ρ σ D) {b b' : Bool} {x k : ℕ} (hy : x + k + 1 ≤ K) (H : FanAboveHumpTwoTours K b x b' (x + k + 1) m n) :
    fanAboveHumpTwoBefore ρ σ x + fanAboveHumpShortRest K (fanAboveHumpShortOwn t (decide (2 * (x + k + 1) = K + 2)) μ K) (fanAboveHumpShortHold μ K (x + k + 1)) ρ σ D b' k x (!b) ≤ 199 / 100 * fanAboveHumpCost ρ σ n m K 0 := by
  have A := fanAboveHumpTwo_ahead H.join x (K - 1 - x) (by omega)
  have ev := fun a => H.even a x (by omega)
  simp only [show ¬ x = x + k + 1 by omega, and_false, ite_false, add_zero, and_true] at ev
  have par : fanAboveHumpTwoDeg n m false x % 2 = fanAboveHumpTwoDeg n m true x % 2 := by
    rcases x with _ | x
    · rfl
    · exact (fanAboveHumpShort_trips h H.side H.rung H.join (x + 1) (by omega) fun a j hj => by
        have := H.even a j (by omega)
        rwa [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero] at this).1
  have par' : fanAboveHumpTwoDeg n m b x % 2 = fanAboveHumpTwoDeg n m (!b) x % 2 := by cases b; exacts [par, par.symm]
  have rest := fanAboveHumpShort_rest h H.side H.rung H.last (y := x + k + 1) (b' := b') rfl k x (K - 1 - x) (!b) _ (fun a => fanAboveHumpTwoDeg n m a x + if a = b then 1 else 0) rfl hy (by omega) A
    (fun a => by have := ev a; show (fanAboveHumpTwoDeg n m a x + (if a = b then 1 else 0) + m a x) % 2 = 0; omega)
    (by simp only [Bool.not_not, ite_true, show ¬ (!b) = b by cases b <;> simp, ite_false]; omega) (fun j a => by have := fanAboveHumpTwo_tied j a; show fanAboveHumpTwoDeg n m a x + _ ≠ 0; omega)
    (fun a j h1 h2 => by
      have := H.even a (j + 1) (by omega)
      rw [ite_eq_right (by omega), add_zero] at this
      have e : fanAboveHumpTwoDeg n m a (j + 1) = m a j + n (j + 1) := rfl
      rw [e] at this; exact this)
  simp only [Bool.not_not, ite_true, show ¬ (!b) = b by cases b <;> simp, ite_false, add_zero] at rest
  rw [fanAboveHumpTwo_cut x (K - 1 - x) (by omega)]
  rcases x with _ | x
  · obtain ⟨r1, r2, r3⟩ := h.start
    have key := fanAboveHumpShort_zero t (decide (2 * (0 + k + 1) = K + 2)) (H.rung 0) (u := μ / 2) (D := D 0) (by linarith [h.pos]) (by rw [h.zero]; linarith) (by rw [h.zero]; linarith)
    rw [fanAboveHumpShort_zone_zero (by omega), r3, mul_one] at rest
    simp only [fanAboveHumpTwoBefore, Finset.range_zero, Finset.sum_empty, zero_add, fanAboveHumpTwoUpto, fanAboveHumpTwoDeg, fanAboveHumpTwoTied] at rest key ⊢
    rw [show 2 * (μ / 2) = μ by ring] at key
    rw [h.zero] at rest key
    linarith
  · obtain ⟨p, tr⟩ := fanAboveHumpShort_trips h H.side H.rung H.join x (by omega) fun a j hj => by
      have := H.even a j (by omega)
      rwa [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero] at this
    have ev' := fun a => H.even a x (by omega)
    simp only [show ¬ x = x + 1 by omega, show ¬ x = x + 1 + k + 1 by omega, and_false, ite_false, add_zero] at ev'
    obtain ⟨u, u0, e1, e2, -, w1, w2⟩ := h.gap (show x < K by omega)
    have l1 := ((fanAboveHumpShort_fits (show x < K by omega) t (decide (2 * (x + 1 + k + 1) = K + 2))).1 (by omega) (fun h => by rw [decide_eq_true_eq] at h; omega)).2
    have A' := fanAboveHumpTwo_ahead H.join x (K - 1 - x) (by omega)
    have hJ' : fanAboveHumpTwoTied n m x = true → _ := fun j => And.intro (fanAboveHumpTwo_tied j (!b)) (fanAboveHumpTwo_tied j b)
    have p' : fanAboveHumpTwoDeg n m (!b) x % 2 = fanAboveHumpTwoDeg n m b x % 2 := by cases b; exacts [p.symm, p]
    obtain ⟨s1, s2, s3⟩ := fanAboveHumpTwo_same hJ'
    have both := A'.both (!b)
    rw [Bool.not_not] at both
    have w1' := w1 (!b)
    have w2' := w2 (!b)
    rw [Bool.not_not] at w1' w2'
    have key := fanAboveHumpShort_start l1 s1 (H.side (!b) x) (H.side b x) (H.rung (x + 1)) (fanAboveHumpTwo_outer hJ' (ev' _) (ev' _) p' both.1 both.2) w1' (h.back (x + 1) (by omega)).2 w2'
    have join := fanAboveHumpTwo_join_side (fanAboveHumpTwoTied n m x) (fun a => m a x) (n (x + 1)) (!b)
    simp only [Bool.not_not] at join
    have same : fanAboveHumpTwoSame (fanAboveHumpTwoDeg n m (!b) x) (fanAboveHumpTwoDeg n m b x) (fanAboveHumpTwoTied n m x) = fanAboveHumpTwoSame (fanAboveHumpTwoDeg n m false x) (fanAboveHumpTwoDeg n m true x) (fanAboveHumpTwoTied n m x) := by
      cases b
      · exact fanAboveHumpTwo_same_swap _ p'
      · rfl
    rw [← e1, ← e2, s3, join, same] at key
    have both1 := fanAboveHump_sides (!b) fun a => σ a x
    have both2 := fanAboveHump_sides (!b) fun a => (m a x : ℝ) * σ a x
    rw [Bool.not_not] at both1 both2
    unfold fanAboveHumpTwoBefore at tr ⊢
    rw [Finset.sum_range_succ, fanAboveHumpTwoUpto, both1, both2]
    simp only [fanAboveHumpTwoDeg, fanAboveHumpTwoTied] at rest
    linarith

/-- **`s` and `t` in one column.** -/
theorem fanAboveHumpShort_loop (h : FanAboveHumpShortWeights false μ K ρ σ D) (hK : 0 < K) {b : Bool} {x : ℕ} (hx : x ≤ K) (H : FanAboveHumpTwoTours K b x (!b) x m n) : fanAboveHumpTwoLoop K ρ σ D x ≤ 199 / 100 * fanAboveHumpCost ρ σ n m K 0 := by
  have ev : ∀ a, (fanAboveHumpTwoDeg n m a x + m a x + 1) % 2 = 0 := fun a => by
    have := H.even a x hx
    cases a <;> cases b <;> simp at this ⊢ <;> omega
  have behind : x < K → fanAboveHumpTwoDeg n m false x % 2 = fanAboveHumpTwoDeg n m true x % 2 → fanAboveHumpTwoBehind K ρ σ x ≤ 199 / 100 * fanAboveHumpTwoAfter ρ σ n m (K - 1 - x) x + fanAboveHumpShortTail false (fanAboveHumpShortZone K x) (fanAboveHumpTwoSame (fanAboveHumpTwoDeg n m false x + 1) (fanAboveHumpTwoDeg n m true x + 1) (fanAboveHumpTwoTied n m x)) / 1000 * (μ * fanAboveHumpTwoSize K x) := fun hx' p =>
    fanAboveHumpShort_tail h H.side H.rung H.last (K - 1 - x) x _ (fun a => fanAboveHumpTwoDeg n m a x + 1) (by omega) (fanAboveHumpTwo_ahead H.join x _ (by omega)) (fun a => by have := ev a; show (fanAboveHumpTwoDeg n m a x + 1 + m a x) % 2 = 0; omega)
      (by show (fanAboveHumpTwoDeg n m false x + 1) % 2 = (fanAboveHumpTwoDeg n m true x + 1) % 2; omega) (fun _ a => Nat.succ_ne_zero _) fun a j h1 h2 => by
        have := H.even a (j + 1) (by omega)
        rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero] at this
        exact this
  unfold fanAboveHumpTwoLoop
  rcases x with _ | x
  · have key := behind hK rfl
    obtain ⟨r1, r2, r3⟩ := h.start
    have k1 := (fanAboveHumpShort_first_ok ⟨n 0, by have := H.rung 0; omega⟩).1
    have c1 : 1000 * (fanAboveHumpShortTail false 0 (fanAboveHumpTwoSame (n 0 + 1) (n 0 + 1) (n 0 != 0)) : ℝ) ≤ 1990000 * (n 0 : ℝ) := by exact_mod_cast k1
    rw [fanAboveHumpShort_zone_zero hK, r3, mul_one] at key
    rw [ite_eq_left rfl, ite_eq_left (Or.inl rfl), ite_eq_right hK.ne, fanAboveHumpTwo_cut 0 (K - 1 - 0) (by omega)]
    simp only [fanAboveHumpTwoUpto, fanAboveHumpTwoDeg, fanAboveHumpTwoTied] at key ⊢
    have c2 := mul_le_mul_of_nonneg_right c1 h.pos
    have : (n 0 : ℝ) * μ ≤ n 0 * ρ 0 := mul_le_mul_of_nonneg_left r1 (Nat.cast_nonneg _)
    linarith
  · obtain ⟨p, tr⟩ := fanAboveHumpShort_trips h H.side H.rung H.join x (by omega) fun a j hj => by
      have := H.even a j (by omega)
      rwa [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero] at this
    have ev' := fun a => H.even a x (by omega)
    simp only [show ¬ x = x + 1 by omega, and_false, ite_false, add_zero] at ev'
    obtain ⟨u, u0, e1, e2, w0, w1, w2⟩ := h.gap (show x < K by omega)
    have l1 := (fanAboveHumpShort_fits (show x < K by omega) false false).2.2
    have A' := fanAboveHumpTwo_ahead H.join x (K - 1 - x) (by omega)
    have hJ' : fanAboveHumpTwoTied n m x = true → _ := fun j => And.intro (fanAboveHumpTwo_tied j false) (fanAboveHumpTwo_tied j true)
    obtain ⟨s1, s2, s3⟩ := fanAboveHumpTwo_same hJ'
    have out := fanAboveHumpTwo_outer hJ' (ev' _) (ev' _) p A'.1 A'.2.1
    rw [ite_eq_right (Nat.succ_ne_zero x)]
    unfold fanAboveHumpTwoBefore at tr ⊢
    rw [Finset.sum_range_succ]
    by_cases hK' : x + 1 = K
    · have key := fanAboveHumpShort_trip l1 s1 (H.side false x) (H.side true x) (H.rung (x + 1)) out (fun _ => by
        have := ev false
        rw [show m false (x + 1) = 0 by rw [hK']; exact H.last _] at this
        simp only [fanAboveHumpTwoDeg] at this; omega) (w0 false)
      rw [ite_eq_left (fanAboveHumpShort_zone_last.2 hK'.ge), ← e1] at key
      rw [ite_eq_left (Or.inr hK'), ite_eq_left hK', fanAboveHumpTwo_cut x (K - 1 - x) (by omega), show K - 1 - x = 0 by omega, fanAboveHumpTwo_after_last x false]
      simp only [Bool.not_false] at key ⊢
      linarith
    · have l3 : fanAboveHumpShortZone K (x + 1) ≠ 13 := fun e => absurd (fanAboveHumpShort_zone_last.1 e) (by omega)
      have key := fanAboveHumpShort_pair l1 l3 s1 (H.side false x) (H.side true x) (H.rung (x + 1)) out (w1 false) (h.back (x + 1) (by omega)).2 (w2 false)
      rw [← e1, ← e2, s3] at key
      have b1 := behind (by omega) (by have := ev' false; have := ev' true; show (m false x + n (x + 1)) % 2 = (m true x + n (x + 1)) % 2; omega)
      rw [ite_eq_right (by omega), ite_eq_right hK', fanAboveHumpTwo_cut (x + 1) (K - 1 - (x + 1)) (by omega), fanAboveHumpTwoUpto]
      have d1 : ∀ a, fanAboveHumpTwoDeg n m a (x + 1) = m a x + n (x + 1) := fun a => rfl
      simp only [d1, fanAboveHumpTwoTied, Bool.not_false] at key b1 ⊢
      linarith

end Total

/-! ## The rule as a plan -/

section Plan

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K i j : ℕ} {c : Bool → ℕ → V} {b b' f : Bool} {ν w : Sym2 V → ℝ}


/-- What the robot pays, on a ladder. -/
noncomputable def fanAboveHumpShortPrice (c : Bool → ℕ → V) (K : ℕ) (β : ℕ → ℝ) (γ : ℝ) (b' : Bool) (k i : ℕ) (f : Bool) (w : Sym2 V → ℝ) : ℝ := fanAboveHumpShortRest K β γ (rungsRung c w) (rungsSide c w) (rungsLeft c w) b' k i f

/-- **The rule from a finished column on**, for any thresholds. -/
theorem fanAboveHumpShort_plan (H : RungsLadder G B K c) (β : ℕ → ℝ) (γ : ℝ) (b' : Bool) : ∀ (k i : ℕ) (f : Bool) (ν : Sym2 V → ℝ), i + k + 1 ≤ K →
    FanAboveEndPlan G B (FanAboveHumpTwoSeen c ν i) (c f i) (c b' (i + k + 1)) (FanAboveHumpTwoFrom c K (i + 1)) (fanAboveHumpShortPrice c K β γ b' k i f)
  | 0, i, f, ν, hi => by
    have left : ∀ w, FanAboveHumpTwoSeen c ν i w → rungsLeft c w i = rungsLeft c ν i := fun w hw => fanAboveHumpTwo_left_congr i (fun k hk => hw.rung hk) fun a k hk => hw.side a hk.le
    obtain ⟨a, ha⟩ : ∃ a, a = (b' != f) := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = fanAboveHumpShortStop γ (rungsSide c ν) (rungsLeft c ν) i f a := ⟨_, rfl⟩
    have stop : ∀ w, FanAboveHumpTwoSeen c ν i w → fanAboveHumpShortStop γ (rungsSide c w) (rungsLeft c w) i f a = g := fun w hw => by
      have e : ∀ g, fanAboveHumpTwoPay (rungsSide c w) (rungsLeft c w) i f g = fanAboveHumpTwoPay (rungsSide c ν) (rungsLeft c ν) i f g := fun g => by
        unfold fanAboveHumpTwoPay; rw [left w hw, hw.side _ le_rfl, hw.side _ le_rfl]
      rw [hg]; unfold fanAboveHumpShortStop; rw [e, e]
    have price : ∀ w, FanAboveHumpTwoSeen c ν i w → fanAboveHumpShortPrice c K β γ b' 0 i f w = fanAboveHumpTwoPay (rungsSide c w) (rungsLeft c w) i f g + (if g = a then rungsLeft c w (i + 1) else 0) + fanAboveHumpTwoBehind K (rungsRung c w) (rungsSide c w) (i + 1) := fun w hw => by
      unfold fanAboveHumpShortPrice fanAboveHumpShortRest; rw [← ha, stop w hw]
    obtain ⟨L, l1, l2⟩ := fanAboveHumpTwo_cross H ν (show i < K by omega) f g
    refine fanAboveEnd_after l1 (U₁ := FanAboveHumpTwoFrom c K (i + 1)) (fun μ => ?_) fun v hv => Or.inr hv
    obtain ⟨T, t1, t2, t3⟩ := fanAboveHumpTwo_round_walk H (show i + 1 ≤ K by omega) (!b')
    rw [Bool.not_not] at t1
    by_cases h : g = a
    · have side : (if g then !f else f) = b' := by subst h; rw [ha]; cases b' <;> cases f <;> rfl
      rw [side] at l1 ⊢
      obtain ⟨M, m1, m2⟩ := fanAboveHumpTwo_way H (fanAboveHumpTwoMerge c i ν μ) (i + 1) (by omega) b'
      obtain ⟨N, n1, n2, n3⟩ := longRungs_glue m1 t1
      refine fanAboveEnd_fixed n1 (fun v hv => ?_) fun w hw => ?_
      · obtain ⟨a, j, j1, j2, rfl⟩ := hv
        exact (n3 _).2 (Or.inr (t3 a j j1 j2))
      · obtain ⟨hw, hμ⟩ := hw
        obtain ⟨r, s⟩ := fanAboveHumpTwo_known hw hμ (fanAboveHumpTwo_ends l1).2
        rw [price w hw, l2 w hw, n2, t2, m2 w r s, ite_eq_left h]; linarith
    · have side : (if g then !f else f) = !b' := by
        have : g = !a := by revert h; cases g <;> cases a <;> simp
        rw [this, ha]; cases b' <;> cases f <;> rfl
      rw [side] at l1 ⊢
      refine fanAboveEnd_fixed t1 (fun v hv => ?_) fun w hw => ?_
      · obtain ⟨a, j, j1, j2, rfl⟩ := hv
        exact t3 a j j1 j2
      · rw [price w hw.1, l2 w hw.1, t2, ite_eq_right h]; linarith
  | k + 1, i, f, ν, hi => by
    have left : ∀ w, FanAboveHumpTwoSeen c ν i w → rungsLeft c w i = rungsLeft c ν i := fun w hw => fanAboveHumpTwo_left_congr i (fun k hk => hw.rung hk) fun a k hk => hw.side a hk.le
    obtain ⟨g, hg⟩ : ∃ g, g = fanAboveHumpShortGo β (rungsSide c ν) (rungsLeft c ν) i f := ⟨_, rfl⟩
    have price : ∀ w, FanAboveHumpTwoSeen c ν i w → fanAboveHumpShortPrice c K β γ b' (k + 1) i f w = fanAboveHumpTwoPay (rungsSide c w) (rungsLeft c w) i f g + rungsLeft c w (i + 1) + fanAboveHumpShortPrice c K β γ b' k (i + 1) (if g then f else !f) w := fun w hw => by
      have go : fanAboveHumpShortGo β (rungsSide c w) (rungsLeft c w) i f = g := by
        rw [hg]; unfold fanAboveHumpShortGo; rw [left w hw, hw.side _ le_rfl, hw.side _ le_rfl]
      unfold fanAboveHumpShortPrice; rw [fanAboveHumpShortRest, go]
    obtain ⟨L, l1, l2⟩ := fanAboveHumpTwo_cross H ν (show i < K by omega) f g
    obtain ⟨e, he⟩ : ∃ e, e = if g then !f else f := ⟨_, rfl⟩
    have he' : (if g then f else !f) = !e := by rw [he]; cases g <;> simp
    rw [← he] at l1
    simp only [he'] at price
    refine fanAboveEnd_after l1 (U₁ := FanAboveHumpTwoFrom c K (i + 1)) (fun μ => ?_) fun v hv => Or.inr hv
    obtain ⟨M, m1, m2⟩ := fanAboveHumpTwo_way H (fanAboveHumpTwoMerge c i ν μ) (i + 1) (by omega) e
    refine fanAboveEnd_after m1 (U₁ := FanAboveHumpTwoFrom c K (i + 1 + 1)) (fun μ' => ?_) fun v hv => ?_
    · have ih := fanAboveHumpShort_plan H β γ b' k (i + 1) (!e) (fanAboveHumpTwoMerge c i ν μ') (by omega)
      rw [show i + 1 + k + 1 = i + (k + 1) + 1 by omega] at ih
      refine ih.mono (fun w hw a j hj E hE => ?_) (fun v hv => hv) fun w hw => ?_
      · obtain ⟨⟨hw, -⟩, hμ⟩ := hw
        refine fanAboveHumpTwo_merge hw hμ ?_
        rcases Nat.lt_or_ge i j with h | h
        · obtain rfl : j = i + 1 := by omega
          refine Or.inr ⟨_, ?_, hE⟩
          by_cases ha : a = e
          · rw [ha]; exact (fanAboveHumpTwo_ends m1).1
          · rw [show a = !e by revert ha; cases a <;> cases e <;> simp]; exact (fanAboveHumpTwo_ends m1).2
        · exact Or.inl ⟨a, j, h, hE⟩
      · obtain ⟨⟨hw, hμ⟩, -⟩ := hw
        obtain ⟨r, s⟩ := fanAboveHumpTwo_known hw hμ (fanAboveHumpTwo_ends l1).2
        rw [price w hw, l2 w hw, m2 w r s]; linarith
    · obtain ⟨a, j, j1, j2, rfl⟩ := hv
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · exact Or.inr ⟨a, j, h, j2, rfl⟩
      · obtain rfl : j = i + 1 := by omega
        left
        by_cases ha : a = e
        · rw [ha]; exact (fanAboveHumpTwo_ends m1).1
        · rw [show a = !e by revert ha; cases a <;> cases e <;> simp]; exact (fanAboveHumpTwo_ends m1).2

/-- **The rule, `s` in the earlier column**, for any thresholds. -/
theorem fanAboveHumpShort_ahead_plan (H : RungsLadder G B K c) (β : ℕ → ℝ) (γ : ℝ) (b b' : Bool) {x k : ℕ} (hy : x + k + 1 ≤ K) :
    FanAboveEndPlan G B (fun _ => True) (c b x) (c b' (x + k + 1)) (· ∈ B) fun w => fanAboveHumpTwoBefore (rungsRung c w) (rungsSide c w) x + fanAboveHumpShortPrice c K β γ b' k x (!b) w := by
  obtain ⟨L, l1, l2, l3⟩ := fanAboveHumpTwo_around H (show x ≤ K by omega) b
  refine fanAboveEnd_after l1 (U₁ := FanAboveHumpTwoFrom c K (x + 1)) (fun ν => ?_) fun v hv => ?_
  · exact (fanAboveHumpShort_plan H β γ b' k x (!b) ν hy).mono (fun w hw a j hj e he => hw.2 e ⟨_, l3 a j hj, he⟩) (fun v hv => hv) fun w _ => by rw [l2 w]; linarith
  · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    rcases Nat.lt_or_ge x j with h | h
    · exact Or.inr ⟨a, j, h, hj, rfl⟩
    · exact Or.inl (l3 a j h)

end Plan

/-! ## The ratio of the plan -/

section Ratio

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K x y : ℕ} {c : Bool → ℕ → V} {b b' : Bool} {w : Sym2 V → ℝ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} {Ok : (Sym2 V → ℝ) → Prop}

/-- **A ladder whose weights lie between `μ` and `3 μ` times the sizes.** -/
def FanAboveHumpShortNear (t : Bool) (μ : ℝ) (K : ℕ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) : Prop :=
  (∀ i ≤ K, μ * fanAboveHumpTwoSize K i ≤ rungsRung c w i ∧ rungsRung c w i ≤ 3 * (μ * fanAboveHumpTwoSize K i)) ∧ ∀ a, ∀ j < K, μ * fanAboveHumpTwoGap t K j ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ 3 * (μ * fanAboveHumpTwoGap t K j)

omit [DecidableEq V] in
/-- These are weights as above. -/
theorem FanAboveHumpShortNear.weights {t : Bool} {μ : ℝ} (μ0 : 0 ≤ μ) (h : FanAboveHumpShortNear t μ K c w) : FanAboveHumpShortWeights t μ K (rungsRung c w) (rungsSide c w) (rungsLeft c w) := ⟨μ0, h.1, h.2, rfl, fun _ _ => rfl⟩

omit [DecidableEq V] in
/-- The same ladder, read from its other end. -/
theorem FanAboveHumpShortNear.turn {μ : ℝ} (h : FanAboveHumpShortNear false μ K c w) : FanAboveHumpShortNear true μ K (fun a j => c a (K - j)) w := by
  refine ⟨fun i hi => ?_, fun a j hj => ?_⟩
  · have e : fanAboveHumpTwoSize K i = fanAboveHumpTwoSize K (K - i) := by unfold fanAboveHumpTwoSize; rw [show K - (K - i) = i by omega, min_comm]
    rw [e]; exact h.1 (K - i) (by omega)
  · have e : fanAboveHumpTwoGap true K j = fanAboveHumpTwoGap false K (K - (j + 1)) := by
      show fanAboveHumpTwoSize K (j + 1) = fanAboveHumpTwoSize K (K - (j + 1))
      unfold fanAboveHumpTwoSize; rw [show K - (K - (j + 1)) = j + 1 by omega, min_comm]
    have e' : rungsSide (fun a j => c a (K - j)) w a j = rungsSide c w a (K - (j + 1)) := by
      show w s(c a (K - j), c a (K - (j + 1))) = w s(c a (K - (j + 1)), c a (K - (j + 1) + 1))
      rw [show K - (j + 1) + 1 = K - j by omega, Sym2.eq_swap]
    rw [e, e']; exact h.2 a _ (by omega)

/-- **The plan has ratio `199/100`**, `s` in the earlier column. -/
theorem fanAboveHumpShort_before {t : Bool} {μ : ℝ} (μ0 : 0 ≤ μ) (H : RungsLadder G B K c) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpShortNear t μ K c w) (hxy : x < y) (hy : y ≤ K) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) (199 / 100) W := by
  obtain ⟨k, rfl⟩ : ∃ k, y = x + k + 1 := ⟨y - x - 1, by omega⟩
  obtain ⟨W, w1, w2⟩ := fanAboveHumpShort_ahead_plan H (fanAboveHumpShortOwn t (decide (2 * (x + k + 1) = K + 2)) μ K) (fanAboveHumpShortHold μ K (x + k + 1)) b b' hy
  refine ⟨W, w1, fun w => (w2 w).1.tour (w2 w).2.1, fun w hw Q hQ => ((w2 w).2.2 trivial).trans ?_⟩
  obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H (by omega) hy hQ
  have key := fanAboveHumpShort_total ((h w hw).weights μ0) hy (fanAboveHumpTwo_tours (by omega) u n2 m2)
  have cost := hc w (nn w hw)
  rw [fanAboveHump_cost_sum] at key
  simp only [zero_add] at key
  unfold fanStatesCost at cost
  unfold fanAboveHumpShortPrice
  linarith

/-- **The same, `s` and `t` in one column.** -/
theorem fanAboveHumpShort_beside {μ : ℝ} (μ0 : 0 ≤ μ) (H : RungsLadder G B K c) (hK : 0 < K) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpShortNear false μ K c w) (hx : x ≤ K) :
    ∃ W, ModesPlan G Ok B (c b x) (c (!b) x) (199 / 100) W := by
  obtain ⟨W, w1, w2⟩ := fanAboveHumpTwo_loop_plan H hK b hx
  refine ⟨W, w1, fun w => (w2 w).1.tour (w2 w).2.1, fun w hw Q hQ => ((w2 w).2.2 trivial).trans ?_⟩
  obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H hx hx hQ
  have key := fanAboveHumpShort_loop ((h w hw).weights μ0) hK hx (fanAboveHumpTwo_tours hK u n2 m2)
  have cost := hc w (nn w hw)
  rw [fanAboveHump_cost_sum] at key
  simp only [zero_add] at key
  unfold fanStatesCost at cost
  linarith

/-- **The plan for any two different nodes.** -/
theorem fanAboveHumpShort_any {μ : ℝ} (μ0 : 0 ≤ μ) (H : RungsLadder G B K c) (hK : 0 < K) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpShortNear false μ K c w) (hx : x ≤ K) (hy : y ≤ K) (hne : (b, x) ≠ (b', y)) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) (199 / 100) W := by
  rcases Nat.lt_trichotomy x y with hxy | rfl | hxy
  · exact fanAboveHumpShort_before μ0 H nn h hxy hy
  · obtain rfl : b' = !b := by revert hne; cases b <;> cases b' <;> simp
    have := fanAboveHumpShort_beside (b := b) μ0 H hK nn h hx
    exact this
  · have := fanAboveHumpShort_before (b := b) (b' := b') μ0 H.turn nn (fun w hw => (h w hw).turn) (show K - x < K - y by omega) (by omega)
    simpa only [Nat.sub_sub_self hx, Nat.sub_sub_self hy] using this

/-- **The ratio, for every length**: rungs `r i` and side links `α j`, `β j` with lower ends between `μ` and `κ μ` times `2 ^ min(i, n - i)`, `κ θ ≤ 3`, `n ≥ 1` gaps, `s` and `t` any two different nodes.  One rule, which depends on the weights it has seen, has ratio at most `199/100` on all weights. -/
theorem fanAboveHumpShort_ratio {n : ℕ} (hn : 0 < n) {μ κ θ : ℝ} (μ0 : 0 < μ) (h1 : 1 ≤ θ) (h2 : κ * θ ≤ 3) {r α β : ℕ → ℝ} (hr : ∀ i, μ * 2 ^ min i (n - i) ≤ r i ∧ r i ≤ κ * (μ * 2 ^ min i (n - i))) (hα : ∀ j, μ * 2 ^ min j (n - j) ≤ α j ∧ α j ≤ κ * (μ * 2 ^ min j (n - j)))
    (hβ : ∀ j, μ * 2 ^ min j (n - j) ≤ β j ∧ β j ≤ κ * (μ * 2 ^ min j (n - j))) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (199 / 100)) J ∧ ratio (fanAboveLastRule (199 / 100)) J ≤ 199 / 100 := by
  have pp : ∀ j : ℕ, (0 : ℝ) < μ * 2 ^ min j (n - j) := fun j => by positivity
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2⟩ := fanAboveHumpLook_instance (n := n) (fun i => (pp i).trans_le (hr i).1) (fun i => (pp i).trans_le (hα i).1) (fun i => (pp i).trans_le (hβ i).1) h1 hx hy hne
  refine ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have up : ∀ {l v : ℝ} (j : ℕ), μ * 2 ^ min j (n - j) ≤ l ∧ l ≤ κ * (μ * 2 ^ min j (n - j)) → l ≤ v ∧ v ≤ θ * l → μ * 2 ^ min j (n - j) ≤ v ∧ v ≤ 3 * (μ * 2 ^ min j (n - j)) := fun j hl hv => by
    have a1 := mul_le_mul_of_nonneg_left hl.2 (show 0 ≤ θ by linarith)
    have a2 := mul_le_mul_of_nonneg_right h2 (pp j).le
    exact ⟨hl.1.trans hv.1, by nlinarith [hv.2]⟩
  have near : ∀ w : Sym2 (Fin I'.n) → ℝ, (∀ e ∈ I'.G.edgeSet, I'.lo e ≤ w e ∧ w e ≤ I'.hi e) → FanAboveHumpShortNear false μ n c w := fun w hw => by
    refine ⟨fun i hi => ?_, fun a j hj => ?_⟩
    · have := hw s(c false i, c true i) (H.rung false hi).1
      rw [hhi] at this
      exact up i (hr i) (by rw [← e1 i hi]; exact this)
    · have := hw s(c a j, c a (j + 1)) (H.side a hj).1
      rw [hhi] at this
      cases a
      · exact up j (hα j) (by rw [← e3 j hj]; exact this)
      · exact up j (hβ j) (by rw [← e2 j hj]; exact this)
  obtain ⟨W, hW⟩ := fanAboveHumpShort_any (b := b) (b' := b') μ0.le H hn (fun w hw u v huv => (I'.lo_pos _ huv.1).le.trans (hw _ huv.1).1) near hx hy hne
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by norm_num) ⟨W, opposite_global le_rfl hW fun w hw => hw⟩

/-- **The ladder with full-size links, `2 < ϑ ≤ 3`**: all links and rungs have the lower end `2 ^ min(j, n - j)`; ratio at most `min θ 2 - 1/100`. -/
theorem fanAboveHumpShort_below {n : ℕ} (hn : 0 < n) {θ : ℝ} (h1 : 2 < θ) (h2 : θ ≤ 3) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (199 / 100)) J ∧ ratio (fanAboveLastRule (199 / 100)) J ≤ min θ 2 - 1 / 100 := by
  have p : ∀ j : ℕ, (1 : ℝ) * 2 ^ min j (n - j) ≤ 2 ^ min j (n - j) ∧ (2 : ℝ) ^ min j (n - j) ≤ 1 * (1 * 2 ^ min j (n - j)) := fun j => ⟨by rw [one_mul], by rw [one_mul, one_mul]⟩
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2, h⟩ := fanAboveHumpShort_ratio hn one_pos (by linarith) (by linarith) p p p b b' hx hy hne
  refine ⟨I, c, H, hv, hhi, e1, fun a j hj => ?_, g1, g2, fun J hJ => ⟨(h J hJ).1, (h J hJ).2.trans ?_⟩⟩
  · cases a; exacts [e3 j hj, e2 j hj]
  · rw [min_eq_right h1.le]; norm_num

/-- **Second links down to `θ / 3` times the size**: rungs and one side link of each gap have the lower end `2 ^ min(j, n - j)`, the other one, on the side `h j`, any lower end `l j` between `θ / 3` times this and this. -/
theorem fanAboveHumpShort_second {n : ℕ} (hn : 0 < n) {θ : ℝ} (h1 : 2 < θ) (h2 : θ ≤ 3) (h : ℕ → Bool) {l : ℕ → ℝ} (hl : ∀ j, θ / 3 * 2 ^ min j (n - j) ≤ l j ∧ l j ≤ 2 ^ min j (n - j)) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ j < n, rungsSide c I.lo (h j) j = l j ∧ rungsSide c I.lo (!h j) j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (199 / 100)) J ∧ ratio (fanAboveLastRule (199 / 100)) J ≤ min θ 2 - 1 / 100 := by
  have q : ∀ j : ℕ, (0 : ℝ) < 2 ^ min j (n - j) := fun j => by positivity
  have k : 3 / θ * (θ / 3) = 1 := by field_simp
  have up : ∀ {v : ℝ} (j : ℕ), v ≤ 2 ^ min j (n - j) → v ≤ 3 / θ * (θ / 3 * 2 ^ min j (n - j)) := fun j hv => by rw [← mul_assoc, k, one_mul]; exact hv
  have full : ∀ j : ℕ, θ / 3 * 2 ^ min j (n - j) ≤ (2 : ℝ) ^ min j (n - j) ∧ (2 : ℝ) ^ min j (n - j) ≤ 3 / θ * (θ / 3 * 2 ^ min j (n - j)) := fun j => ⟨by nlinarith [q j], up j le_rfl⟩
  have side : ∀ a j, θ / 3 * 2 ^ min j (n - j) ≤ (if h j = a then l j else 2 ^ min j (n - j)) ∧ (if h j = a then l j else 2 ^ min j (n - j)) ≤ 3 / θ * (θ / 3 * 2 ^ min j (n - j)) := fun a j => by
    split_ifs
    exacts [⟨(hl j).1, up j (hl j).2⟩, full j]
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2, h'⟩ := fanAboveHumpShort_ratio hn (by linarith : (0 : ℝ) < θ / 3) (by linarith) (le_of_eq (by field_simp) : 3 / θ * θ ≤ 3) full (side false) (side true) b b' hx hy hne
  refine ⟨I, c, H, hv, hhi, e1, fun j hj => ?_, g1, g2, fun J hJ => ⟨(h' J hJ).1, (h' J hJ).2.trans ?_⟩⟩
  · have a1 := e2 j hj
    have a2 := e3 j hj
    cases e : h j <;> simp only [e, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false] at a1 a2 ⊢
    exacts [⟨a2, a1⟩, ⟨a1, a2⟩]
  · rw [min_eq_right h1.le]; norm_num

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpShort
