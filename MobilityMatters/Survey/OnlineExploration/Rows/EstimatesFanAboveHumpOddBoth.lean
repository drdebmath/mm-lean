module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpEvenBoth
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpOddFar
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ min(j, n - j)`, odd `n ≥ 5`, both ends away from the middle columns: ratio `39/20`; with the earlier files all pairs `s ≠ t` for every `n ≥ 1`, one constant below `2` for all `ϑ ≤ 15/4`

Hub task #8074 (continues `EstimatesFanAboveHumpOddFar`, #8056, with the trees of `EstimatesFanAboveHumpEvenBoth`, #8055), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Items (1), (2) and (3) of the task are proved in full**: the pairs of `FanAboveHumpOddFarLeft`, the only ones left open for odd `n`, have ratio at most `39/20`; so all pairs `s ≠ t` are settled for every `n ≥ 1`, with one constant for all `n`.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  The size of column `i` and of gap `i` is `2 ^ min(i, n - i)`.  All lower ends are equal to the sizes, upper ends are `ϑ` times the lower ends, `1 ≤ ϑ ≤ 15/4`.  The middle columns are `(n - 1)/2` and `(n + 1)/2`.

* `fanAboveHumpOddBoth_start`: `n ≥ 5` odd, `s` in a column `≤ (n - 3)/2` and `t` in a column `≥ (n + 5)/2`, any sides (item (1); `n = 5`: `s` in column `0` or `1`, `t` in column `5`); and, for `n ≥ 7`, `s` in column `(n - 5)/2` and `t` in column `(n + 3)/2` on different sides (item (2)): ratio at most `39/20`.
* `fanAboveHumpOddBoth_all_pairs`: with `EstimatesFanAboveHumpOddFar` and `fanAboveHumpCross_half`, all pairs `s ≠ t`, odd `n ≥ 5`: `39/20`.
* `fanAboveHumpOddBoth_every`: all pairs `s ≠ t`, every `n ≥ 1` (item (3)): `199/100`, and `39/20` for `n ≠ 3`.  This uses the accepted results for even `n ≥ 4` (`fanAboveHumpEvenBoth_all_pairs`) and for `n = 1, 2, 3` (`fanAboveHumpEqual_one`, `fanAboveHumpLong_two`, `fanAboveHumpAll_three`).
* `fanAboveHumpOddBoth_every_below`: for `2 < ϑ < 941/251` this bound is `min(ϑ, 2) - 1/100`.

## The rule

Write `n = 2 M + 1`, `s` in column `x ≤ M - 1`, `t` in column `y ≥ M + 2`.  In the column of `s` the *left loop* from `s` around column `0` to the other node takes the place of the rung when the robot first goes to the other side.  The rule consists of trees (`FanAboveHumpEvenBothTree`): walk the cheapest of some known ways to the next node, or compare a link that was seen with a threshold; in a window of columns the robot may go ahead on one side and come back.

* `x ≤ M - 2`: column by column (`fanAboveHumpEvenFarRun`) up to column `M - 2`; one window with the columns `M - 2, M - 1, M` (`fanAboveHumpOddBothMid`; if `s` is in column `M - 2 ≥ 1`, `fanAboveHumpOddBothNear`, where the other node of this column is first reached over the rung, so that the left loop can take its place).
  Then, from column `M + 1` (`fanAboveHumpOddBothRule`): if `t` is in column `M + 2` or `M + 3`, one tree to the end (`…LastOne`, `…LastTwo`); otherwise a window with the columns `M + 1, M + 2` (`…Two`), and from column `M + 3` on the rule of `EstimatesFanAboveHumpEvenBoth` (`fanAboveHumpEvenBothRule`).
* `x = M - 1`: one window with the columns `M - 1, M, M + 1` (`fanAboveHumpOddBothBeside`), and from column `M + 2` on the rule of `EstimatesFanAboveHumpEvenBoth`.

## Proof

The excess of a walk over a tour (walk minus `39/20` times tour) is counted in units of `1/400` of the sizes, with the check and the lemmas of `EstimatesFanAboveHumpEvenBoth`: `fanAboveHumpEvenBoth_window_le` and `…_ending_le` (a tree against each tour), `…_tree_alone` and `…_tree_start` (a tree is an online plan).  New are the trees, the sizes around two middle columns of the same size, and the bound for the past at column `M + 1` (`fanAboveHumpOddBothPhi`).
This bound has two versions.  If `t` is in column `M + 2` and the robot arrives on the other side, the end needs a sharper bound than the window gives for a robot that comes from the left.  This case is needed only for `x = M - 2` (the others are in `EstimatesFanAboveHumpOddFar`), and there the window begins at `s`, where the bound for the past is much better (`fanAboveHumpEvenBothBegin`).

All finite checks are proofs by the kernel (`decide +kernel`); they do not depend on `n`.

## By computation (no theorem rests on this)

Local C++ searches, about 14 CPU-minutes in total (the task allows 30).
* They found the trees and the bound for the past.  The theorems use only the kernel checks of the result.
* Small exact games on a few weights, with the bounds for the past and for the end used here, suggest why other windows do not suffice: with the columns `M - 1, M` only, or with `M - 1, M, M + 1` for a robot that comes from the left, the value is positive (about `2000/400` and `430/400` of the size of column `M - 1`).  This concerns these bounds only.

## Status

"Ladder" means `RungsLadder`; "passages" means `FanAboveHumpUse`, with at most two passages of each link; "near" means `FanAboveHumpAllNear`: weights between the size and `15/4` times the size; "plan" means `ModesPlan`; "past" means `FanAboveHumpEvenFarPast`.

| source | Lean | status |
|---|---|---|
| (none) the trees | `fanAboveHumpOddBothMid`, `…Near`, `…Beside`, `…Two`, `…LastOne`, `…LastTwo` | DEFINED |
| (none) bound for the past at column `M + 1`; sizes of a window | `fanAboveHumpOddBothPhi`, `fanAboveHumpOddBothSizeBeside` | DEFINED |
| (none) the finite checks | `fanAboveHumpOddBoth_good_mid`, `…_good_near`, `…_good_beside`, `…_good_two`, `…_good_one`, `…_good_last_two`, `…_good_phi` | PROVED (finite checks by the kernel) |
| (none) sizes | `fanAboveHumpOddBoth_near_rung`, `…_near_side`, `…_near_mid`, `…_near_beside` | PROVED (hypotheses: near, the column or gap exists and its exponent is `e`; for the last two: near, `K = 2 (i + 2) + 1` and `K = 2 (i + 1) + 1`) |
| (none) what the rule pays | `fanAboveHumpOddBothRule`, `fanAboveHumpOddBothFirst` | DEFINED |
| (none) **the rule from column `M + 1` on, against a tour** | `fanAboveHumpOddBoth_rule_le` | PROVED (hypotheses: near, passages, the past, `K ≤ 2 j`, `x ≤ j`, `j + d = y ≤ K`, `1 ≤ d`; if `d = 1`: the sharper bound for the past, and `y < K`) |
| (none) **a window of three columns against a tour** | `fanAboveHumpOddBoth_first_le` | PROVED (CONDITIONAL: the check of the window, the past, a bound for the rest; also passages, bounds for the nine links, `x ≤ i`, `i + 3 < y ≤ K`, the unit behind the window) |
| (none) **the rule is online** | `fanAboveHumpOddBoth_rule_plan` | PROVED (hypotheses: ladder, `1 ≤ d`, `j + d ≤ K`, and `j + d < K` if `d = 1`) |
| (none) a window of three columns is online | `fanAboveHumpOddBoth_first_plan`, `…_near_plan` | PROVED (CONDITIONAL: the check of the window, plans for the rest; also ladder, `i + 3 ≤ K`) |
| (none) **the plan** | `fanAboveHumpOddBoth_plan` | PROVED (hypotheses: ladder, weights `≥ 0` and near, `K = 2 M + 1`, `2 ≤ M`, `x + 1 ≤ M`, `y ≤ K`; `M + 3 ≤ y`, or `y = M + 2` and `x = M - 2 ≠ 0`) |
| (none) **items (1) and (2)** | `fanAboveHumpOddBoth_start` | PROVED (hypotheses: `1 ≤ θ ≤ 15/4`, the pair is in `FanAboveHumpOddFarLeft`, which contains `5 ≤ n` odd) |
| (none) **all pairs, odd `n`** | `fanAboveHumpOddBoth_all_pairs` | PROVED (hypotheses: `5 ≤ n` odd, `1 ≤ θ ≤ 15/4`, `x, y ≤ n`, two different nodes) |
| (none) **all pairs, every `n`** (item (3)) | `fanAboveHumpOddBoth_every` | PROVED (hypotheses: `1 ≤ n`, `1 ≤ θ ≤ 15/4`, `x, y ≤ n`, two different nodes) |
| (none) the same as `min θ 2 - 1/100` | `fanAboveHumpOddBoth_every_below` | PROVED (hypotheses: `1 ≤ n`, `2 < θ < 941/251`, `x, y ≤ n`, two different nodes) |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **A lower bound for every rule** at some `ϑ < 941/251`, or a family that forces ratios near `2`.  The ladders with lower ends `2 ^ min(j, n - j)` on all links are not such a family: this is what the results above say.
2. **Side links shorter than the size** for `n ≥ 3`, below `1990/5997 ϑ` times the size, or at all for `ϑ > 5997/1990`; for `n = 2` the configuration left out in `EstimatesFanAboveHumpLong`; two short side links in the same gap; rungs with other lower ends than the sizes.
3. `ϑ > 15/4`.
4. **Factors other than `2`** (`q ^ min(j, n - j)`, `q ≠ 2`): not treated in this file.
5. The case `s = t`, and the ladder with one column (`n = 0`).
6. The constants `39/20` and `199/100` (`n = 3`), the thresholds, the bounds for the past and the offsets are not optimised.
7. The growing ladder; graphs that are not ladders; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpOddBoth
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanStates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGrow
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAbove
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHump
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLook
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpTwo
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpShort
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEqual
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLong
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpAll
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpCross
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEven
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEvenFar
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEvenBoth
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpOddFar

local notation "Bef" => fanAboveHumpTwoBefore
local notation "Beh" => fanAboveHumpTwoBehind
local notation "Ph" => fanAboveHumpEvenFarPhi
local notation "Dv" => fanAboveHumpEvenBothPhi
local notation "Lk" => fanAboveHumpEvenFarLinks

/-! ### The tables -/

/-- **The three columns up to the first middle column** (the robot comes from the left, or `s` is in the first of them and this is column `0`). -/
def fanAboveHumpOddBothMid : FanAboveHumpEvenBothTree :=
  .ask 0 28 (.go [[.r]] (.go [[.f]] (.ask 5 38 (.go [[.f]] (.go [[.b, .b, .r, .f], [.b, .r]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.ask 4 44 (.pick (1250) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]]) (.pick (-2501) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]]))))) (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]))))))) (.ask 0 38 (.go [[.f]] (.ask 3 38 (.ask 4 28 (.go [[.r]] (.ask 5 38 (.go [[.f]] (.go [[.b, .b], [.b, .r, .b, .r]] (.go [[.r, .f, .r, .f, .r], [.r, .f, .f], [.f, .r, .f], [.f, .f, .r]] (.pick (1000) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]])))) (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .f], [.f, .r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-10001) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))))) (.go [[.b, .r]] (.go [[.r, .f, .r], [.f]] (.ask 5 38 (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]]))) (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-1251) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]))))))) (.go [[.b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (1250) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]]))))))) (.ask 1 28 (.go [[.f]] (.ask 3 28 (.ask 4 28 (.go [[.f]] (.go [[.b, .r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r, .f], [.r, .f, .f, .r], [.f, .r, .f, .r], [.f, .f]] (.ask 5 69 (.pick (-1251) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]) (.pick (2500) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))))) (.go [[.b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (1250) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]])))))) (.ask 4 38 (.go [[.f]] (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.ask 5 63 (.pick (-1251) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]) (.pick (2500) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))))) (.go [[.b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (10000) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]])))))))) (.ask 1 38 (.go [[.f]] (.ask 4 38 (.ask 3 28 (.go [[.f]] (.go [[.b, .r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r, .f], [.r, .f, .f, .r], [.f, .r, .f, .r], [.f, .f]] (.pick (-939) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]))))) (.go [[.f]] (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.ask 5 63 (.pick (-1251) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]) (.pick (2500) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]))))))) (.go [[.b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]]))))))) (.go [[.f]] (.ask 3 52 (.ask 4 28 (.go [[.f]] (.go [[.b, .r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r, .f], [.r, .f, .f, .r], [.f, .r, .f, .r], [.f, .f]] (.ask 5 56 (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]) (.pick (2500) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))))) (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r, .f], [.f, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (1250) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]])))))) (.ask 4 52 (.go [[.f]] (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.ask 5 63 (.pick (-1251) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]) (.pick (2500) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))))) (.go [[.b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]])))))))))))
/-- The same, if `s` is in the first of the three columns and this is not column `0`: the other node of this column is first reached over its rung. -/
def fanAboveHumpOddBothNear : FanAboveHumpEvenBothTree :=
  .ask 1 38 (.go [[.f]] (.ask 4 38 (.go [[.f]] (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.ask 5 50 (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]) (.pick (2656) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))))) (.go [[.b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (1250) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]]))))))) (.ask 1 52 (.go [[.f]] (.ask 4 28 (.go [[.f]] (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.ask 5 38 (.ask 5 33 (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]) (.pick (1914) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])) (.ask 7 24 (.ask 5 44 (.pick (2324) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]) (.pick (3125) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])) (.pick (2246) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]))))))) (.go [[.b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (1000) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]]))))))) (.go [[.r]] (.go [[.f]] (.ask 0 28 (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-10001) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))) (.ask 0 38 (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-10001) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))) (.ask 3 28 (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-10001) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))) (.ask 5 52 (.go [[.f]] (.go [[.b, .b, .r, .f], [.b, .r]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick (1250) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]])))) (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))))))))))
/-- The last column before the middle and the two middle columns, `s` in the first of them. -/
def fanAboveHumpOddBothBeside : FanAboveHumpEvenBothTree :=
  .ask 1 52 (.go [[.f]] (.go [[.b, .r]] (.ask 3 28 (.go [[.r, .f, .r], [.f]] (.ask 5 38 (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]]))) (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]))))) (.go [[.r, .f, .r], [.f]] (.ask 5 52 (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]]))) (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))))))) (.go [[.r]] (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]))))))
/-- The second middle column and the column behind it. -/
def fanAboveHumpOddBothTwo : FanAboveHumpEvenBothTree :=
  .go [[.r]] (.ask 2 28 (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.pick (312) [[.f]] [[.b, .r, .f, .f], [.r, .f]]))) (.ask 0 52 (.ask 1 38 (.ask 2 38 (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .r, .f, .f], [.r, .f]]))) (.go [[.r, .f]] (.go [[.b, .r, .f], [.r]] (.pick 0 [[.b, .r, .f, .f], [.r, .f]] [[.f]])))) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .r, .f, .f], [.r, .f]])))) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.ask 3 50 (.pick 0 [[.f]] [[.b, .r, .f, .f], [.r, .f]]) (.pick (10000) [[.f]] [[.b, .r, .f, .f], [.r, .f]]))))))
/-- The second middle column, the column of `t` right behind it, and the round trip; `true`: the robot arrives on the side of `t`. -/
def fanAboveHumpOddBothLastOne : Bool → FanAboveHumpEvenBothTree
  | false => .go [[.r]] (.ask 2 52 (.ask 1 52 (.ask 0 52 (.ask 1 38 (.go [[.r, .f]] (.go [[.l]] .stop)) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.go [[.l]] .stop)))) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.go [[.l]] .stop)))) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.go [[.l]] .stop)))) (.ask 1 52 (.go [[.r, .f]] (.go [[.l]] .stop)) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.go [[.l]] .stop)))))
  | true => .go [[.r]] (.go [[.f]] (.go [[.l]] .stop))
/-- The second middle column, one more, the column of `t`, and the round trip; arguments: `t` in the last column, the robot arrives on the side of `t`. -/
def fanAboveHumpOddBothLastTwo : Bool → Bool → FanAboveHumpEvenBothTree
  | false, false => .go [[.r]] (.ask 0 52 (.ask 2 52 (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.ask 4 52 (.go [[.f]] (.go [[.l]] .stop)) (.ask 3 28 (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.go [[.l]] .stop))) (.go [[.f]] (.go [[.l]] .stop)))))) (.ask 1 38 (.go [[.r, .f]] (.ask 3 28 (.go [[.b, .r, .f], [.r]] (.ask 4 28 (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.l]] .stop)) (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.go [[.l]] .stop))))) (.ask 3 38 (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.go [[.l]] .stop)))) (.go [[.f]] (.go [[.l]] (.go [[.b], [.r, .b, .b, .r, .f], [.r, .b, .r]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] .stop))))))) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.l]] .stop)))))) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.l]] .stop)))))
  | false, true => .go [[.r]] (.ask 0 52 (.ask 2 52 (.ask 1 28 (.ask 2 38 (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.ask 4 28 (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.go [[.l]] .stop))) (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.l]] .stop))))) (.go [[.r, .f]] (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.l]] .stop))))) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.ask 3 52 (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.l]] .stop)) (.ask 4 28 (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.go [[.l]] .stop))) (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.l]] .stop))))))) (.go [[.r, .f]] (.go [[.b, .r, .f], [.r]] (.ask 5 52 (.go [[.f]] (.go [[.l]] .stop)) (.ask 3 28 (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.go [[.l]] .stop))) (.go [[.f]] (.go [[.l]] .stop))))))) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.ask 4 28 (.ask 3 28 (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.l]] .stop)) (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.go [[.l]] .stop)))) (.ask 3 52 (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.l]] .stop)) (.ask 4 38 (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.go [[.l]] .stop))) (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.l]] .stop))))))))
  | true, false => .go [[.r]] (.ask 0 52 (.ask 1 52 (.ask 0 38 (.ask 2 38 (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop)))) (.ask 1 38 (.go [[.r, .f]] (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop))))) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop)))))) (.ask 2 52 (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop)))) (.ask 1 38 (.go [[.r, .f]] (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop))))) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop))))))) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop))))) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.ask 4 52 (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop)) (.ask 3 52 (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop))) (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop)))))))
  | true, true => .go [[.r]] (.ask 2 28 (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.ask 4 28 (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop))) (.ask 4 38 (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop))) (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop)))))) (.ask 0 52 (.ask 1 38 (.ask 2 38 (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.ask 3 52 (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop)) (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop)))))) (.go [[.r, .f]] (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop))))) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.ask 3 52 (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop)) (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop))))))) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.ask 3 52 (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop)) (.ask 4 52 (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop))) (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] .stop))))))))

/-- Bound for the past at the second middle column, in units of `1/400` of its size: parity of the last gap on this side, and whether the sides are joined.  `true`: the sharper bound, for `s` two columns before the middle columns. -/
def fanAboveHumpOddBothPhi : Bool → Bool → Bool → ℤ
  | false, false, false => 440
  | false, false, true => -1250
  | false, true, false => 220
  | false, true, true => -2020
  | true, false, false => 350
  | true, false, true => -1300
  | true, true, false => 150
  | true, true, true => -2165
/-- Sizes of the links of the last column before the middle and of the two middle columns. -/
def fanAboveHumpOddBothSizeBeside : List ℤ := [1, 1, 1, 2, 2, 2, 2, 2, 2]

local notation "Do" => fanAboveHumpOddBothPhi

theorem fanAboveHumpOddBoth_good_mid : fanAboveHumpEvenBothWindow (Ph false) 2 4 (Do false) fanAboveHumpEvenBothSizeMid false fanAboveHumpOddBothMid = true := by decide +kernel
theorem fanAboveHumpOddBoth_good_near : fanAboveHumpEvenBothWindow fanAboveHumpEvenBothBegin 2 4 (Do true) fanAboveHumpEvenBothSizeMid true fanAboveHumpOddBothNear = true := by decide +kernel
theorem fanAboveHumpOddBoth_good_beside : fanAboveHumpEvenBothWindow fanAboveHumpEvenBothBegin 2 1 (Dv false) fanAboveHumpOddBothSizeBeside true fanAboveHumpOddBothBeside = true := by decide +kernel
theorem fanAboveHumpOddBoth_good_two : fanAboveHumpEvenBothWindow (fun o J => 4 * Do false o J) 1 1 (Dv false) (fanAboveHumpEvenBothSizeTwo false) false fanAboveHumpOddBothTwo = true := by decide +kernel
theorem fanAboveHumpOddBoth_good_one : ∀ o, fanAboveHumpEvenBothEnding false false o (fun o J => 2 * Do true o J) 0 (fanAboveHumpEvenBothSizeOne false) (fanAboveHumpOddBothLastOne o) = true := by decide +kernel
theorem fanAboveHumpOddBoth_good_last_two : ∀ z o, fanAboveHumpEvenBothEnding false z o (fun o J => 4 * Do false o J) 1 (fanAboveHumpEvenBothSizeTwo false ++ [1]) (fanAboveHumpOddBothLastTwo z o) = true := by decide +kernel
/-- The sharper bound implies the other one. -/
theorem fanAboveHumpOddBoth_good_phi : ∀ s o J : Bool, 1 * Do s o J ≤ Do false o J := by decide +kernel

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {K : ℕ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} {b b' : Bool} {x y : ℕ} {q : V}

local notation "Ru" => rungsRung c w
local notation "Si" => rungsSide c w

/-! ### Sizes -/

theorem fanAboveHumpOddBoth_near_rung (h : FanAboveHumpAllNear false K c w) {i e : ℕ} (hi : i ≤ K) (he : min i (K - i) = e) : (2 : ℝ) ^ e ≤ Ru i ∧ Ru i ≤ 15 / 4 * 2 ^ e := by
  have k := h.1 i hi
  rw [show fanAboveHumpAllSize K i = 2 ^ e by simp only [fanAboveHumpAllSize, he]] at k
  push_cast at k
  exact k

theorem fanAboveHumpOddBoth_near_side (h : FanAboveHumpAllNear false K c w) (a : Bool) {i e : ℕ} (hi : i < K) (he : min i (K - i) = e) : (2 : ℝ) ^ e ≤ Si a i ∧ Si a i ≤ 15 / 4 * 2 ^ e := by
  have k := h.2 a i hi
  rw [show fanAboveHumpAllGap false K i = 2 ^ e by simp only [fanAboveHumpAllGap, fanAboveHumpAllSize, Bool.false_eq_true, ite_false, he]] at k
  push_cast at k
  exact k

/-- Three columns, the last one is the first middle column. -/
theorem fanAboveHumpOddBoth_near_mid {i : ℕ} (h : FanAboveHumpAllNear false K c w) (hK : K = 2 * (i + 2) + 1) (a : Bool) : FanAboveHumpEvenFarNear (2 ^ i) (fanAboveHumpEvenBothFull fanAboveHumpEvenBothSizeMid) (Lk c w a 2 i) := by
  have p1 : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := pow_succ' _ _
  have p2 : (2 : ℝ) ^ (i + 2) = 4 * 2 ^ i := by rw [pow_add]; ring
  have r0 := fanAboveHumpOddBoth_near_rung h (i := i) (e := i) (by omega) (by omega)
  have r1 := fanAboveHumpOddBoth_near_rung h (i := i + 1) (e := i + 1) (by omega) (by omega)
  have r2 := fanAboveHumpOddBoth_near_rung h (i := i + 2) (e := i + 2) (by omega) (by omega)
  have a0 := fun a => fanAboveHumpOddBoth_near_side h a (i := i) (e := i) (by omega) (by omega)
  have a1 := fun a => fanAboveHumpOddBoth_near_side h a (i := i + 1) (e := i + 1) (by omega) (by omega)
  have a2 := fun a => fanAboveHumpOddBoth_near_side h a (i := i + 2) (e := i + 2) (by omega) (by omega)
  simp only [p1, p2] at r1 r2 a1 a2
  show FanAboveHumpEvenFarNear _ _ [Ru i, Si a i, Si (!a) i, Ru (i + 1), Si a (i + 1), Si (!a) (i + 1), Ru (i + 2), Si a (i + 2), Si (!a) (i + 2)]
  refine .cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ .nil)))))))) <;> push_cast <;>
  linarith [r0.1, r0.2, r1.1, r1.2, r2.1, r2.2, (a0 a).1, (a0 a).2, (a0 !a).1, (a0 !a).2, (a1 a).1, (a1 a).2, (a1 !a).1, (a1 !a).2, (a2 a).1, (a2 a).2, (a2 !a).1, (a2 !a).2]

/-- Three columns, the last two are the middle columns. -/
theorem fanAboveHumpOddBoth_near_beside {i : ℕ} (h : FanAboveHumpAllNear false K c w) (hK : K = 2 * (i + 1) + 1) (a : Bool) : FanAboveHumpEvenFarNear (2 ^ i) (fanAboveHumpEvenBothFull fanAboveHumpOddBothSizeBeside) (Lk c w a 2 i) := by
  have p1 : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := pow_succ' _ _
  have r0 := fanAboveHumpOddBoth_near_rung h (i := i) (e := i) (by omega) (by omega)
  have r1 := fanAboveHumpOddBoth_near_rung h (i := i + 1) (e := i + 1) (by omega) (by omega)
  have r2 := fanAboveHumpOddBoth_near_rung h (i := i + 2) (e := i + 1) (by omega) (by omega)
  have a0 := fun a => fanAboveHumpOddBoth_near_side h a (i := i) (e := i) (by omega) (by omega)
  have a1 := fun a => fanAboveHumpOddBoth_near_side h a (i := i + 1) (e := i + 1) (by omega) (by omega)
  have a2 := fun a => fanAboveHumpOddBoth_near_side h a (i := i + 2) (e := i + 1) (by omega) (by omega)
  simp only [p1] at r1 r2 a1 a2
  show FanAboveHumpEvenFarNear _ _ [Ru i, Si a i, Si (!a) i, Ru (i + 1), Si a (i + 1), Si (!a) (i + 1), Ru (i + 2), Si a (i + 2), Si (!a) (i + 2)]
  refine .cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ .nil)))))))) <;> push_cast <;>
  linarith [r0.1, r0.2, r1.1, r1.2, r2.1, r2.2, (a0 a).1, (a0 a).2, (a0 !a).1, (a0 !a).2, (a1 a).1, (a1 a).2, (a1 !a).1, (a1 !a).2, (a2 a).1, (a2 a).2, (a2 !a).1, (a2 !a).2]

/-! ### What the rule pays, against a tour -/

/-- **What the robot pays from the second middle column `j` on**, from the side `a`, all earlier columns finished, if `t` is `d` columns farther on: one tree to the end for `d = 1, 2`; otherwise a window of two columns, then the rule of `EstimatesFanAboveHumpEvenBoth`. -/
noncomputable def fanAboveHumpOddBothRule (c : Bool → ℕ → V) (K : ℕ) (b' : Bool) (w : Sym2 V → ℝ) : ℕ → ℕ → Bool → ℝ
  | 0, _, _ => 0
  | 1, j, a => fanAboveHumpEvenBothPay 4 (fanAboveHumpEvenBothSizeOne false) (2 ^ (K - (j + 1))) (fun _ => 0) (Lk c w a 0 j ++ [rungsRung c w (j + 1)] ++ [Beh K (rungsRung c w) (rungsSide c w) (j + 1)]) (fanAboveHumpOddBothLastOne (a == b')) (false, 0)
  | 2, j, a => fanAboveHumpEvenBothPay 7 (fanAboveHumpEvenBothSizeTwo false ++ [1]) (2 ^ (K - (j + 2))) (fun _ => 0) (Lk c w a 1 j ++ [rungsRung c w (j + 2)] ++ [Beh K (rungsRung c w) (rungsSide c w) (j + 2)]) (fanAboveHumpOddBothLastTwo (decide (j + 2 = K)) (a == b')) (false, 0)
  | d + 3, j, a => fanAboveHumpEvenBothPay 0 (fanAboveHumpEvenBothSizeTwo false) (2 ^ (K - (j + 2))) (fun e => fanAboveHumpEvenBothRule c K false b' w (d + 1) (j + 2) (xor e a)) (Lk c w a 1 j) fanAboveHumpOddBothTwo (false, 0)

/-- **What the robot pays for a window of three columns and all that follows**: sizes `Z`, tree `T`, `F` for what follows, by the side. -/
noncomputable def fanAboveHumpOddBothFirst (c : Bool → ℕ → V) (Z : List ℤ) (T : FanAboveHumpEvenBothTree) (F : Bool → ℝ) (w : Sym2 V → ℝ) (j : ℕ) (a : Bool) : ℝ :=
  fanAboveHumpEvenBothPay 0 Z (2 ^ j) (fun e => F (xor e a)) (Lk c w a 2 j) T (false, 0)

/-- **From the second middle column on, against a tour**; `t` in the next column needs the sharper bound for the past. -/
theorem fanAboveHumpOddBoth_rule_le (h : FanAboveHumpAllNear false K c w) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hy : y ≤ K) {s : Bool} :
    ∀ d j a U, j + d = y → 1 ≤ d → (d = 1 → s = true ∧ y < K) → K ≤ 2 * j → x ≤ j → FanAboveHumpEvenFarPast c w m n (Do s) (2 ^ (K - j)) a j U → U + fanAboveHumpOddBothRule c K b' w d j a ≤ 39 / 20 * fanStatesCost K c w m n
  | 0, _, _, _, _, h, _, _, _, _ => by omega
  | 1, j, a, U, hj, _, hs, hK, hx, past => by
    obtain ⟨rfl, hyK⟩ := hs rfl
    subst hj
    have good : fanAboveHumpEvenBothEnding false (decide (j + 1 = K)) (a == b') (fun o J => 2 * Do true o J) 0 (fanAboveHumpEvenBothSizeOne false) (fanAboveHumpOddBothLastOne (a == b')) = true := by
      rw [decide_eq_false (show ¬j + 1 = K by omega)]; exact fanAboveHumpOddBoth_good_one _
    exact fanAboveHumpEvenBoth_ending_le (L := 0) good rfl rfl h u n2 m2 hy hx rfl (by omega) (fanAboveHumpEvenBoth_near_one h a hK hy)
      (fanAboveHumpEvenBoth_past_scale (k := 2) (by positivity) (by push_cast; rw [← pow_succ']; congr 1; omega) (fun _ _ => le_rfl) past)
  | 2, j, a, U, hj, _, _, hK, hx, past => by
    subst hj
    have past := fanAboveHumpEvenBoth_past_scale (S' := 2 ^ (K - j)) (k := 1) (by positivity) (by rw [Int.cast_one, one_mul]) (fanAboveHumpOddBoth_good_phi s) past
    exact fanAboveHumpEvenBoth_ending_le (L := 1) (fanAboveHumpOddBoth_good_last_two _ _) rfl rfl h u n2 m2 hy hx rfl (by omega) (fanAboveHumpEvenBoth_near_last_two h a hK hy)
      (fanAboveHumpEvenBoth_past_scale (k := 4) (by positivity) (by push_cast; rw [show K - j = K - (j + 2) + 2 by omega, pow_add]; ring) (fun _ _ => le_rfl) past)
  | d + 3, j, a, U, hj, _, _, hK, hx, past => by
    have past := fanAboveHumpEvenBoth_past_scale (S' := 2 ^ (K - j)) (k := 1) (by positivity) (by rw [Int.cast_one, one_mul]) (fanAboveHumpOddBoth_good_phi s) past
    exact fanAboveHumpEvenBoth_window_le (L := 1) (k := 1) (S' := 2 ^ (K - (j + 2))) fanAboveHumpOddBoth_good_two rfl u n2 m2 hy hx (by omega) (by positivity) (by push_cast; ring) (fanAboveHumpEvenBoth_near_two h a hK (by omega))
      (fanAboveHumpEvenBoth_past_scale (k := 4) (by positivity) (by push_cast; rw [show K - j = K - (j + 2) + 2 by omega, pow_add]; ring) (fun _ _ => le_rfl) past)
      fun e U' p => fanAboveHumpEvenBoth_rule_le h u n2 m2 hy (d + 1) (j + 2) (xor e a) U' (by omega) (by omega) (by omega) (by omega) p

/-- **A window of three columns against a tour.** -/
theorem fanAboveHumpOddBoth_first_le {Φ D : Bool → Bool → ℤ} {k : ℤ} {Z : List ℤ} {strict : Bool} {T : FanAboveHumpEvenBothTree} (good : fanAboveHumpEvenBothWindow Φ 2 k D Z strict T = true) (hZ : Z.length = 9)
    (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hy : y ≤ K) {i : ℕ} (hx : x ≤ i) (hi : i + 3 < y) (hS : (2 : ℝ) ^ (K - (i + 3)) = k * 2 ^ i) {a : Bool} (near : FanAboveHumpEvenFarNear (2 ^ i) (fanAboveHumpEvenBothFull Z) (Lk c w a 2 i))
    {F : Bool → ℝ} {X : ℝ} (hF : ∀ e U, FanAboveHumpEvenFarPast c w m n D (2 ^ (K - (i + 3))) e (i + 3) U → U + F e ≤ X) {U : ℝ} (past : FanAboveHumpEvenFarPast c w m n Φ (2 ^ i) a i U) : U + fanAboveHumpOddBothFirst c Z T F w i a ≤ X :=
  fanAboveHumpEvenBoth_window_le (L := 2) good hZ u n2 m2 hy hx hi (by positivity) hS near past fun e U' p => hF (xor e a) U' p

/-! ### The rule is online -/

/-- **From the second middle column on, the rule is online.** -/
theorem fanAboveHumpOddBoth_rule_plan (H : RungsLadder G B K c) (b' : Bool) (j : ℕ) (a : Bool) : ∀ d, 1 ≤ d → j + d ≤ K → (d = 1 → j + d < K) → FanAboveHumpEvenFarAlone G B K c (c b' (j + d)) j a fun w => fanAboveHumpOddBothRule c K b' w d j a := by
  have last : ∀ a : Bool, xor (!(a == b')) a = b' := by cases b' <;> decide
  intro d h1 h2 h3
  match d, h1, h2, h3 with
  | 1, _, h2, _ =>
    exact fanAboveHumpEvenBoth_tree_alone H (fanAboveHumpEvenBoth_weights_ending a 0 j) h2 (by omega) (by omega) (F := fun _ _ => 0) (fun h => by omega) (fun _ => by simp only [fanAboveHumpEvenBothNode, last]) (fun h => by simp at h) ((Bool.and_eq_true _ _).mp (fanAboveHumpOddBoth_good_one _)).2
  | 2, _, h2, _ =>
    exact fanAboveHumpEvenBoth_tree_alone H (fanAboveHumpEvenBoth_weights_ending a 1 j) h2 (by omega) (by omega) (F := fun _ _ => 0) (fun h => by omega) (fun _ => by simp only [fanAboveHumpEvenBothNode, last]) (fun h => by have := of_decide_eq_true h; omega) ((Bool.and_eq_true _ _).mp (fanAboveHumpOddBoth_good_last_two _ _)).2
  | d + 3, _, h2, _ =>
    exact fanAboveHumpEvenBoth_tree_alone H (fanAboveHumpEvenBoth_weights_window a 1 j) (by omega) (by omega) (by omega) (F := fun s w => fanAboveHumpEvenBothRule c K false b' w (d + 1) (j + 2) (xor s a)) (fun _ s => by
      have := fanAboveHumpEvenBoth_rule_plan H false b' (d + 1) (j + 2) (xor s a) (by omega) (by omega)
      rwa [show j + 2 + (d + 1) = j + (d + 3) by omega] at this) (fun h => by omega) (fun h => by simp at h) ((Bool.and_eq_true _ _).mp fanAboveHumpOddBoth_good_two).2

/-- **A window of three columns is online**, the robot comes from the left. -/
theorem fanAboveHumpOddBoth_first_plan (H : RungsLadder G B K c) {Φ D : Bool → Bool → ℤ} {k : ℤ} {Z : List ℤ} {T : FanAboveHumpEvenBothTree} (good : fanAboveHumpEvenBothWindow Φ 2 k D Z false T = true) {i : ℕ} (hi : i + 3 ≤ K) {F : (Sym2 V → ℝ) → Bool → ℝ}
    (after : ∀ e, FanAboveHumpEvenFarAlone G B K c q (i + 3) e fun w => F w e) (a : Bool) : FanAboveHumpEvenFarAlone G B K c q i a fun w => fanAboveHumpOddBothFirst c Z T (F w) w i a :=
  fanAboveHumpEvenBoth_tree_alone H (fanAboveHumpEvenBoth_weights_window a 2 i) (by omega) (by omega) (by omega) (F := fun s w => F w (xor s a)) (fun _ s => after (xor s a)) (fun h => by omega) (fun h => by simp at h) ((Bool.and_eq_true _ _).mp good).2

/-- **The same with `s` in the first of the three columns.** -/
theorem fanAboveHumpOddBoth_near_plan (H : RungsLadder G B K c) {Φ D : Bool → Bool → ℤ} {k : ℤ} {Z : List ℤ} {T : FanAboveHumpEvenBothTree} (good : fanAboveHumpEvenBothWindow Φ 2 k D Z true T = true) {i : ℕ} (hi : i + 3 ≤ K) {F : (Sym2 V → ℝ) → Bool → ℝ}
    (after : ∀ e, FanAboveHumpEvenFarAlone G B K c q (i + 3) e fun w => F w e) (a : Bool) : FanAboveHumpEvenFarArrive G B K c q i a fun w => fanAboveHumpOddBothFirst c Z T (F w) w i a := fun l C l1 l2 =>
  (fanAboveHumpEvenBoth_tree_start H (fanAboveHumpEvenBoth_weights_window a 2 i) (by omega) (by omega) (by omega) l1 l2 (Z := Z) (S := 2 ^ i) (F := fun s w => F w (xor s a)) (fun _ s => after (xor s a)) (fun h => by omega) (fun h => by simp at h) ((Bool.and_eq_true _ _).mp good).2).mono (fun _ h => h)
    (fun _ hv => hv.imp (fun h => .inr ⟨rfl, h⟩) id) fun w _ => by simp only [ite_true, fanAboveHumpOddBothFirst]; linarith

/-! ### The plans -/

variable {Ok : (Sym2 V → ℝ) → Prop} [DecidableEq V]

/-- **The plan**: odd length `K = 2 M + 1`, `s` before and `t` behind the middle columns `M` and `M + 1`; `t` in column `M + 2` only with `s` in column `M - 2 ≥ 1`. -/
theorem fanAboveHumpOddBoth_plan {M : ℕ} (H : RungsLadder G B K c) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpAllNear false K c w) (hK : K = 2 * M + 1) (hM : 2 ≤ M) (hx : x + 1 ≤ M) (hy : y ≤ K)
    (far : M + 3 ≤ y ∨ (y = M + 2 ∧ x + 2 = M ∧ x ≠ 0)) (b b' : Bool) : ∃ W, ModesPlan G Ok B (c b x) (c b' y) (39 / 20) W := by
  have hxK : x ≤ K := by omega
  -- from a plan and a bound for each tour
  have fin : ∀ {F : (Sym2 V → ℝ) → ℝ}, FanAboveEndPlan G B (fun _ => True) (c b x) (c b' y) (fun v => v ∈ B) F →
      (∀ w, Ok w → ∀ m n, FanAboveHumpUse K (b, x) (b', y) m n → (∀ i, n i ≤ 2) → (∀ a j, m a j ≤ 2) → F w ≤ 39 / 20 * fanStatesCost K c w m n) → ∃ W, ModesPlan G Ok B (c b x) (c b' y) (39 / 20) W := fun P le => by
    refine fanAboveHumpEqual_modes P (fun v hv => hv) fun w hw Q hQ => ?_
    obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H hxK hy hQ
    linarith [le w hw m n u n2 m2, mul_le_mul_of_nonneg_left (hc w (nn w hw)) (show (0 : ℝ) ≤ 39 / 20 by norm_num)]
  rcases Nat.lt_or_ge (x + 1) M with hx2 | hx2
  · -- `s` in a column `≤ M - 2`
    obtain ⟨k, rfl⟩ : ∃ k, M = x + k + 2 := ⟨M - x - 2, by omega⟩
    obtain ⟨d, rfl, hd⟩ : ∃ d, y = x + k + 3 + d ∧ 1 ≤ d := ⟨y - (x + k + 3), by omega, by omega⟩
    have hS : (2 : ℝ) ^ (K - (x + k + 3)) = ((4 : ℤ) : ℝ) * 2 ^ (x + k) := by rw [show K - (x + k + 3) = x + k + 2 by omega, pow_add]; push_cast; ring
    have after : ∀ e, FanAboveHumpEvenFarAlone G B K c (c b' (x + k + 3 + d)) (x + k + 3) e fun w => fanAboveHumpOddBothRule c K b' w d (x + k + 3) e := fun e =>
      fanAboveHumpOddBoth_rule_plan H b' _ e d hd hy (by omega)
    by_cases st : k = 0 ∧ x ≠ 0
    · obtain ⟨rfl, x0⟩ := st
      obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 := ⟨x - 1, by omega⟩
      refine fin (fanAboveHumpEvenFar_from_start H hxK b (fanAboveHumpOddBoth_near_plan H fanAboveHumpOddBoth_good_near (i := i + 1) (by omega) (F := fun w e => fanAboveHumpOddBothRule c K b' w d (i + 1 + 0 + 3) e) after b)) fun w hw m n u n2 m2 => ?_
      have R := fanAboveHumpOddBoth_first_le fanAboveHumpOddBoth_good_near rfl u n2 m2 hy le_rfl (by omega) hS (fanAboveHumpOddBoth_near_mid (h w hw) hK b)
        (fun e U p => fanAboveHumpOddBoth_rule_le (h w hw) u n2 m2 hy d _ e U rfl hd (fun _ => ⟨rfl, by omega⟩) (by omega) (by omega) p) (fanAboveHumpEvenBoth_start_past (h w hw) u n2 m2 (by omega) (by omega))
      linarith
    · have d2 : 2 ≤ d := by omega
      have le : ∀ w, Ok w → ∀ m n, FanAboveHumpUse K (b, x) (b', x + k + 3 + d) m n → (∀ i, n i ≤ 2) → (∀ a j, m a j ≤ 2) →
          Bef (rungsRung c w) (rungsSide c w) x - rungsRung c w x + fanAboveHumpEvenFarRun c false (fun w j a => fanAboveHumpOddBothFirst c fanAboveHumpEvenBothSizeMid fanAboveHumpOddBothMid (fun e => fanAboveHumpOddBothRule c K b' w d (x + k + 3) e) w j a) k x b w ≤ 39 / 20 * fanStatesCost K c w m n := fun w hw m n u n2 m2 =>
        fanAboveHumpEvenFar_run (F := fun w j a => fanAboveHumpOddBothFirst c fanAboveHumpEvenBothSizeMid fanAboveHumpOddBothMid (fun e => fanAboveHumpOddBothRule c K b' w d (x + k + 3) e) w j a) (h w hw) u n2 m2 hy (J := x + k) (by omega) (by omega)
          (fun a W past => fanAboveHumpOddBoth_first_le fanAboveHumpOddBoth_good_mid rfl u n2 m2 hy (by omega) (by omega) hS (fanAboveHumpOddBoth_near_mid (h w hw) hK a)
            (fun e U p => fanAboveHumpOddBoth_rule_le (h w hw) u n2 m2 hy d _ e U rfl hd (fun h => by omega) (by omega) (by omega) p) past) k x b _ rfl le_rfl (fanAboveHumpEvenFar_start_past (h w hw) u n2 m2 (by omega) (by omega))
      have first := fanAboveHumpOddBoth_first_plan H fanAboveHumpOddBoth_good_mid (i := x + k) (by omega) (F := fun w e => fanAboveHumpOddBothRule c K b' w d (x + k + 3) e) after
      cases k with
      | zero =>
        obtain rfl : x = 0 := by by_contra h; exact st ⟨rfl, h⟩
        exact fin (fanAboveHumpEvenBoth_from_corner H b (first b)) le
      | succ k =>
        exact fin ((fanAboveHumpEvenFar_from_start H hxK b (fanAboveHumpEvenFar_step_plan H (by omega) b (fun e => fanAboveHumpEvenFar_run_plan H false (J := x + (k + 1)) (by omega) (fun e => first e) k (x + 1) e (by omega)) ((fanAboveHumpEvenFarOff false : ℝ) * 2 ^ x / 400))).mono (fun _ h => h) (fun _ h => h) fun w _ => (sub_add_eq_add_sub _ _ _).ge) le
  · -- `s` in column `M - 1`
    obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 := ⟨x - 1, by omega⟩
    obtain rfl : M = i + 1 + 1 := by omega
    obtain ⟨d, rfl, hd⟩ : ∃ d, y = i + 1 + 3 + d ∧ 1 ≤ d := ⟨y - (i + 1 + 3), by omega, by omega⟩
    refine fin (fanAboveHumpEvenFar_from_start H hxK b (fanAboveHumpOddBoth_near_plan H fanAboveHumpOddBoth_good_beside (i := i + 1) (by omega) (F := fun w e => fanAboveHumpEvenBothRule c K false b' w d (i + 1 + 3) e) (fun e => fanAboveHumpEvenBoth_rule_plan H false b' d _ e hd hy) b)) fun w hw m n u n2 m2 => ?_
    have R := fanAboveHumpOddBoth_first_le fanAboveHumpOddBoth_good_beside rfl u n2 m2 hy le_rfl (by omega) (by rw [Int.cast_one, one_mul]; congr 1; omega) (fanAboveHumpOddBoth_near_beside (h w hw) hK b)
      (fun e U p => fanAboveHumpEvenBoth_rule_le (h w hw) u n2 m2 hy d _ e U rfl hd (by omega) (by omega) p) (fanAboveHumpEvenBoth_start_past (h w hw) u n2 m2 (by omega) (by omega))
    linarith

/-- **Items (1) and (2): full-size links, odd `n ≥ 5`, all pairs of `FanAboveHumpOddFarLeft`** (the pairs left open in `EstimatesFanAboveHumpOddFar`): ratio at most `39/20` for all `1 ≤ ϑ ≤ 15/4`. -/
theorem fanAboveHumpOddBoth_start {n : ℕ} {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (left : FanAboveHumpOddFarLeft n b b' x y) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 := by
  obtain ⟨h5, odd, hy, hx, h⟩ := left
  exact fanAboveHumpCross_ratio h1 h2 b b' (by omega) hy (fun e => by rw [Prod.mk.injEq] at e; omega) fun _ _ _ _ H nn near => fanAboveHumpOddBoth_plan (M := n / 2) H nn near (by omega) (by omega) (by omega) hy
    (h.imp (fun h => by omega) fun h => ⟨by omega, by omega, h.2.2.1⟩) b b'

/-- **Together with `EstimatesFanAboveHumpOddFar` and `fanAboveHumpCross_half`: every odd `n ≥ 5`, any two different nodes `s` and `t`.** -/
theorem fanAboveHumpOddBoth_all_pairs {n : ℕ} (hn : 5 ≤ n) (odd : n % 2 = 1) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 := by
  by_cases s : (n ≤ 2 * x ∧ n ≤ 2 * y) ∨ (2 * x ≤ n ∧ 2 * y ≤ n)
  · exact fanAboveHumpCross_half (by omega) h1 h2 b b' hx hy s hne
  · by_cases left : FanAboveHumpOddFarLeft n b b' x y
    · exact fanAboveHumpOddBoth_start h1 h2 b b' left
    · exact fanAboveHumpOddFar_halves hn odd h1 h2 b b' hx hy (by omega) left

/-- **Item (3): every `n ≥ 1`, any two different nodes `s` and `t`, one constant for all `n`**: for each `ϑ` between `1` and `15/4` one rule has ratio at most `ρ ≤ 199/100`, and `ρ ≤ 39/20` if `n ≠ 3`. -/
theorem fanAboveHumpOddBoth_every {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∃ ρ : ℝ, ρ ≤ 199 / 100 ∧ (n ≠ 3 → ρ ≤ 39 / 20) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule ρ) J ∧ ratio (fanAboveLastRule ρ) J ≤ ρ := by
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · obtain rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    · obtain ⟨I, c, H, hv, h0, e1, e2, e3, g1, g2, k⟩ := fanAboveHumpEqual_one h1 h2 one_pos le_rfl false b b' hx hy hne
      refine ⟨I, c, H, hv, h0, fun i hi => ?_, fun a j hj => ?_, g1, g2, 19 / 10, by norm_num, fun _ => by norm_num, k⟩
      · rw [e1 i hi, show min i (1 - i) = 0 by omega, pow_zero]
      · obtain rfl : j = 0 := by omega
        cases a
        exacts [by simpa using e2, by simpa using e3]
    · obtain ⟨I, c, H, hv, h0, e1, e2, g1, g2, k⟩ := fanAboveHumpLong_two h1 h2 b b' hx hy hne
      exact ⟨I, c, H, hv, h0, e1, e2, g1, g2, 39 / 20, by norm_num, fun _ => le_rfl, k⟩
    · obtain ⟨I, c, H, hv, h0, e1, e2, g1, g2, k⟩ := fanAboveHumpAll_three h1 h2 b b' hx hy hne
      exact ⟨I, c, H, hv, h0, e1, e2, g1, g2, 199 / 100, le_rfl, fun h => absurd rfl h, k⟩
  · rcases Nat.mod_two_eq_zero_or_one n with e | e
    · obtain ⟨I, c, H, hv, h0, e1, e2, g1, g2, -, k⟩ := fanAboveHumpEvenBoth_all_pairs h4 e h1 h2 b b' hx hy hne
      exact ⟨I, c, H, hv, h0, e1, e2, g1, g2, 39 / 20, by norm_num, fun _ => le_rfl, k⟩
    · obtain ⟨I, c, H, hv, h0, e1, e2, g1, g2, -, k⟩ := fanAboveHumpOddBoth_all_pairs (by omega) e h1 h2 b b' hx hy hne
      exact ⟨I, c, H, hv, h0, e1, e2, g1, g2, 39 / 20, by norm_num, fun _ => le_rfl, k⟩

/-- The same as `min ϑ 2 - 1/100`, for `2 < ϑ < 941/251`, where row E2 is open. -/
theorem fanAboveHumpOddBoth_every_below {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (h1 : 2 < θ) (h2 : θ < 941 / 251) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∃ ρ : ℝ, ∀ J : Instance, J.known = I → Solves (fanAboveLastRule ρ) J ∧ ratio (fanAboveLastRule ρ) J ≤ min θ 2 - 1 / 100 := by
  obtain ⟨I, c, H, hv, h0, e1, e2, g1, g2, ρ, r, -, k⟩ := fanAboveHumpOddBoth_every hn (by linarith) (by linarith) b b' hx hy hne
  refine ⟨I, c, H, hv, h0, e1, e2, g1, g2, ρ, fun J hJ => ⟨(k J hJ).1, (k J hJ).2.trans (r.trans ?_)⟩⟩
  rw [min_eq_right h1.le]; norm_num

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpOddBoth
