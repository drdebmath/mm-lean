module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveBoth
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ i` and both side links of a gap below `2 ^ j`, `ϑ ≤ 15/4`

Hub task #7920 (continues `EstimatesFanAboveBoth`, #7871), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (2) of the task is proved for all `ϑ` of its range `25/8 < ϑ < 941/251`, but not for all places of `s` and `t`.**  Let `x` be the column of `s` and `y` that of `t`.  If `y ≤ x + 1` there is no other condition.  If `y ≥ x + 2`, the side links of the gaps `j ≥ 2` with `x < j < y` must be at most `9/16 * 2 ^ j`.
**Open**: `y ≥ x + 2` with a side link above `9/16 * 2 ^ j` in some gap `j ≥ 2`, `x < j < y`, for `25/8 < ϑ < 941/251`.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.  Both side links of gap `j` are anything in `(0, 2 ^ j]`, each for itself; rung `i` is `2 ^ i`.

1. `fanAboveBothFar_ratio`: for `1 ≤ ϑ ≤ 15/4` and `s`, `t` as above, the rule `fanAboveLastRule (1999 / 1000)` has ratio at most `1999/1000`, for every length.
2. `fanAboveBothFar_back_ratio`: for `2 < ϑ ≤ 15/4` and `y ≤ x + 1` this is `min(ϑ, 2) - 1/1000`, with no condition on the sizes.  As `941/251 < 15/4`, this holds in the whole range of the task.  So these instances give no lower bound `2` there.

## What stops the plan of `EstimatesFanAboveBoth` at `25/8`, and what is new

There every gap behind the last heavy one had to be light, up to the last column of the ladder.  A higher `ϑ` needs a lower threshold for "light", and then the window before the last heavy gap must be longer.
* *Only the gaps before the farther end count.*  Beyond both `s` and `t` the robot passes both side links of a gap twice, and so does nearly every tour; this is paid for whatever the links weigh (`fanAboveBothFar_tail_num` with `f = true`).  So `M` is now the first column behind the last heavy gap *before the farther end* (`0` if there is none).
* *Three sets of reserves before the window*, one of them for a robot that passes every link there twice.  With it the fixed walk is paid for whenever both ends lie from column `M` on, on the same side or not (`fanAboveBothFar_fixed`); no window is needed there.
* *Windows of at most three gaps* are then left for one end before column `M`.

If `s` lies before the window and `t` beyond it, no tree was found: that is the open case.

## Proof

*Heavy and light gaps.*  A gap is heavy if one of its side links is above `9/16 * 2 ^ j`, and light otherwise.  In a light gap the weights are at most `15/4 * 9/16 = 135/64` times `2 ^ j`.

*The tail* (`fanAboveBothFar_tail`), from column `M` on.  In units of `2 ^ M / 4000` the excess of the fixed walk there against a tour is at most `0, -31080, -7546, -15960` (passages of the tour through column `M` even; even and joined; odd; odd and joined).

*The window*: at most three gaps that end in column `M`; the last is heavy, and that is all that is known about it.  The robot follows a decision tree (`FanAboveFourTree`) with a certificate at each leaf, as in `EstimatesFanAboveBoth`; the lemma `fanAboveBoth_tree` from there is used as it is.

*The gaps before the window* (`fanAboveBothFar_front`).  In units of `2 ^ h / 4000` (`h` the first column of the window) the excess is at most `4030, 30030, 9030, 15030` in general (passages of robot and tour together even; even and joined; odd; odd and joined), `0, 0, 0, 15000` if the robot passes every link there once, and `0, 30000, 7010, 7010` if twice.

*The cases* (`fanAboveBothFar_plan`):
* both ends from column `M` on (also `M = 0`): the fixed walk;
* `t` before column `M`, `s` from there on: a window of one or two gaps if `M ≤ 2`, else of three (`fanAboveBothFar_plan_in`);
* `s` before column `M`, `t` from there on: a window of one or two gaps if `M ≤ 2`, else of three with `s` in its last column but one, `M - 1` (`fanAboveBothFar_plan_out`).

Both ends before column `M` cannot happen, as gap `M - 1` lies before the farther end.

## By computation (no theorem rests on this)

Local Python, one core, `18.9` CPU-minutes, metered.  The `38` trees, their certificates and the reserves were found by search.  What is said about them above is then proved in Lean, where the search plays no part.
In the open case, with `s` before a window of three or four gaps, no tree was found at `15/4`; at `7/2` a grid of weights showed nothing against a window of four gaps, but no certificate was found within the time.  This proves neither that a plan exists nor that none does.

## Status

"Ladder" means `RungsLadder`, "weights" means `FanAboveBothFarWeights` (with the columns `M` and `U`), "place" means `FanAboveBothPlace`, "passages" means `FanAboveBothPasses`, "before" means `FanAboveBothBefore`, "bounds" means `FanAboveFourIn`, "goal" means `FanAboveThreeGoal`; "ends in range" means that both ends are at most `U`, and `U` at most the last column.  No source has any of these; they are our own.

| Lean | content | status |
|---|---|---|
| `fanAboveBothFarReserve`, `_Tail`, `_Rows`, `_Leaf`, `_Test`, `_Box`, `_Good`; `FanAboveBothFarWeights` | reserves, the test, the weights | DEFINED |
| `fanAboveBothFarTree…` (seven tables) | the trees | DEFINED |
| `fanAboveBothFar_good_oneOut`, `_good_oneIn`, `_good_twoOut`, `_good_twoIn`, `_good_threeOut`, `_good_threeIn`, `_good_back` | **the runs of the test** | PROVED (by the kernel; no hypotheses, for both sides of the heavy link) |
| `fanAboveBothFar_first_num`, `_front_num`, `_tail_num`, `_tail_le`, `_sum_num` | the reserves from gap to gap | PROVED (hypotheses: about numbers only) |
| `fanAboveBothFar_front` | **the gaps before the window** | PROVED (hypotheses: weights, the passages of a tour, `h` in the ladder, a number of reserves below `3`, the robot passes every side link there and rung `0` once or twice, with the parities of its ends; for the reserves number `1` or `2` always that often) |
| `fanAboveBothFar_tail_all`, `_tail` | **the tail, any length** | PROVED (hypotheses: weights, the passages of a tour, ends in range, start from column `M` on) |
| `fanAboveBothFar_fixed` | **the fixed walk** | PROVED (hypotheses: ladder, weights, ends in range, both from column `M` on, a tour) |
| `fanAboveBothFar_rows`, `_leaf`, `_leaf_whole` | **the test at a leaf is sound** | PROVED (hypotheses: a unit `≥ 0`, passages, links in their bounds, a bound for the tail; for the last two a passed test; for `_leaf` a bound for the part before the window) |
| `fanAboveBothFar_price`, `_box` | **price against a tour**; the bounds at the start | PROVED (hypotheses: ladder, weights, ends in range, place, before, bounds, a passed test at the leaf, a price for each form, a tour; for `_box` at most three gaps, `h = 0` for whole windows, weights, the window in the ladder) |
| `fanAboveBothFar_run`, `_run_out`, `_run_in`, `_run_back` | from a tree to a plan with a price | PROVED (hypotheses: ladder, weights, at most three gaps in the window, `h = 0` for whole windows, ends in range and their place, a passed test, goal; for `_run` also the first and last legs with their prices, and before) |
| `fanAboveBothFar_goal` | from plans with a price to a ratio | PROVED (hypotheses: ladder, weights, both ends in the ladder, a plan for every goal) |
| `fanAboveBothFar_plan_out` | **`t` from column `M` on, `s` before it** | PROVED (hypotheses: ladder, weights, ends in range, `s` in column `M - 1` or `M ≤ 2`, goal) |
| `fanAboveBothFar_plan_in` | **`s` from column `M` on, `t` before it** | PROVED (hypotheses: ladder, weights, ends in range, goal) |
| `fanAboveBothFar_plan` | **the plan** | PROVED (hypotheses: ladder, weights with `U = max x y`, `M ≤ U`, both ends in the ladder; if `x < M ≤ y`, then `x = M - 1` or `M ≤ 2`) |
| `fanAboveBothFar_ratio` | **rungs `2 ^ i`, both side links in `(0, 2 ^ j]`, `1 ≤ ϑ ≤ 15/4`** | PROVED (hypotheses: both side links in `(0, 2 ^ j]`, rungs exactly `2 ^ i`, `1 ≤ ϑ ≤ 15/4`, two different nodes of the ladder, and both side links of every gap `j ≥ 2` with `x < j < y` at most `9/16 * 2 ^ j`) |
| `fanAboveBothFar_back_ratio` | **`y ≤ x + 1`, as `min(ϑ, 2) - 1/1000`** | PROVED (hypotheses: both side links in `(0, 2 ^ j]`, rungs exactly `2 ^ i`, `2 < ϑ ≤ 15/4`, two different nodes of the ladder, `y ≤ x + 1`) |
| none | `y ≥ x + 2` with a side link above `9/16 * 2 ^ j` in some gap `j ≥ 2`, `x < j < y`, for `25/8 < ϑ < 941/251` | OPEN |
| none | [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. `25/8 < ϑ < 941/251`, if `t` lies two or more columns beyond `s` and some gap `j ≥ 2` with `x < j < y` has a side link above `9/16 * 2 ^ j`.  (For `ϑ ≤ 25/8` see `fanAboveBoth_ratio`.  If one side link of every gap is exactly `2 ^ j`, see `fanAboveFour_ratio`, for `ϑ ≤ 15/4`.  For `ϑ ≥ 941/251` row E2 itself holds, by other instances: `ratio_ge_upperI`.)
2. Rungs that are not exactly `2 ^ i`, and side links of gap `j` above `2 ^ j`.
3. The bound `ϑ` of row E2 for `ϑ ≤ 1999/1000`: there `1999/1000` is not below `min(ϑ, 2)`, so the ratio proved here says nothing against that bound.
4. Growing links with a factor other than `2`; graphs that are not ladders; randomised algorithms; lower bounds (item (3) of the task: no family is given); row E2 itself.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveBothFar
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveRungs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveThree
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveFour
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveBoth

/-! ## The reserves and the test

As in `EstimatesFanAboveBoth`, with other numbers, a third set of reserves before the window, and a second one for the columns beyond both ends. -/

/-- **The reserves before the window**, in units of `2 ^ h / 4000`: number `1` if the robot passes every link there once, number `2` if twice, any other number in general. -/
def fanAboveBothFarReserve : ℕ → ℕ → Bool → ℤ
  | 1, 0, _ => 0
  | 1, _, false => 0
  | 1, _, true => 15000
  | 2, 0, false => 0
  | 2, 0, true => 30000
  | 2, _, _ => 7010
  | _, 0, false => 4030
  | _, 0, true => 30030
  | _, _, false => 9030
  | _, _, true => 15030

/-- **The reserves of the tail**, in units of `2 ^ j / 4000`: `true` from the farther end on, where the links are not known to be light, `false` before it. -/
def fanAboveBothFarTail : Bool → ℕ → Bool → ℤ
  | _, 0, false => 0
  | false, 0, true => -31080
  | false, _, false => -7546
  | true, 0, true => -31900
  | true, _, false => -40000
  | _, _, true => -15960

/-- The classes of tours in the last `k` gaps of the window, for all states of the tail. -/
noncomputable def fanAboveBothFarRows (N s t : ℕ) (bx : List (ℕ × ℕ)) (fs : List (List ℤ × ℕ)) : ℕ → List FanAboveFourRow
  | 0 => [(0, false), (0, true), (1, false), (1, true)].map fun i => ⟨i.1, i.1, i.2, fs.map fun f => (1000 * f.1.getD (3 * N + 1) 0 + f.2 * 2 ^ N * fanAboveBothFarTail false i.1 i.2 + (fanAboveFourShift : ℤ)).toNat⟩
  | k + 1 =>
    ((fanAboveBothFarRows N s t bx fs k).flatMap (fanAboveFourMore ([0, 1, 2].map (fanAboveFourTab bx fs (2 * N + (N - 1 - k)))) ([0, 1, 2].map (fanAboveFourTab bx fs (2 * (N - 1 - k)))) ([0, 1, 2].map (fanAboveFourTab bx fs (2 * (N - 1 - k) + 1)))
      (fanAboveFourEnds s t (2 * (N - 1 - k) + 2)) (fanAboveFourEnds s t (2 * (N - 1 - k) + 3)))).foldr fanAboveFourPut []

/-- **Every tour is dear enough for one of the forms**, for a last leg from node `r` after `q` ways around column `0`. -/
noncomputable def fanAboveBothFarLeaf (J : FanAboveBothJob) (r q : ℕ) (bx : List (ℕ × ℕ)) (fs : List (List ℤ × ℕ)) : Bool :=
  fs.all (fun f => Nat.ble 1 f.2 && (J.whole || decide (f.1.getD (3 * J.N) 0 = q * f.2))) &&
  (fanAboveBothFarRows J.N J.s J.t bx fs J.N).all fun y =>
    if J.whole then [0, 1, 2].all fun n => !(Nat.beq ((y.a + n + fanAboveFourEnds J.s J.t 0) % 2) 0 && (!Nat.beq n 0 || y.z)) || (fanAboveFourPlus y.v (fanAboveFourTab bx fs (3 * J.N) n)).any fun x => Nat.ble x ((3 * J.N + 2) * fanAboveFourShift)
    else (fanAboveFourPlus y.v (fs.map fun f => (f.2 * fanAboveBothFarReserve (if !J.low && Nat.beq q 1 then 1 else 0) ((y.a + fanAboveBothKey J r q) % 2) y.z + (fanAboveFourShift : ℤ)).toNat)).any fun x => Nat.ble x ((3 * J.N + 2) * fanAboveFourShift)

/-- The test at a leaf. -/
noncomputable def fanAboveBothFarTest (J : FanAboveBothJob) (r : ℕ) (bx : List (ℕ × ℕ)) (fs : List (List ℤ × ℕ)) : Bool :=
  J.goal r && (if J.whole then fanAboveBothFarLeaf J r 0 bx fs else fanAboveBothFarLeaf J r 1 bx fs || (!J.low && fanAboveBothFarLeaf J r 2 bx fs))

/-- The bounds for the links, in units of `2 ^ h / 4`: only the last gap of the window has a side link that is not light; `g` says that it is on the side `!e`. -/
def fanAboveBothFarBox (N : ℕ) (g : Bool) : List (ℕ × ℕ) :=
  (List.range N).flatMap (fun i => [(if i + 1 = N ∧ g = false then 9 * 2 ^ i / 4 else 0, 15 * 2 ^ i), (if i + 1 = N ∧ g = true then 9 * 2 ^ i / 4 else 0, 15 * 2 ^ i)]) ++ (List.range N).map (fun i => (4 * 2 ^ (i + 1), 15 * 2 ^ (i + 1))) ++ [(4, 15)]

/-- A tree passes the test. -/
noncomputable def fanAboveBothFarGood (J : FanAboveBothJob) (g : Bool) (T : FanAboveFourTree) : Bool :=
  fanAboveBothCheck J.N J.whole (fanAboveBothFarTest J) T J.start [J.start] false (fanAboveBothFarBox J.N g) [[]] []

/-! ## The trees -/

section Trees

/-- `1` gap, from node `v` to node `2`. -/
def fanAboveBothFarTreeOneOut : Bool → ℕ → FanAboveFourTree
  | false, 0 => .go [11] (.go [13] (.go [12, 1201] (.done [1] [([(1, 1)], [])])))
  | false, 1 => .go [13] (.go [101] (.go [12, 1231] (.done [1] [([(0, 1)], [])])))
  | true, 0 => .go [11] (.go [13] (.go [12, 1201] (.done [1] [([(1, 1)], [])])))
  | true, 1 => .go [13] (.go [101] (.go [12, 1231] (.done [1] [([(0, 1)], [])])))
  | _, _ => .done [] []

/-- `1` gap, from node `2` to node `v`. -/
def fanAboveBothFarTreeOneIn : Bool → ℕ → FanAboveFourTree
  | false, 0 => .go [10] (.go [11] (.go [13, 1320] (.done [101, 102] [([(0, 1)], [])])))
  | false, 1 => .go [10] (.go [11] (.go [13, 1320] (.done [11, 1102] [([(0, 1)], [])])))
  | true, 0 => .go [10] (.go [11] (.go [13, 1320] (.done [101, 102] [([(0, 1)], [])])))
  | true, 1 => .go [10] (.go [11] (.go [13, 1320] (.done [11, 1102] [([(0, 1)], [])])))
  | _, _ => .done [] []

/-- `2` gaps, from node `v` to node `4`. -/
def fanAboveBothFarTreeTwoOut : Bool → ℕ → FanAboveFourTree
  | false, 0 => .split [1, 0, 0, 0, 0, 0, -1] (-5) (.go [12] (.go [110] (.go [13, 1320] (.go [15] (.go [14, 1423, 142013] (.done [1] [([(1, 1)], [2]), ([(0, 1)], []), ([(1, 1)], []), ([(2, 1)], [2])])))))) (.go [11] (.go [13] (.go [15] (.go [123, 12013] (.go [14, 1453, 145310] (.done [1] [([(3, 1)], []), ([(0, 1)], [1])]))))))
  | false, 1 => .split [0, 2, 0, 0, 0, 0, -1] 15 (.go [13] (.go [15] (.go [1013] (.go [12, 1231] (.go [14, 1453, 145310] (.done [1] [([(0, 1)], []), ([(0, 1)], [1])])))))) (.go [10] (.go [12] (.go [13, 1310] (.go [15] (.go [14, 1423, 142013] (.done [1] [([(1, 1)], [1]), ([(3, 1)], []), ([(5, 1)], [1])]))))))
  | false, 2 => .go [10] (.go [11] (.go [13, 1320] (.go [15] (.go [14, 1423, 142013] (.done [1] [([(2, 1)], []), ([(0, 1)], [])])))))
  | false, 3 => .go [15] (.go [113] (.go [10] (.go [12, 1231] (.go [14, 1453, 145310] (.done [1] [([(0, 1)], [])])))))
  | true, 0 => .split [-1, 0, 0, 0, 0, 0, 1] 2 (.go [11] (.go [13] (.go [15] (.go [123, 12013] (.go [14, 1453, 145310] (.done [1] [([(3, 1)], []), ([(0, 1)], [1])])))))) (.go [12] (.go [110] (.go [13, 1320] (.go [15] (.go [14, 1423, 142013] (.done [1] [([(1, 1)], []), ([(0, 1)], []), ([(2, 1)], []), ([(1, 1)], [2]), ([(0, 1)], [2])]))))))
  | true, 1 => .go [13] (.split [0, 4, 0, 0, -1, 0, 4] 45 (.go [15] (.go [1013] (.go [12, 1231] (.go [14, 1453, 145310] (.done [1] [([(0, 1)], []), ([(0, 2)], [1])]))))) (.go [15] (.go [123] (.go [10, 1013] (.go [142, 14531, 14231, 14532] (.done [1] [([(0, 3)], [1]), ([(0, 1)], []), ([(0, 1)], [1])]))))))
  | true, 2 => .go [10] (.go [11] (.go [13, 1320] (.go [15] (.go [14, 1423, 142013] (.done [1] [([(2, 1)], []), ([(0, 1)], [])])))))
  | true, 3 => .split [0, 0, 0, 1] 18 (.go [15] (.go [113] (.go [10] (.go [12, 1231] (.go [14, 1453, 145310] (.done [1] [([(0, 1)], [])])))))) (.go [11] (.go [10] (.go [12, 1231] (.go [153, 15310] (.go [14, 1423, 142013] (.done [1] [([(1, 1)], []), ([(3, 1)], []), ([(3, 1)], [1]), ([(2, 1)], []), ([(1, 1), (5, 1)], [4])]))))))
  | _, _ => .done [] []

/-- `2` gaps, from node `4` to node `v`. -/
def fanAboveBothFarTreeTwoIn : Bool → ℕ → FanAboveFourTree
  | false, 0 => .split [0, 0, 2, 0, 0, -1] 22 (.go [12] (.go [10] (.go [11] (.go [13, 1320] (.go [15, 1542, 154201] (.done [1013, 1023, 1024, 101324] [([(0, 1)], []), ([(1, 2)], [1])])))))) (.go [15] (.go [13] (.go [11] (.go [10] (.go [12, 1231] (.done [10, 1013] [([(0, 1)], [1]), ([(0, 1)], [])]))))))
  | false, 1 => .split [0, 0, 2, 0, 0, -1] 22 (.go [12] (.go [10] (.go [11] (.go [13, 1320] (.go [15, 1542, 154201] (.done [113, 11024, 11023, 11324] [([(0, 1)], []), ([(0, 1), (14, 1)], [1])])))))) (.go [15] (.go [13] (.go [11] (.go [10] (.go [12, 1231] (.done [110, 113, 11354] [([(0, 1)], [1]), ([(0, 1)], [])]))))))
  | false, 2 => .split [0, 0, 2, 0, 0, -1] 10 (.go [12] (.go [10] (.go [11] (.go [13, 1320] (.go [15, 1542, 154201] (.done [123, 12013, 124] [([(1, 1)], []), ([(0, 1)], [1])])))))) (.go [15] (.go [13] (.go [11] (.go [10] (.go [12, 1231] (.done [1] [([(0, 1)], [1]), ([(0, 1)], [])]))))))
  | false, 3 => .go [12] (.go [10] (.go [11] (.go [13, 1320] (.go [15, 1542, 154201] (.done [13, 1324, 131024] [([(0, 1)], [])])))))
  | true, 0 => .split [0, 0, 2, 0, 0, -1] 14 (.go [12] (.go [10] (.go [11] (.go [13, 1320] (.go [15, 1542, 154201] (.done [1013, 1023, 1024, 101324] [([(0, 1)], []), ([(1, 2)], [1])])))))) (.go [15] (.go [13] (.go [11] (.go [10] (.go [12, 1231] (.done [10, 1013] [([(0, 1)], [1]), ([(0, 1)], [])]))))))
  | true, 1 => .split [0, 0, 2, 0, 0, -1] 22 (.go [12] (.go [10] (.go [11] (.go [13, 1320] (.go [15, 1542, 154201] (.done [113, 11024, 11023, 11324] [([(0, 1)], []), ([(0, 1), (14, 1)], [1])])))))) (.go [15] (.go [13] (.go [12, 1245] (.go [10] (.go [11, 1132] (.done [1] [([(0, 1)], [1]), ([(0, 1)], [])]))))))
  | true, 2 => .split [0, 0, 2, 0, 0, -1] 7 (.go [12] (.go [10] (.go [11] (.go [13, 1320] (.go [15, 1542, 154201] (.done [123, 124, 12013] [([(2, 1)], []), ([(0, 1)], [1])])))))) (.go [15] (.go [13] (.go [11] (.go [10] (.go [12, 1231] (.done [1] [([(0, 1)], [1]), ([(0, 1)], [])]))))))
  | true, 3 => .go [12] (.go [10] (.go [11] (.go [13, 1320] (.go [15, 1542, 154201] (.done [13, 1324, 131024] [([(0, 1)], [])])))))
  | _, _ => .done [] []

/-- `3` gaps, from node `v`, in the last column but one, to node `6`. -/
def fanAboveBothFarTreeThreeOut : Bool → ℕ → FanAboveFourTree
  | false, 4 => .split [0, 0, 0, 0, 1] 31 (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.go [17] (.go [10135, 1013245] (.go [1642, 167532, 164532, 167542] (.done [1] [([(0, 1)], []), ([(0, 1)], [1])]))))))))) (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.go [17] (.go [16, 1645, 164235] (.done [1] [([(2, 1)], [1]), ([(0, 1)], [])]))))))))
  | false, 5 => .go [17] (.go [135] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 1675, 167532] (.done [1] [([(0, 1)], [])])))))))
  | true, 4 => .go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.split [0, 0, 0, 0, -1, -1] (-35) (.go [17] (.go [16, 1645, 164235] (.done [1] [([(1, 1)], []), ([(0, 1)], []), ([(2, 1)], [1])]))) (.go [17] (.go [10135, 1013245] (.go [1642, 167532, 164532, 167542] (.done [1] [([(0, 1)], []), ([(0, 1)], [1])])))))))))
  | true, 5 => .split [0, 0, 0, 0, 0, 1] 43 (.go [17] (.go [135] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 1675, 167532] (.done [1] [([(0, 1)], [])])))))))) (.go [13] (.split [0, 0, 0, 0, 0, 0, 0, 1] 22 (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.go [175, 17532] (.go [16, 1645, 164235] (.done [1] [([(0, 1)], [1, 1]), ([(1, 1)], [2, 2]), ([(3, 1)], []), ([(5, 1)], []), ([(0, 1)], [])]))))))) (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.go [1102, 110235] (.go [1753, 175423] (.go [16, 1645, 164235] (.done [1] [([(0, 1)], []), ([(1, 1)], [2]), ([(2, 1)], []), ([(0, 1)], [1])]))))))))))
  | _, _ => .done [] []

/-- `3` gaps, from node `6` to node `v`. -/
def fanAboveBothFarTreeThreeIn : Bool → ℕ → FanAboveFourTree
  | false, 2 => .split [0, 0, 0, 0, 2, 0, 0, 0, -1] 44 (.go [14] (.split [0, 0, 1, 0, 1, 0, 0, -2] (-8) (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.go [17, 1764, 176423] (.go [10135, 1013246, 1013245, 1013546] (.done [12] [([(0, 1)], []), ([(0, 1)], [0, 1]), ([(0, 2)], [1])])))))))) (.go [15] (.go [17, 1764] (.go [135, 13546] (.go [11] (.go [10] (.go [12] (.done [1] [([(0, 1)], [0, 1]), ([(0, 4)], [3, 2])]))))))))) (.go [17] (.go [15] (.go [13] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.done [12, 1235] [([(0, 1)], [1]), ([(0, 1)], [])]))))))))
  | false, 3 => .split [0, 0, 0, 0, 2, 0, 0, 0, -1] 33 (.go [14] (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.go [17, 1764, 176423] (.done [135, 13246, 13245, 13546] [([(0, 1)], []), ([(0, 2)], [1])])))))))) (.go [17] (.go [15] (.go [13] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.done [132, 135, 13576] [([(0, 1)], [1]), ([(0, 1)], []), ([(1, 1)], [1])]))))))))
  | false, 4 => .split [0, 0, 0, 0, 2, 0, 0, 0, -1] 19 (.go [14] (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.go [17, 1764, 176423] (.go [10135, 1013246, 1013245, 1013546] (.done [142, 14532] [([(0, 1)], []), ([(0, 2)], [1])]))))))))) (.go [17] (.go [15] (.go [13] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.done [1] [([(0, 1)], [1]), ([(0, 1)], [])]))))))))
  | false, 5 => .go [14] (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.go [17, 1764, 176423] (.done [15, 1546, 153246] [([(0, 1)], [])])))))))
  | true, 2 => .split [0, 0, 0, 0, 2, 0, 0, 0, -1] 28 (.go [14] (.split [0, 0, 2, 0, 1, 0, 0, -1] 52 (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.split [0, 0, 0, 0, 0, 1] 35 (.go [17, 1764, 176423] (.go [10135, 1013246, 1013245, 1013546] (.done [12] [([(0, 1)], []), ([(0, 2)], [1]), ([(3, 1)], [])]))) (.go [17, 1764, 176423] (.done [1235, 1246, 1245, 123546] [([(0, 1)], []), ([(1, 1)], [1, 0, 1]), ([(1, 1)], []), ([(0, 1)], [0, 0, 2])])))))))) (.go [15] (.go [17] (.go [135] (.go [11] (.go [10] (.go [12] (.done [1] [([(0, 1)], [0, 1]), ([(0, 1)], [1, 2])]))))))))) (.go [17] (.go [15] (.go [13] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.done [12, 1235] [([(0, 1)], [1]), ([(0, 1)], [])]))))))))
  | true, 3 => .split [0, 0, 0, 0, 2, 0, 0, 0, -1] 28 (.go [14] (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.split [0, 0, -2, 0, 0, 1] 35 (.go [17, 1764, 176423] (.done [135, 13246, 13245, 13546] [([(0, 1)], []), ([(0, 2)], [1])])) (.go [17, 1764, 176423] (.go [110235, 110246, 110245, 11023546] (.done [13] [([(0, 1)], []), ([(1, 1)], []), ([(0, 1)], [0, 2]), ([(1, 1)], [1, 1]), ([(2, 2)], [1]), ([(2, 1)], [])])))))))))) (.go [17] (.go [15] (.go [13] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.go [1102, 110235] (.done [13] [([(0, 1)], [1]), ([(0, 1)], [])])))))))))
  | true, 4 => .split [0, 0, 0, 0, 2, 0, 0, 0, -1] 28 (.go [14] (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.split [0, 0, 0, 0, 0, 1] 35 (.go [17, 1764, 176423] (.go [10135, 1013246, 1013245, 1013546] (.done [142, 14532] [([(0, 1)], []), ([(0, 2)], [1])]))) (.go [17, 1764, 176423] (.done [145, 146, 14235] [([(0, 1)], []), ([(2, 1)], []), ([(1, 1)], [1, 1]), ([(1, 1)], []), ([(2, 1)], [0, 2])]))))))))) (.go [17] (.go [15] (.go [13] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.done [1] [([(0, 1)], [1]), ([(0, 1)], [])]))))))))
  | true, 5 => .go [14] (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.split [0, 0, -1, -1, -1, 1] 35 (.go [17, 1764, 176423] (.done [15, 1546, 153246] [([(0, 1)], [])])) (.go [1013, 101324] (.go [17532, 17542, 17642, 1764532] (.done [15, 1546, 153246] [([(6, 1)], [2]), ([(0, 1)], [2]), ([(6, 1)], []), ([(0, 1)], [])])))))))))
  | _, _ => .done [] []

/-- `t` before the last three gaps, `s` is node `6`. -/
def fanAboveBothFarTreeBack : Bool → FanAboveFourTree
  | false => .split [0, 0, 0, 0, 2, 0, 0, 0, -1] 31 (.go [14] (.split [0, 0, 1, 0, 0, 0, 0, -1] 2 (.go [12] (.split [1, 0, 0, 0, 0, 0, -1] 4 (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.go [17, 1764, 176423] (.done [1135, 113246, 113245, 113546] [([(0, 1)], []), ([(0, 2)], [1]), ([(0, 1)], [0, 1]), ([(0, 1), (14, 1)], [1, 0, 2])])))))) (.go [13] (.go [15, 1542] (.go [17, 1764, 176423] (.done [10135, 1013246, 1013245, 1013546] [([(0, 1)], [0, 0, 2]), ([(0, 1), (14, 1)], [1, 0, 4])])))))) (.go [15] (.go [17, 1764] (.go [135, 13546] (.go [11] (.go [10] (.go [12] (.done [10] [([(0, 1)], [0, 2]), ([(0, 1)], [])]))))))))) (.go [17] (.go [15] (.go [13] (.go [11] (.go [10] (.go [12] (.split [1] 8 (.split [0, 1] 8 (.split [0, 0, 1] 15 (.go [14] (.done [102] [([(0, 1)], [1, 2]), ([(0, 1)], []), ([(0, 1)], [1, 0, 1, 2])])) (.split [0, 0, 0, 1] 15 (.split [0, 0, 0, 0, 0, 1] 30 (.split [0, 0, 0, 0, 0, 0, 1] 19 (.go [14, 1453] (.done [1132, 1135] [([(0, 1)], [1, 0, 0, 0, 0, 0, 1]), ([(0, 1)], []), ([(1, 1)], [1]), ([(1, 1)], []), ([(1, 1)], [1, 0, 2]), ([(0, 1)], [0, 0, 0, 2, 0, 0, 1]), ([(1, 1)], [0, 0, 0, 1, 2])])) (.split [0, 0, 0, 0, 0, 0, 0, 1] 38 (.go [14] (.done [1135, 1132] [([(1, 1)], [1, 1, 0, 0, 0, 0, 1]), ([(1, 1)], []), ([(0, 1)], [1, 0, 0, 1, 0, 0, 0, 1]), ([(0, 1)], []), ([(0, 1)], [1, 0, 2, 0, 0, 0, 2]), ([(0, 1)], [0, 0, 0, 1, 2]), ([(0, 1)], [1]), ([(0, 1)], [0, 0, 0, 3, 0, 0, 0, 1])])) (.go [14] (.done [102] [([(0, 1)], [1, 0, 1, 0, 0, 0, 2, 2]), ([(0, 1)], []), ([(0, 1)], [1])])))) (.go [14, 1453] (.done [102, 10235] [([(0, 1)], [1, 2, 0, 0, 1, 1]), ([(0, 1)], []), ([(0, 1)], [1, 0, 0, 0, 0, 3])]))) (.go [14] (.done [102] [([(0, 1)], [1, 0, 1, 0, 1]), ([(0, 1)], []), ([(0, 1)], [1, 2])])))) (.go [14, 1453] (.done [102, 10235] [([(0, 1)], [1, 0, 1]), ([(0, 1)], []), ([(0, 1), (3, 1)], [2])]))) (.go [14, 1453] (.done [102, 10235] [([(0, 1)], [1]), ([(0, 1)], []), ([(0, 1)], [1, 2]), ([(0, 1), (3, 1)], [2])])))))))))
  | true => .split [0, 0, 0, 0, 2, 0, 0, 0, -1] 28 (.go [14] (.split [0, 0, 1, 0, 0, 0, 0, -1] (-1) (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.split [0, 0, -1, 0, 0, 1] 35 (.go [17, 1764, 176423] (.done [1135, 113246, 113245, 113546] [([(0, 1)], []), ([(0, 2)], [1]), ([(3, 1)], []), ([(1, 1)], []), ([(0, 1), (14, 1)], [1])])) (.go [17, 1764, 176423] (.done [10235, 10245, 10246] [([(0, 1)], []), ([(2, 1)], []), ([(0, 1)], [0, 0, 2]), ([(2, 1)], [1, 0, 1]), ([(1, 2)], [1]), ([(2, 1)], [0, 0, 2]), ([(1, 1)], []), ([(0, 2)], [1])])))))))) (.go [15] (.go [17, 1764] (.go [135, 13546] (.go [11] (.go [10] (.go [12] (.done [10] [([(0, 1)], [0, 2]), ([(0, 1)], [])]))))))))) (.go [17] (.go [15] (.go [13] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.done [102, 10235] [([(0, 1)], [1]), ([(0, 1)], [])]))))))))

/-! Each of these theorems is one run of the test in the kernel. -/

theorem fanAboveBothFar_good_oneOut : ∀ (g : Bool) (v : Fin 2), fanAboveBothFarGood (fanAboveBothOut 1 true v) g (fanAboveBothFarTreeOneOut g v) = true := by decide +kernel

theorem fanAboveBothFar_good_oneIn : ∀ (g : Bool) (v : Fin 2), fanAboveBothFarGood (fanAboveBothIn 1 true v) g (fanAboveBothFarTreeOneIn g v) = true := by decide +kernel

theorem fanAboveBothFar_good_twoOut : ∀ (g : Bool) (v : Fin 4), fanAboveBothFarGood (fanAboveBothOut 2 true v) g (fanAboveBothFarTreeTwoOut g v) = true := by decide +kernel

theorem fanAboveBothFar_good_twoIn : ∀ (g : Bool) (v : Fin 4), fanAboveBothFarGood (fanAboveBothIn 2 true v) g (fanAboveBothFarTreeTwoIn g v) = true := by decide +kernel

theorem fanAboveBothFar_good_threeOut : ∀ (g : Bool) (v : Fin 2), fanAboveBothFarGood (fanAboveBothOut 3 false (v + 4)) g (fanAboveBothFarTreeThreeOut g (v + 4)) = true := by decide +kernel

theorem fanAboveBothFar_good_threeIn : ∀ (g : Bool) (v : Fin 4), fanAboveBothFarGood (fanAboveBothIn 3 false (v + 2)) g (fanAboveBothFarTreeThreeIn g (v + 2)) = true := by decide +kernel

theorem fanAboveBothFar_good_back : ∀ g : Bool, fanAboveBothFarGood (fanAboveBothBack 3) g (fanAboveBothFarTreeBack g) = true := by decide +kernel

end Trees

/-! ## The price outside the window, in whole numbers -/

/-- Rung `0`. -/
theorem fanAboveBothFar_first_num : ∀ (k : Fin 3) (z : Bool) (o n : Fin 3), (o.1 ≠ 0 ∧ (k.1 ≠ 0 → o.1 = k.1) ∧ (n.1 ≠ 0 ∨ z = true)) → fanAboveFourTop (8, 30) (1000 * o.1 - 1999 * n.1) ≤ 2 * fanAboveBothFarReserve k ((n.1 + o.1) % 2) z := by decide +kernel

/-- **The reserves before the window go from gap to gap.** -/
theorem fanAboveBothFar_front_num : ∀ (k : Fin 3) (z : Bool) (α β p q n : Fin 3), (α.1 = 1 ∨ α.1 = 2) → (β.1 = 1 ∨ β.1 = 2) → (k.1 ≠ 0 → α.1 = k.1 ∧ β.1 = k.1) → fanAboveBothGate z α β p q n = true →
    fanAboveBothMost (0, 30) (0, 30) (16, 60) α β p q n + 2 * fanAboveBothFarReserve k ((p.1 + α.1) % 2) (fanAboveBothBehind z p q n) ≤ 4 * fanAboveBothFarReserve k ((p.1 + α.1 + n.1) % 2) z := by decide +kernel

/-- **The reserves of the tail go from gap to gap**, towards column `0`: `f` says that the gap lies beyond both ends, `g` that the next one does. -/
theorem fanAboveBothFar_tail_num : ∀ (f g z : Bool) (α β p q n : Fin 3), (α.1 = 1 ∨ α.1 = 2) → (β.1 = 1 ∨ β.1 = 2) → (f = true → g = true ∧ α.1 = 2 ∧ β.1 = 2) → fanAboveBothGate z α β p q n = true →
    fanAboveBothMost (0, if f then 240 else 135) (0, if f then 240 else 135) (128, 480) α β p q n + 32 * fanAboveBothFarTail g ((p.1 + α.1 + n.1) % 2) z ≤ 16 * fanAboveBothFarTail f ((p.1 + α.1) % 2) (fanAboveBothBehind z p q n) := by decide +kernel

/-- The second reserves of the tail are the smaller ones. -/
theorem fanAboveBothFar_tail_le (g z : Bool) {d : ℕ} (hd : d < 2) : fanAboveBothFarTail g d z ≤ fanAboveBothFarTail false d z := by
  interval_cases d <;> cases g <;> cases z <;> decide

/-- **The fixed walk is paid for**: once or twice along every link before a column, and then the tail. -/
theorem fanAboveBothFar_sum_num : ∀ (k : Fin 3) (d : Fin 2) (z : Bool), k.1 ≠ 0 → fanAboveBothFarReserve k d z + fanAboveBothFarTail false d z ≤ 0 := by decide +kernel

section Ledger

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K U h M x y : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {b b' σ : Bool} {m α : Bool → ℕ → ℕ} {n : ℕ → ℕ} {o k : ℕ}

/-- **The weights** for `ϑ ≤ 15/4`: side links of gap `j` at most `15/4 · 2 ^ j`, rung `j` between `2 ^ j` and `15/4 · 2 ^ j`; between the columns `M` and `U` the side links are at most `135/64 · 2 ^ j`, and in the gap before column `M` the one on the side `σ` is at least `9/16` of its size.  `U` is the farther one of the columns of `s` and `t`; nothing more is known from there on. -/
structure FanAboveBothFarWeights (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (σ : Bool) (M U K : ℕ) : Prop where
  side0 : ∀ a, ∀ j < K, 0 ≤ rungsSide c w a j
  side1 : ∀ a, ∀ j < K, rungsSide c w a j ≤ 15 / 4 * 2 ^ j
  rung0 : ∀ j ≤ K, 2 ^ j ≤ rungsRung c w j
  rung1 : ∀ j ≤ K, rungsRung c w j ≤ 15 / 4 * 2 ^ j
  light : ∀ a, ∀ j < K, M ≤ j → j < U → rungsSide c w a j ≤ 135 / 64 * 2 ^ j
  heavy : ∀ j, j + 1 = M → 9 / 16 * 2 ^ j ≤ rungsSide c w σ j

omit [DecidableEq V] in
/-- **The gaps before column `h`**, with the reserves number `k`. -/
theorem fanAboveBothFar_front (W : FanAboveBothFarWeights c w σ M U K) (u : FanAboveLastUse K x y b b' m n) (hh : h ≤ K) (k3 : k < 3) (α2 : ∀ a j, α a j = 1 ∨ α a j = 2) (o2 : o = 1 ∨ o = 2) (same : k ≠ 0 → o = k ∧ ∀ a, ∀ j < h, α a j = k)
    (par : ∀ a, ∀ j < h, (fanAboveBothPrev o α a j + α a j + fanAboveRungsEnds b x b' y a j) % 2 = 0) :
    (n h + fanAboveBothPrev 0 m false h + fanAboveBothPrev o α false h) % 2 = (n h + fanAboveBothPrev 0 m true h + fanAboveBothPrev o α true h) % 2 ∧
      ∀ z : Bool, (fanAboveLastJoined m n h → z = true) → fanAboveBothExcess c w o α m n h ≤ 2 ^ h / 4 * fanAboveBothFarReserve k ((n h + fanAboveBothPrev 0 m false h + fanAboveBothPrev o α false h) % 2) z := by
  have go : ∀ j ≤ h, (n j + fanAboveBothPrev 0 m false j + fanAboveBothPrev o α false j) % 2 = (n j + fanAboveBothPrev 0 m true j + fanAboveBothPrev o α true j) % 2 ∧
      ∀ z : Bool, (fanAboveLastJoined m n j → z = true) → fanAboveBothExcess c w o α m n j ≤ 2 ^ j / 4 * fanAboveBothFarReserve k ((n j + fanAboveBothPrev 0 m false j + fanAboveBothPrev o α false j) % 2) z := by
    intro j
    induction j with
    | zero =>
      refine fun _ => ⟨rfl, fun z hz => ?_⟩
      have r0 := W.rung0 0 (Nat.zero_le _)
      have r1 := W.rung1 0 (Nat.zero_le _)
      rw [pow_zero] at r0 r1
      obtain ⟨n', n1, n2, n3, n4⟩ := fanAboveRungs_small (n 0)
      have key := fanAboveBothFar_first_num ⟨k, k3⟩ z ⟨o, by omega⟩ ⟨n', by omega⟩ ⟨by simp only; omega, fun h => (same h).1, u.first.imp (fun h => by simpa only [ne_eq, n4] using h) hz⟩
      simp only at key
      rw [show (n' + o) % 2 = (n 0 + 0 + o) % 2 by omega] at key
      have top := fanAboveFour_top (b := (8, 30)) (u := 1 / 8) (y := rungsRung c w 0) (by push_cast; linarith) (by push_cast; linarith) (1000 * (o : ℤ) - 1999 * (n' : ℤ))
      have key := (Int.cast_le (R := ℝ)).2 key
      have n2 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n2) (show 0 ≤ rungsRung c w 0 by linarith)
      simp only [fanAboveBothExcess, fanAboveBothPrev, Finset.sum_range_zero, pow_zero]
      push_cast at top key
      linarith
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2⟩ := ih (by omega)
      have e := fun a => fanAboveBoth_even u a (show j ≤ K by omega)
      have f := fun a => par a j (by omega)
      have e0 := e false; have e1 := e true; have f0 := f false; have f1 := f true
      have pr : (m false j + α false j) % 2 = (m true j + α true j) % 2 := by omega
      refine ⟨by simp only [fanAboveBothPrev]; omega, fun z hz => ?_⟩
      obtain ⟨p', q', n', p1, q1, n1, p2, q2, n2, be, gt⟩ := fanAboveBoth_small (z := z) pr (u.used j (by omega)) fun h => (u.joined j (by omega) h).imp id hz
      have key := fanAboveBothFar_front_num ⟨k, k3⟩ z ⟨α false j, by have := α2 false j; omega⟩ ⟨α true j, by have := α2 true j; omega⟩ p' q' n' (α2 _ _) (α2 _ _) (fun h => ⟨(same h).2 _ _ (by omega), (same h).2 _ _ (by omega)⟩) gt
      simp only at key
      have r0 := W.rung0 (j + 1) (by omega)
      have r1 := W.rung1 (j + 1) (by omega)
      rw [pow_succ] at r0 r1
      have pj : (0 : ℝ) < 2 ^ j := by positivity
      have s0 := fun a => W.side0 a j (by omega)
      have s1 := fun a => W.side1 a j (by omega)
      have gap := fanAboveBoth_gap (b₁ := (0, 30)) (b₂ := (0, 30)) (b₃ := (16, 60)) (v := 2 ^ j / 8) (α := α false j) (β := α true j) p1 q1 n1 (s0 false) (s0 true) (by linarith) (by simpa using s0 false) (by push_cast; linarith [s1 false]) (by simpa using s0 true) (by push_cast; linarith [s1 true]) (R := rungsRung c w (j + 1)) (by push_cast; linarith) (by push_cast; linarith)
      have before := i2 (fanAboveBothBehind z p' q' n') fun hZ => be ⟨hZ.1, hZ.2.1, (u.behind j hZ).imp id hz⟩
      rw [show (n j + fanAboveBothPrev 0 m false j + fanAboveBothPrev o α false j) % 2 = (p'.1 + α false j) % 2 by omega] at before
      have key := mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℝ)).2 key) (show (0 : ℝ) ≤ 2 ^ j / 8 by positivity)
      have ex : fanAboveBothExcess c w o α m n (j + 1) = fanAboveBothExcess c w o α m n j + ((1000 * α false j - 1999 * m false j) * rungsSide c w false j + (1000 * α true j - 1999 * m true j) * rungsSide c w true j - 1999 * n (j + 1) * rungsRung c w (j + 1)) := by
        unfold fanAboveBothExcess
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      rw [ex]
      simp only [fanAboveBothPrev]
      rw [show (n (j + 1) + m false j + α false j) % 2 = (p'.1 + α false j + n'.1) % 2 by omega, pow_succ]
      push_cast at key
      linarith
  exact go h le_rfl

omit [DecidableEq V] in
/-- **The tail**: from column `j ≥ M` on, for the passages of the fixed walk.  Before the farther end the gaps are light; beyond it both sides are passed twice, and the links may be anything. -/
theorem fanAboveBothFar_tail_all (W : FanAboveBothFarWeights c w σ M U K) (u : FanAboveLastUse K x y b b' m n) (hx : x ≤ U) (hy : y ≤ U) (hU : U ≤ K) : ∀ (L j : ℕ), j + L = K → M ≤ j →
    (m false j + fanAboveLastPass b x b' y false j) % 2 = (m true j + fanAboveLastPass b x b' y true j) % 2 ∧
      ∃ z : Bool, (fanAboveLastJoined m n j → z = true) ∧ fanAboveBothTailExcess c w (fanAboveLastPass b x b' y) m n j L ≤ 2 ^ j / 4 * fanAboveBothFarTail (decide (U ≤ j)) ((m false j + fanAboveLastPass b x b' y false j) % 2) z
  | 0, j, hj, _ => by
    obtain rfl : j = K := by omega
    have e : ∀ a, fanAboveLastPass b x b' y a j = 2 := fun a => by simp [fanAboveLastPass, show ¬ j < x by omega, show ¬ j < y by omega]
    rw [e, e, u.last, u.last]
    refine ⟨rfl, false, fun z => absurd (u.last false) z.1, ?_⟩
    simp [fanAboveBothTailExcess, fanAboveBothFarTail]
  | L + 1, j, hj, hM => by
    obtain ⟨i1, z, i2, i3⟩ := fanAboveBothFar_tail_all W u hx hy hU L (j + 1) (by omega) (by omega)
    have e := fun a => u.even a j (by omega)
    have f := fun a => fanAboveLast_pass_even b x b' y a j
    have e0 := e false; have e1 := e true; have f0 := f false; have f1 := f true
    have pr : (m false j + fanAboveLastPass b x b' y false j) % 2 = (m true j + fanAboveLastPass b x b' y true j) % 2 := by omega
    obtain ⟨p', q', n', p1, q1, n1, p2, q2, n2, be, gt⟩ := fanAboveBoth_small (z := z) pr (u.used j (by omega)) fun h => (u.joined j (by omega) h).imp id i2
    refine ⟨pr, fanAboveBothBehind z p' q' n', fun hZ => be ⟨hZ.1, hZ.2.1, (u.behind j hZ).imp id i2⟩, ?_⟩
    have a2 := fun a => fanAboveLast_pass b x b' y a j
    have key := fanAboveBothFar_tail_num (decide (U ≤ j)) (decide (U ≤ j + 1)) z ⟨fanAboveLastPass b x b' y false j, by have := a2 false; omega⟩ ⟨fanAboveLastPass b x b' y true j, by have := a2 true; omega⟩ p' q' n' (a2 _) (a2 _) (fun h => by
      have h := of_decide_eq_true h
      refine ⟨decide_eq_true (by omega), ?_, ?_⟩ <;> simp [fanAboveLastPass, show ¬ j < x by omega, show ¬ j < y by omega]) gt
    simp only at key
    have r0 := W.rung0 (j + 1) (by omega)
    have r1 := W.rung1 (j + 1) (by omega)
    rw [pow_succ] at r0 r1
    have pj : (0 : ℝ) < 2 ^ j := by positivity
    have s0 := fun a => W.side0 a j (by omega)
    have s1 : ∀ a, rungsSide c w a j ≤ ((if decide (U ≤ j) = true then 240 else 135 : ℕ) : ℝ) * (2 ^ j / 64) := fun a => by
      by_cases hj' : U ≤ j
      · rw [ite_eq_left (decide_eq_true hj')]; push_cast; linarith [W.side1 a j (by omega)]
      · rw [ite_eq_right (by simpa using hj')]; push_cast; linarith [W.light a j (by omega) hM (by omega)]
    have gap := fanAboveBoth_gap (b₁ := (0, if decide (U ≤ j) = true then 240 else 135)) (b₂ := (0, if decide (U ≤ j) = true then 240 else 135)) (b₃ := (128, 480)) (v := 2 ^ j / 64) (α := fanAboveLastPass b x b' y false j) (β := fanAboveLastPass b x b' y true j) p1 q1 n1 (s0 false) (s0 true) (by linarith) (by simpa using s0 false) (s1 false) (by simpa using s0 true) (s1 true) (R := rungsRung c w (j + 1)) (by push_cast; linarith) (by push_cast; linarith)
    rw [show (m false (j + 1) + fanAboveLastPass b x b' y false (j + 1)) % 2 = (p'.1 + fanAboveLastPass b x b' y false j + n'.1) % 2 by omega, pow_succ] at i3
    rw [show (m false j + fanAboveLastPass b x b' y false j) % 2 = (p'.1 + fanAboveLastPass b x b' y false j) % 2 by omega]
    have key := mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℝ)).2 key) (show (0 : ℝ) ≤ 2 ^ j / 64 by positivity)
    have ex : fanAboveBothTailExcess c w (fanAboveLastPass b x b' y) m n j (L + 1) = fanAboveBothTailExcess c w (fanAboveLastPass b x b' y) m n (j + 1) L + ((1000 * fanAboveLastPass b x b' y false j - 1999 * m false j) * rungsSide c w false j + (1000 * fanAboveLastPass b x b' y true j - 1999 * m true j) * rungsSide c w true j - 1999 * n (j + 1) * rungsRung c w (j + 1)) := by
      have sh : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.range (L + 1), f (j + i) = f j + ∑ i ∈ Finset.range L, f (j + 1 + i) := fun f => by
        rw [Finset.sum_range_succ', add_comm]
        exact congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => by rw [show j + (i + 1) = j + 1 + i by ring])
      unfold fanAboveBothTailExcess
      have s1 := sh fun i => fanAboveLastPass b x b' y false i * rungsSide c w false i + fanAboveLastPass b x b' y true i * rungsSide c w true i
      have s2 := sh fun i => m false i * rungsSide c w false i + m true i * rungsSide c w true i + n (i + 1) * rungsRung c w (i + 1)
      beta_reduce at s1 s2
      rw [s1, s2]
      ring
    rw [ex]
    push_cast at key gap
    linarith

omit [DecidableEq V] in
/-- The same with the first reserves, wherever `j` lies. -/
theorem fanAboveBothFar_tail (W : FanAboveBothFarWeights c w σ M U K) (u : FanAboveLastUse K x y b b' m n) (hx : x ≤ U) (hy : y ≤ U) (hU : U ≤ K) (L j : ℕ) (hj : j + L = K) (hM : M ≤ j) :
    (m false j + fanAboveLastPass b x b' y false j) % 2 = (m true j + fanAboveLastPass b x b' y true j) % 2 ∧
      ∃ z : Bool, (fanAboveLastJoined m n j → z = true) ∧ fanAboveBothTailExcess c w (fanAboveLastPass b x b' y) m n j L ≤ 2 ^ j / 4 * fanAboveBothFarTail false ((m false j + fanAboveLastPass b x b' y false j) % 2) z := by
  obtain ⟨a, z, a1, a2⟩ := fanAboveBothFar_tail_all W u hx hy hU L j hj hM
  exact ⟨a, z, a1, a2.trans (mul_le_mul_of_nonneg_left (Int.cast_le.2 (fanAboveBothFar_tail_le _ z (Nat.mod_lt _ (by norm_num)))) (by positivity))⟩

/-- **The fixed walk**, if both ends lie from column `M` on: before column `M` it passes every link once (ends on different sides) or twice (on the same side). -/
theorem fanAboveBothFar_fixed (H : RungsLadder G B K c) (W : FanAboveBothFarWeights c w σ M U K) (hU : U ≤ K) (hx : x ≤ U) (hy : y ≤ U) (hx' : M ≤ x) (hy' : M ≤ y)
    {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) : fanAboveLastPrice K c w b x b' y ≤ 1999 / 1000 * walkWeight w Q := by
  obtain ⟨m, n, u, hu⟩ := fanAboveLast_use H (hx.trans hU) (hy.trans hU) hQ
  obtain ⟨t1, z, t2, t3⟩ := fanAboveBothFar_tail W u hx hy hU (K - M) M (by omega) le_rfl
  have o2 : fanAboveLastOver b b' = 1 ∨ fanAboveLastOver b b' = 2 := by unfold fanAboveLastOver; split_ifs <;> simp
  obtain ⟨-, f2⟩ := fanAboveBothFar_front (k := fanAboveLastOver b b') W u (h := M) (by omega) (by omega) (fanAboveLast_pass b x b' y) o2 (fun _ => ⟨rfl, fun a j hj => by
    have g1 : j < x := by omega
    have g2 : j < y := by omega
    unfold fanAboveLastPass fanAboveLastOver
    cases a <;> cases b <;> cases b' <;> simp [g1, g2]⟩) fun a j _ => fanAboveBoth_pass_even b x b' y a j
  have e := fanAboveBoth_even u false (show M ≤ K by omega)
  have f := fanAboveBoth_pass_even b x b' y false M
  have f3 := f2 z t2
  rw [show (n M + fanAboveBothPrev 0 m false M + fanAboveBothPrev (fanAboveLastOver b b') (fanAboveLastPass b x b' y) false M) % 2 = (m false M + fanAboveLastPass b x b' y false M) % 2 by omega] at f3
  have key := fanAboveBothFar_sum_num ⟨fanAboveLastOver b b', by omega⟩ ⟨(m false M + fanAboveLastPass b x b' y false M) % 2, Nat.mod_lt _ (by norm_num)⟩ z (by simp only; omega)
  simp only at key
  have key := mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℝ)).2 key) (show (0 : ℝ) ≤ 2 ^ M / 4 by positivity)
  have sp := fun f => fanAboveBoth_split (K := K) (h := M) (N := 0) (L := K - M) (by omega) f
  rw [hu, fanAboveLastPrice, sp, sp]
  unfold fanAboveBothExcess at f3
  unfold fanAboveBothTailExcess at t3
  push_cast at key
  simp only [Finset.sum_range_zero, Nat.add_zero] at f3 t3 ⊢
  linarith

end Ledger


/-! ## The test at a leaf is sound -/

section Leaf

variable {N s t d : ℕ} {x : ℕ → ℝ} {P Q R : ℕ → ℕ} {Z : ℕ → Prop} {bx : List (ℕ × ℕ)} {fs : List (List ℤ × ℕ)}

/-- **The rows bound all tours.** -/
theorem fanAboveBothFar_rows (u0 : 0 ≤ x (3 * N + 1)) (h : FanAboveBothPasses N s t d P Q R Z) {z₀ : Bool} (hz : Z N → z₀ = true) {YT : ℝ} (hT : YT ≤ x (3 * N + 1) * (2 ^ N * fanAboveBothFarTail false d z₀)) (hb : ∀ l < 3 * N, (bx.getD l (0, 0)).1 * x (3 * N + 1) ≤ x l ∧ x l ≤ (bx.getD l (0, 0)).2 * x (3 * N + 1)) :
    ∀ k ≤ N, ∃ r ∈ fanAboveBothFarRows N s t bx fs k, r.a = P (N - k) % 2 ∧ r.b = Q (N - k) % 2 ∧ (Z (N - k) → r.z = true) ∧ FanAboveFourUp (x (3 * N + 1)) fs (fun f => f.2 * YT + fanAboveFourPart N x P Q R k f) (3 * k + 1) r.v := by
  intro k
  induction k with
  | zero =>
    intro _
    have d2 := h.d2
    refine ⟨_, List.mem_map.2 ⟨(d, z₀), ?_, rfl⟩, ?_, ?_, hz, ?_⟩
    · interval_cases d <;> cases z₀ <;> simp
    · rw [Nat.sub_zero, h.PN]; exact (Nat.mod_eq_of_lt d2).symm
    · rw [Nat.sub_zero, h.QN]; exact (Nat.mod_eq_of_lt d2).symm
    refine FanAboveFourUp.one (fun f => 1000 * f.1.getD (3 * N + 1) 0 + f.2 * 2 ^ N * fanAboveBothFarTail false d z₀) u0 fun f _ => ?_
    simp only [fanAboveFourPart, Finset.range_zero, Finset.sum_empty]
    have := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) f.2)
    push_cast; linarith
  | succ k ih =>
    intro hk
    obtain ⟨r, r1, r2, r3, r4, r5⟩ := ih (by omega)
    obtain ⟨i, rfl⟩ : ∃ i, N = i + k + 1 := ⟨N - k - 1, by omega⟩
    have e0 : i + k + 1 - k = i + 1 := by omega
    have e1 : i + k + 1 - (k + 1) = i := by omega
    have e2 : i + k + 1 - 1 - k = i := by omega
    rw [e0] at r2 r3 r4
    rw [e1]
    have p1 := h.evenP i (by omega)
    have q1 := h.evenQ i (by omega)
    obtain ⟨s', s1, s2, s3, s4, s5⟩ := fanAboveFour_more (R := [0, 1, 2].map (fanAboveFourTab bx fs (2 * (i + k + 1) + i))) (P := [0, 1, 2].map (fanAboveFourTab bx fs (2 * i))) (Q := [0, 1, 2].map (fanAboveFourTab bx fs (2 * i + 1)))
      (s₀ := fanAboveFourEnds s t (2 * i + 2)) (s₁ := fanAboveFourEnds s t (2 * i + 3)) (r := r) (h.R2 i (by omega)) (h.P2 i (by omega)) (h.Q2 i (by omega)) (by omega) (by omega) (h.used i (by omega)) fun z => (h.joined i (by omega) z).imp_right r4
    have get : ∀ l, ∀ p ≤ 2, ([0, 1, 2].map (fanAboveFourTab bx fs l)).getD p [] = fanAboveFourTab bx fs l p := fun l p hp => by
      interval_cases p <;> rfl
    rw [get _ _ (h.R2 i (by omega)), get _ _ (h.P2 i (by omega)), get _ _ (h.Q2 i (by omega))] at s5
    have mem : s' ∈ (fanAboveBothFarRows (i + k + 1) s t bx fs k).flatMap (fanAboveFourMore ([0, 1, 2].map (fanAboveFourTab bx fs (2 * (i + k + 1) + i))) ([0, 1, 2].map (fanAboveFourTab bx fs (2 * i))) ([0, 1, 2].map (fanAboveFourTab bx fs (2 * i + 1))) (fanAboveFourEnds s t (2 * i + 2)) (fanAboveFourEnds s t (2 * i + 3))) := List.mem_flatMap.2 ⟨r, r1, s1⟩
    obtain ⟨y, y1, y2, y3, y4, y5⟩ := fanAboveFour_put s' mem
    refine ⟨y, by rw [fanAboveBothFarRows, e2]; exact y1, y2.symm.trans s2, y3.symm.trans s3, fun z => ?_, ?_⟩
    · obtain ⟨z1, z2, z3⟩ := h.behind i (by omega) z
      exact y4.symm.trans (s4 z1 z2 (z3.imp_right r4))
    · refine FanAboveFourUp.mono u0 ?_ y5
      rw [s5]
      have b1 := hb (2 * (i + k + 1) + i) (by omega)
      have b2 := hb (2 * i) (by omega)
      have b3 := hb (2 * i + 1) (by omega)
      have key := ((r5.plus (.tab u0 b1.1 b1.2 (R i))).plus (.tab u0 b2.1 b2.2 (P i))).plus (.tab u0 b3.1 b3.2 (Q i))
      convert key using 1
      funext f
      rw [fanAboveFourPart, Finset.sum_range_succ, e2, fanAboveFourPart]
      simp only [fanAboveFourTerm]
      ring

variable {J : FanAboveBothJob} {r q : ℕ}

/-- **The test for a leaf is sound**, behind other gaps: some form costs at most `1999/1000` times its share of the tour.  `YT` and `Y` are what the robot pays behind and before the window above `1999/1000` times the tour. -/
theorem fanAboveBothFar_leaf (hw : J.whole = false) (ok : fanAboveBothFarLeaf J r q bx fs = true) (u0 : 0 ≤ x (3 * J.N + 1)) (h : FanAboveBothPasses J.N J.s J.t d P Q R Z) {z₀ : Bool} (hz : Z J.N → z₀ = true) {YT Y : ℝ} (hT : YT ≤ x (3 * J.N + 1) * (2 ^ J.N * fanAboveBothFarTail false d z₀))
    (hb : ∀ l < 3 * J.N, (bx.getD l (0, 0)).1 * x (3 * J.N + 1) ≤ x l ∧ x l ≤ (bx.getD l (0, 0)).2 * x (3 * J.N + 1))
    (hr : ∀ z : Bool, (Z 0 → z = true) → Y ≤ x (3 * J.N + 1) * fanAboveBothFarReserve (if !J.low && Nat.beq q 1 then 1 else 0) ((P 0 + fanAboveBothKey J r q) % 2) z) :
    ∃ f ∈ fs, 0 < f.2 ∧ 1000 * (fanAboveFourEv J.N x f.1 - q * f.2 * x (3 * J.N)) - 1999 * f.2 * fanAboveFourTour J.N x P Q R + f.2 * YT + f.2 * Y ≤ 0 := by
  unfold fanAboveBothFarLeaf at ok
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at ok
  obtain ⟨o1, o2⟩ := ok
  obtain ⟨y, r1, r2, r3, r4, r5⟩ := fanAboveBothFar_rows (fs := fs) u0 h hz hT hb J.N le_rfl
  rw [Nat.sub_self] at r2 r3 r4
  have o2 := o2 y r1
  rw [hw, ite_eq_right (by simp)] at o2
  have key := r5.plus (.one (T := fun f => f.2 * Y) (fun f => f.2 * fanAboveBothFarReserve (if !J.low && Nat.beq q 1 then 1 else 0) ((y.a + fanAboveBothKey J r q) % 2) y.z) u0 fun f _ => ?_)
  · obtain ⟨f, f1, f2⟩ := key.any u0 (by convert o2 using 3)
    have a := o1 f f1
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff] at a
    have a2 := a.2.resolve_left (by rw [hw]; simp)
    refine ⟨f, f1, Nat.le_of_ble_eq_true a.1, ?_⟩
    rw [fanAboveFour_part, a2] at f2
    push_cast at f2
    linarith
  · have k := hr y.z r4
    rw [r2, show (P 0 % 2 + fanAboveBothKey J r q) % 2 = (P 0 + fanAboveBothKey J r q) % 2 by omega]
    push_cast
    have := mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α := ℝ) f.2)
    linarith

/-- The same for the first gaps of a ladder; `n` is the number of passages of rung `0`. -/
theorem fanAboveBothFar_leaf_whole (hw : J.whole = true) (ok : fanAboveBothFarLeaf J r q bx fs = true) (u0 : 0 ≤ x (3 * J.N + 1)) (h : FanAboveBothPasses J.N J.s J.t d P Q R Z) {z₀ : Bool} (hz : Z J.N → z₀ = true) {YT : ℝ} (hT : YT ≤ x (3 * J.N + 1) * (2 ^ J.N * fanAboveBothFarTail false d z₀))
    (hb : ∀ l ≤ 3 * J.N, (bx.getD l (0, 0)).1 * x (3 * J.N + 1) ≤ x l ∧ x l ≤ (bx.getD l (0, 0)).2 * x (3 * J.N + 1)) {n : ℕ} (hn : n ≤ 2) (par : (P 0 + n + fanAboveFourEnds J.s J.t 0) % 2 = 0) (first : n ≠ 0 ∨ Z 0) :
    ∃ f ∈ fs, 0 < f.2 ∧ 1000 * fanAboveFourEv J.N x f.1 - 1999 * f.2 * fanAboveFourTour J.N x P Q R + f.2 * YT - 1999 * f.2 * n * x (3 * J.N) ≤ 0 := by
  unfold fanAboveBothFarLeaf at ok
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at ok
  obtain ⟨o1, o2⟩ := ok
  obtain ⟨y, r1, r2, r3, r4, r5⟩ := fanAboveBothFar_rows (fs := fs) u0 h hz hT (fun l hl => hb l hl.le) J.N le_rfl
  rw [Nat.sub_self] at r2 r3 r4
  have o2 := o2 y r1
  rw [hw, ite_eq_left rfl, List.all_eq_true] at o2
  have o3 := o2 n (by simp; omega)
  rw [Bool.or_eq_true] at o3
  have o3 := o3.resolve_left (by
    have a1 : Nat.beq ((y.a + n + fanAboveFourEnds J.s J.t 0) % 2) 0 = true := by
      rw [r2, show (P 0 % 2 + n + fanAboveFourEnds J.s J.t 0) % 2 = 0 by omega]; rfl
    have a2 : (!Nat.beq n 0 || y.z) = true := by
      rcases first with w4 | w4
      · rw [(fanAboveFour_beq n).2 w4, Bool.true_or]
      · rw [r4 w4, Bool.or_true]
    rw [a1, a2]; simp)
  obtain ⟨f, f1, f2⟩ := (r5.plus (.tab u0 (hb _ le_rfl).1 (hb _ le_rfl).2 n)).any u0 (by convert o3 using 3)
  have a := o1 f f1
  rw [Bool.and_eq_true] at a
  refine ⟨f, f1, Nat.le_of_ble_eq_true a.1, ?_⟩
  rw [fanAboveFour_part] at f2
  linarith

end Leaf

/-! ## The price of a plan against a tour -/

section Price

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K U h L x y o r q : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {e b b' σ : Bool} {J : FanAboveBothJob} {α : Bool → ℕ → ℕ}

/-- **The price against a tour.** -/
theorem fanAboveBothFar_price (H : RungsLadder G B K c) (hK : h + J.N + L = K) (W : FanAboveBothFarWeights c w σ (h + J.N) U K) (hx : x ≤ K) (hy : y ≤ K) (hUK : U ≤ K) (hx' : x ≤ U) (hy' : y ≤ U) (S : FanAboveBothPlace J h e b x b' y) {bx : List (ℕ × ℕ)} {fs : List (List ℤ × ℕ)} (ok : fanAboveBothFarLeaf J r q bx fs = true) (before : J.whole = false → FanAboveBothBefore J h e b x b' y r q o α)
    (hb : FanAboveFourIn J.N J.whole bx (fanAboveFourLinks c e h J.N w)) {C : ℝ} (hC : ∀ f ∈ fs, f.2 * C ≤ fanAboveFourEv J.N (fanAboveFourLinks c e h J.N w) f.1) {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) :
    C + (if J.whole then 0 else fanAboveBothFront c w o α h - q * fanAboveThreeAround c w h) + fanAboveBothBeyond c w b x b' y (h + J.N) L ≤ 1999 / 1000 * walkWeight w Q := by
  obtain ⟨m, n, u, hu⟩ := fanAboveLast_use H hx hy hQ
  obtain ⟨t1, z₀, t2, t3⟩ := fanAboveBothFar_tail W u hx' hy' hUK L (h + J.N) hK le_rfl
  choose sm s1 s2 s3 s4 using fanAboveRungs_small
  have s0 : ∀ k, fanAboveFourSide e (2 * k) = e := fun k => by unfold fanAboveFourSide; rw [ite_eq_left (by omega)]
  have s0' : ∀ k, fanAboveFourSide e (2 * k + 1) = !e := fun k => by unfold fanAboveFourSide; rw [ite_eq_right (by omega)]
  have unit : fanAboveFourLinks c e h J.N w (3 * J.N + 1) = 2 ^ h / 4 := by
    unfold fanAboveFourLinks; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have around : fanAboveFourLinks c e h J.N w (3 * J.N) = fanAboveThreeAround c w h := by
    unfold fanAboveFourLinks; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have both : ∀ j, m false j ≠ 0 ∧ m true j ≠ 0 → m e j ≠ 0 ∧ m (!e) j ≠ 0 := fun j z => by
    cases e
    exacts [z, z.symm]
  have pos := S.pos
  obtain ⟨d, hd⟩ : ∃ d, d = (m false (h + J.N) + fanAboveLastPass b x b' y false (h + J.N)) % 2 := ⟨_, rfl⟩
  have de : (m e (h + J.N) + fanAboveLastPass b x b' y e (h + J.N)) % 2 = d ∧ (m (!e) (h + J.N) + fanAboveLastPass b x b' y (!e) (h + J.N)) % 2 = d := by
    cases e
    exacts [⟨hd.symm, (hd.trans t1).symm⟩, ⟨(hd.trans t1).symm, hd.symm⟩]
  have pass : FanAboveBothPasses J.N J.s J.t d (fun i => if i < J.N then sm (m e (h + i)) else d) (fun i => if i < J.N then sm (m (!e) (h + i)) else d) (fun i => sm (n (h + i + 1))) (fun i => fanAboveLastJoined m n (h + i)) := by
    refine ⟨fun i hi => by rw [ite_eq_left hi]; exact s1 _, fun i hi => by rw [ite_eq_left hi]; exact s1 _, fun i _ => s1 _, by simp, by simp, by omega, fun i hi => ?_, fun i hi => ?_, fun i hi z => ?_, fun i hi z => ?_, fun i hi z => ?_⟩
    · have e1 := u.even e (h + i) (by omega)
      have a1 := s3 (m e (h + i))
      have a3 := s3 (n (h + i + 1))
      rw [ite_eq_left hi, show 2 * i + 2 = 2 * (i + 1) by ring]
      by_cases l : i + 1 < J.N
      · have e2 := S.ends (2 * (i + 1)) (by omega) (Or.inr (by omega))
        rw [s0, show h + 2 * (i + 1) / 2 = h + i + 1 by omega] at e2
        unfold fanAboveRungsEnds at e2
        have a2 := s3 (m e (h + (i + 1)))
        rw [ite_eq_left l]
        rw [← add_assoc h i 1] at a2 ⊢
        omega
      · have e2 := S.top.1
        have ii : i + 1 = J.N := by omega
        rw [ite_eq_right l]
        rw [← ii, ← add_assoc] at e2 de
        unfold fanAboveRungsEnds at e2
        have := de.1
        omega
    · have e1 := u.even (!e) (h + i) (by omega)
      have a1 := s3 (m (!e) (h + i))
      have a3 := s3 (n (h + i + 1))
      rw [ite_eq_left hi, show 2 * i + 3 = 2 * (i + 1) + 1 by ring]
      by_cases l : i + 1 < J.N
      · have e2 := S.ends (2 * (i + 1) + 1) (by omega) (Or.inr (by omega))
        rw [s0', show h + (2 * (i + 1) + 1) / 2 = h + i + 1 by omega] at e2
        unfold fanAboveRungsEnds at e2
        have a2 := s3 (m (!e) (h + (i + 1)))
        rw [ite_eq_left l]
        rw [← add_assoc h i 1] at a2 ⊢
        omega
      · have e2 := S.top.2
        have ii : i + 1 = J.N := by omega
        rw [ite_eq_right l]
        rw [← ii, ← add_assoc] at e2 de
        unfold fanAboveRungsEnds at e2
        have := de.2
        omega
    · beta_reduce at z
      rw [ite_eq_left hi, ite_eq_left hi, s4, s4] at z
      exact u.used (h + i) (by omega) (by
        cases e
        exacts [z, z.symm])
    · beta_reduce at z
      rw [ite_eq_left hi, ite_eq_left hi, s4, s4] at z
      simp only [ne_eq, s4]
      exact u.joined (h + i) (by omega) (by
        cases e
        exacts [z, z.symm])
    · rw [ite_eq_left hi, ite_eq_left hi]
      simp only [ne_eq, s4]
      exact ⟨(both _ ⟨z.1, z.2.1⟩).1, (both _ ⟨z.1, z.2.1⟩).2, u.behind (h + i) z⟩
  have u0 : 0 ≤ fanAboveFourLinks c e h J.N w (3 * J.N + 1) := by rw [unit]; positivity
  -- the tour in the window
  have tour : fanAboveFourTour J.N (fanAboveFourLinks c e h J.N w) (fun i => if i < J.N then sm (m e (h + i)) else d) (fun i => if i < J.N then sm (m (!e) (h + i)) else d) (fun i => sm (n (h + i + 1))) ≤ ∑ i ∈ Finset.range J.N, (m false (h + i) * rungsSide c w false (h + i) + m true (h + i) * rungsSide c w true (h + i) + n (h + i + 1) * rungsRung c w (h + i + 1)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have l1 : fanAboveFourLinks c e h J.N w (2 * J.N + i) = rungsRung c w (h + i + 1) := by
      unfold fanAboveFourLinks; rw [ite_eq_right (by omega), ite_eq_left (by omega), show 2 * J.N + i - 2 * J.N + 1 = i + 1 by omega, add_assoc]
    have l2 : fanAboveFourLinks c e h J.N w (2 * i) = rungsSide c w e (h + i) := by
      unfold fanAboveFourLinks; rw [ite_eq_left (by omega), s0, show 2 * i / 2 = i by omega]
    have l3 : fanAboveFourLinks c e h J.N w (2 * i + 1) = rungsSide c w (!e) (h + i) := by
      unfold fanAboveFourLinks; rw [ite_eq_left (by omega), s0', show (2 * i + 1) / 2 = i by omega]
    rw [l1, l2, l3]
    beta_reduce
    rw [ite_eq_left hi, ite_eq_left hi]
    have mul : ∀ (k : ℕ) {z : ℝ}, 0 ≤ z → (sm k : ℝ) * z ≤ k * z := fun k z hz => mul_le_mul_of_nonneg_right (by exact_mod_cast s2 k) hz
    have a1 := mul (m e (h + i)) (W.side0 e (h + i) (by omega))
    have a2 := mul (m (!e) (h + i)) (W.side0 (!e) (h + i) (by omega))
    have a3 := mul (n (h + i + 1)) ((pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _).trans (W.rung0 (h + i + 1) (by omega)))
    cases e <;> simp only [Bool.not_false, Bool.not_true] at a1 a2 ⊢ <;> linarith
  have tail : fanAboveBothTailExcess c w (fanAboveLastPass b x b' y) m n (h + J.N) L ≤ fanAboveFourLinks c e h J.N w (3 * J.N + 1) * (2 ^ J.N * fanAboveBothFarTail false d z₀) := by
    rw [unit, hd]; refine t3.trans (le_of_eq ?_); rw [pow_add]; ring
  have fin : ∀ {F D : ℝ}, 0 < D → D * F ≤ 0 → F ≤ 0 := fun hD h => by
    by_contra hF
    exact absurd h (not_le.2 (mul_pos hD (not_le.1 hF)))
  rw [hu, fanAboveBoth_split hK]
  unfold fanAboveBothTailExcess at tail
  unfold fanAboveBothBeyond
  generalize ∑ i ∈ Finset.range L, ((fanAboveLastPass b x b' y false (h + J.N + i) : ℝ) * rungsSide c w false (h + J.N + i) + fanAboveLastPass b x b' y true (h + J.N + i) * rungsSide c w true (h + J.N + i)) = TC at tail ⊢
  generalize ∑ i ∈ Finset.range L, ((m false (h + J.N + i) : ℝ) * rungsSide c w false (h + J.N + i) + m true (h + J.N + i) * rungsSide c w true (h + J.N + i) + n (h + J.N + i + 1) * rungsRung c w (h + J.N + i + 1)) = TT at tail ⊢
  generalize ∑ i ∈ Finset.range J.N, ((m false (h + i) : ℝ) * rungsSide c w false (h + i) + m true (h + i) * rungsSide c w true (h + i) + n (h + i + 1) * rungsRung c w (h + i + 1)) = WT at tour ⊢
  cases hw : J.whole
  · have F := before hw
    obtain ⟨p1, p2⟩ := fanAboveBothFar_front (k := if !J.low && Nat.beq q 1 then 1 else 0) W u (h := h) (by omega) (by split_ifs <;> omega) F.sides F.first (fun hk => by
      split_ifs at hk ⊢ with g
      exacts [F.once g, absurd rfl hk]) F.even
    obtain ⟨f, f1, f2, f4⟩ := fanAboveBothFar_leaf (Y := fanAboveBothExcess c w o α m n h) hw ok u0 pass t2 tail (fun l hl => hb l (Or.inl hl)) fun z hz => by
      have a1 := s3 (m e h)
      have a2 := F.key
      have a3 := fanAboveBoth_even u e (show h ≤ K by omega)
      have a4 : (n h + fanAboveBothPrev 0 m false h + fanAboveBothPrev o α false h) % 2 = (n h + fanAboveBothPrev 0 m e h + fanAboveBothPrev o α e h) % 2 := by cases e; exacts [rfl, p1]
      rw [unit, ite_eq_left pos, Nat.add_zero, show (sm (m e h) + fanAboveBothKey J r q) % 2 = (n h + fanAboveBothPrev 0 m false h + fanAboveBothPrev o α false h) % 2 by omega]
      exact p2 z hz
    rw [around] at f4
    rw [ite_eq_right (by simp)]
    have c1 := hC f f1
    have p : (0 : ℝ) < f.2 := by exact_mod_cast f2
    have c2 := mul_le_mul_of_nonneg_left tour p.le
    unfold fanAboveBothExcess at f4
    unfold fanAboveBothFront
    generalize ∑ j ∈ Finset.range h, ((m false j : ℝ) * rungsSide c w false j + m true j * rungsSide c w true j + n (j + 1) * rungsRung c w (j + 1)) = FT at f4 ⊢
    generalize ∑ j ∈ Finset.range h, ((α false j : ℝ) * rungsSide c w false j + α true j * rungsSide c w true j) = FC at f4 ⊢
    have := fin (F := 1000 * (C + (o * rungsRung c w 0 + FC - q * fanAboveThreeAround c w h) + TC) - 1999 * (n 0 * rungsRung c w 0 + (FT + WT + TT))) p (by linarith)
    linarith
  · obtain rfl := S.zero hw
    have a0 : fanAboveThreeAround c w 0 = rungsRung c w 0 := by simp [fanAboveThreeAround]
    have r0 := W.rung0 0 (Nat.zero_le _)
    rw [pow_zero] at r0
    obtain ⟨f, f1, f2, f4⟩ := fanAboveBothFar_leaf_whole hw ok u0 pass t2 tail (fun l hl => hb l (hl.lt_or_eq.imp id fun h => ⟨hw, h⟩)) (n := sm (n 0)) (s1 _) (by
      have e1 := u.first_even e
      have e2 := S.ends (2 * 0) (by omega) (Or.inl hw)
      rw [s0] at e2
      unfold fanAboveRungsEnds at e2
      simp only [Nat.mul_zero, Nat.zero_div, Nat.add_zero] at e2 ⊢
      rw [ite_eq_left pos]
      have a1 := s3 (m e 0)
      have a3 := s3 (n 0)
      omega) (by rw [ne_eq, s4]; exact u.first)
    rw [around, a0] at f4
    rw [ite_eq_left rfl, Finset.sum_range_zero]
    have c1 := hC f f1
    have p : (0 : ℝ) < f.2 := by exact_mod_cast f2
    have c2 := mul_le_mul_of_nonneg_left tour p.le
    have c3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 (s2 (n 0))) (by linarith : 0 ≤ rungsRung c w 0)) p.le
    have := fin (F := 1000 * (C + TC) - 1999 * (n 0 * rungsRung c w 0 + (0 + WT + TT))) p (by linarith)
    linarith

omit [DecidableEq V] in
/-- The links lie in the bounds at the start. -/
theorem fanAboveBothFar_box {N : ℕ} (hN : N ≤ 3) {whole : Bool} (h0 : whole = true → h = 0) (W : FanAboveBothFarWeights c w σ (h + N) U K) (hK : h + N ≤ K) : FanAboveFourIn N whole (fanAboveBothFarBox N (σ == !e)) (fanAboveFourLinks c e h N w) := by
  have unit : fanAboveFourLinks c e h N w (3 * N + 1) = 2 ^ h / 4 := by
    unfold fanAboveFourLinks; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have p : (0 : ℝ) < 2 ^ h := by positivity
  have side : ∀ i < N, ∀ a, ((if i + 1 = N ∧ σ = a then 9 * 2 ^ i / 4 else 0 : ℕ) : ℝ) * (2 ^ h / 4) ≤ rungsSide c w a (h + i) ∧ rungsSide c w a (h + i) ≤ ((15 * 2 ^ i : ℕ) : ℝ) * (2 ^ h / 4) := fun i hi a => by
    have a1 := W.side0 a (h + i) (by omega)
    have a2 := W.side1 a (h + i) (by omega)
    rw [pow_add] at a2
    refine ⟨?_, by push_cast; linarith⟩
    split_ifs with q
    · obtain ⟨q1, rfl⟩ := q
      have a3 := W.heavy (h + i) (by omega)
      rw [pow_add] at a3
      have a4 : ((9 * 2 ^ i / 4 : ℕ) : ℝ) ≤ 9 / 4 * 2 ^ i := (Nat.cast_div_le (α := ℝ)).trans (le_of_eq (by push_cast; ring))
      have a5 := mul_le_mul_of_nonneg_right a4 (show (0 : ℝ) ≤ 2 ^ h / 4 by positivity)
      linarith
    · simpa using a1
  have rung : ∀ i < N, ((4 * 2 ^ (i + 1) : ℕ) : ℝ) * (2 ^ h / 4) ≤ rungsRung c w (h + (i + 1)) ∧ rungsRung c w (h + (i + 1)) ≤ ((15 * 2 ^ (i + 1) : ℕ) : ℝ) * (2 ^ h / 4) := fun i hi => by
    have a1 := W.rung0 (h + (i + 1)) (by omega)
    have a2 := W.rung1 (h + (i + 1)) (by omega)
    rw [pow_add] at a1 a2
    push_cast
    exact ⟨by linarith, by linarith⟩
  intro l hl
  rw [unit]
  have key : ∀ (g : Bool) l, l < 3 * N ∨ l = 3 * N → (fanAboveBothFarBox N g).getD l (0, 0) = if l < 2 * N then (if l / 2 + 1 = N ∧ g = decide (l % 2 = 1) then 9 * 2 ^ (l / 2) / 4 else 0, 15 * 2 ^ (l / 2)) else if l < 3 * N then (4 * 2 ^ (l - 2 * N + 1), 15 * 2 ^ (l - 2 * N + 1)) else (4, 15) := fun g l hl => by
    unfold fanAboveBothFarBox
    have hl : l ≤ 3 * N := by omega
    clear side rung W unit
    interval_cases N <;> simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil] <;> interval_cases l <;> cases g <;> simp
  rcases hl with hl | ⟨hw, rfl⟩
  · rw [key _ l (Or.inl hl)]
    unfold fanAboveFourLinks
    by_cases c1 : l < 2 * N
    · rw [ite_eq_left c1, ite_eq_left c1]
      have k := side (l / 2) (by omega) (fanAboveFourSide e l)
      have q : (l / 2 + 1 = N ∧ σ = fanAboveFourSide e l) ↔ (l / 2 + 1 = N ∧ (σ == !e) = decide (l % 2 = 1)) := by
        refine and_congr_right fun _ => ?_
        unfold fanAboveFourSide
        rcases Nat.mod_two_eq_zero_or_one l with a | a <;> rw [a] <;> cases σ <;> cases e <;> simp
      simp only [q] at k
      exact k
    · rw [ite_eq_right c1, ite_eq_left hl, ite_eq_right c1, ite_eq_left hl]
      exact rung _ (by omega)
  · obtain rfl := h0 hw
    rw [key _ _ (Or.inr rfl), ite_eq_right (by omega), ite_eq_right (by omega)]
    have a1 := W.rung0 0 (Nat.zero_le _)
    have a2 := W.rung1 0 (Nat.zero_le _)
    unfold fanAboveFourLinks
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    simp only [fanAboveThreeAround, Finset.Ico_self, Finset.sum_empty, zero_add, add_zero]
    rw [pow_zero] at a1 a2 ⊢
    push_cast
    exact ⟨by linarith, by linarith⟩


end Price

/-! ## From a tree to a plan -/

section Run

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K U L N h x y v : ℕ} {c : Bool → ℕ → V} {σ e b b' : Bool} {J : FanAboveBothJob} {Ok : (Sym2 V → ℝ) → Prop} {T E₁ : (Sym2 V → ℝ) → ℝ} {E₂ : ℕ → (Sym2 V → ℝ) → ℝ} {D₁ : Bool → ℕ → Prop} {D₂ : ℕ → Bool → ℕ → Prop} {A : FanAboveFourTree}

/-- **A tree that passes the test gives a plan for the columns up to `h + N`**, with a price that leaves room for the tail. -/
theorem fanAboveBothFar_run (H : RungsLadder G B K c) (hK : h + J.N + L = K) (W : ∀ w, Ok w → FanAboveBothFarWeights c w σ (h + J.N) U K) (hN : J.N ≤ 3) (hs : J.start < 2 * J.N + 2) (hx : x ≤ K) (hy : y ≤ K) (hUK : U ≤ K) (hx' : x ≤ U) (hy' : y ≤ U) (S : FanAboveBothPlace J h e b x b' y)
    (ok : fanAboveBothFarGood J (σ == !e) A = true) {p q : V} (l₁ : FanAboveThreeLeg G B c p (fanAboveFourNode c e h J.start) E₁ D₁) (l₂ : ∀ r, J.goal r = true → FanAboveThreeLeg G B c (fanAboveFourNode c e h r) q (E₂ r) (D₂ r))
    (before : J.whole = false → ∀ r k, J.goal r = true → k = 1 ∨ (k = 2 ∧ J.low = false) → ∃ o α, FanAboveBothBefore J h e b x b' y r k o α ∧ ∀ w, E₁ w + E₂ r w + k * fanAboveThreeAround c w h = fanAboveBothFront c w o α h)
    (zero : J.whole = true → ∀ r, J.goal r = true → ∀ w, E₁ w + E₂ r w = 0) (hT : FanAboveThreeGoal G B Ok (c b x) (c b' y) T) :
    FanAboveEndPlan G B Ok p q (fun v => ∃ a, ∃ j ≤ h + J.N, c a j = v) (fun w => T w - fanAboveBothBeyond c w b x b' y (h + J.N) L) := by
  obtain ⟨B', H', sub⟩ := fanAboveRungs_cut H (show h + J.N ≤ K by omega)
  have l₁ : FanAboveThreeLeg G B c p (fanAboveFourNode c e h J.start) E₁ (fun a j => a = fanAboveFourSide e J.start ∧ j = h + J.start / 2) := by
    obtain ⟨L, a1, a2, -⟩ := l₁
    refine ⟨L, a1, a2, ?_⟩
    rintro a j ⟨rfl, rfl⟩
    exact List.mem_of_getLast? a1.last
  have goal : ∀ {r bx fs}, fanAboveBothFarTest J r bx fs = true → J.goal r = true := fun h => by
    unfold fanAboveBothFarTest at h
    rw [Bool.and_eq_true] at h
    exact h.1
  have go : FanAboveThreeGo G B (h + J.N) c (fun w => T w - fanAboveBothBeyond c w b x b' y (h + J.N) L) q Ok (fun _ _ => False) (fun _ => 0) p := by
    refine fanAboveThree_go l₁ fun Kn s => ?_
    refine fanAboveBoth_tree (E := E₁) (E' := E₂) (D' := D₂) H' sub S.zero (fun r bx fs h => l₂ r (goal h)) (fun w hw r bx fs o i C hC => ?_) A J.start [J.start] false _ [[]] [] Kn _ _ ok hs s (fun r hr => ?_) (fun _ h => by simp at h) (fun w hw => fanAboveBothFar_box hN S.zero (W w (s w hw)) (by omega)) (by simp) (fun w _ f hf => ?_) (fun w _ f hf => by simp at hf)
    · suffices h : C + (E₁ w + E₂ r w) + fanAboveBothBeyond c w b x b' y (h + J.N) L ≤ T w by linarith
      refine hT w hw _ fun Q hQ => ?_
      have g := goal o
      unfold fanAboveBothFarTest at o
      rw [Bool.and_eq_true] at o
      cases hw' : J.whole
      · have o2 := o.2
        rw [hw', ite_eq_right (by simp), Bool.or_eq_true, Bool.and_eq_true] at o2
        obtain ⟨k, k1, k2⟩ : ∃ k, (k = 1 ∨ (k = 2 ∧ J.low = false)) ∧ fanAboveBothFarLeaf J r k bx fs = true := by
          rcases o2 with o2 | ⟨o2, o3⟩
          · exact ⟨1, Or.inl rfl, o2⟩
          · exact ⟨2, Or.inr ⟨rfl, by simpa using o2⟩, o3⟩
        obtain ⟨o, α, F, f1⟩ := before hw' r k g k1
        have key := fanAboveBothFar_price H hK (W w hw) hx hy hUK hx' hy' S k2 (fun _ => F) i hC hQ
        rw [hw', ite_eq_right (by simp), ← f1 w] at key
        linarith
      · have o2 := o.2
        rw [hw', ite_eq_left rfl] at o2
        have key := fanAboveBothFar_price (o := 0) (α := fun _ _ => 0) H hK (W w hw) hx hy hUK hx' hy' S o2 (fun h => by simp [hw'] at h) i hC hQ
        rw [hw', ite_eq_left rfl] at key
        rw [zero hw' r g]
        exact key
    · obtain rfl := List.mem_singleton.1 hr
      exact Or.inr ⟨rfl, rfl⟩
    · rw [List.mem_singleton.1 hf, fanAboveFour_ev_nil]; linarith
  exact (go fun _ _ h => h.elim).mono (fun _ => id) (fun v ⟨a, j, hj, e⟩ => ⟨a, j, hj, e, id⟩) fun w _ => by simp

/-- **`s` is node `v` of the window.** -/
theorem fanAboveBothFar_run_out {whole : Bool} (hv : v < 2 * N) (hN : N ≤ 3) (h0 : whole = true → h = 0) (H : RungsLadder G B K c) (hK : h + N + L = K) (W : ∀ w, Ok w → FanAboveBothFarWeights c w σ (h + N) U K) (hUK : U ≤ K) (hy : h + N ≤ y) (hy' : y ≤ K) (hU : y ≤ U)
    (ok : fanAboveBothFarGood (fanAboveBothOut N whole v) (σ == !e) A = true) (hT : FanAboveThreeGoal G B Ok (c (fanAboveFourSide e v) (h + v / 2)) (c e y) T) : FanAboveEndPlan G B Ok (c (fanAboveFourSide e v) (h + v / 2)) (c e y) (· ∈ B) T := by
  have x1 : h + v / 2 < h + N := by omega
  have S : FanAboveBothPlace (fanAboveBothOut N whole v) h e (fanAboveFourSide e v) (h + v / 2) e y := fanAboveBoth_place (v := v) (by omega) (Or.inl hv) (by omega) x1 hy rfl ⟨rfl, rfl⟩ h0 fun r _ _ => fanAboveFour_same e h r v
  refine fanAboveBoth_wrap_out H hK x1 hy hy' (fanAboveBothFar_run (J := fanAboveBothOut N whole v) (E₂ := fun _ _ => 0) (D₂ := fun _ _ _ => False) H hK W hN (show v < 2 * N + 2 by omega) (by omega) hy' hUK (by omega) hU S ok (fanAboveThree_here H _ (by omega)) (fun r hr => ?_) (fun _ r k _ hk => ⟨k, _, fanAboveBoth_before (hk.imp id And.left) rfl (fun a j hj => ?_) ?_, fun w => ?_⟩) (fun _ _ _ _ => by simp) hT)
  · obtain rfl : r = 2 * N := Nat.eq_of_beq_eq_true hr
    rw [fanAboveBoth_node]
    obtain ⟨L, a1, a2, -⟩ := fanAboveThree_here H e (show h + N ≤ K by omega)
    exact ⟨L, a1, a2, fun _ _ h => h.elim⟩
  · unfold fanAboveRungsEnds
    rw [ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega)]
  · have := fanAboveFour_same e h 0 v
    rw [show fanAboveFourSide e 0 = e from rfl, show h + 0 / 2 = h by omega] at this
    unfold fanAboveRungsEnds fanAboveFourEnds fanAboveBothOut
    simp only [this]
    rw [ite_eq_right (show ¬ (e, h) = (e, y) by simp only [Prod.mk.injEq]; omega), ite_eq_right (show ¬ 0 = 2 * N by omega)]
  · rw [fanAboveBoth_front_const]; ring

/-- **`t` is node `v` of the window.** -/
theorem fanAboveBothFar_run_in {whole : Bool} (hv : v < 2 * N) (hN : N ≤ 3) (h0 : whole = true → h = 0) (H : RungsLadder G B K c) (hK : h + N + L = K) (W : ∀ w, Ok w → FanAboveBothFarWeights c w σ (h + N) U K) (hUK : U ≤ K) (hy : h + N ≤ y) (hy' : y ≤ K) (hU : y ≤ U)
    (ok : fanAboveBothFarGood (fanAboveBothIn N whole v) (σ == !e) A = true) (hT : FanAboveThreeGoal G B Ok (c e y) (c (fanAboveFourSide e v) (h + v / 2)) T) : FanAboveEndPlan G B Ok (c e y) (c (fanAboveFourSide e v) (h + v / 2)) (· ∈ B) T := by
  have x1 : h + v / 2 < h + N := by omega
  have S : FanAboveBothPlace (fanAboveBothOut N whole v) h e (fanAboveFourSide e v) (h + v / 2) e y := fanAboveBoth_place (v := v) (by omega) (Or.inl hv) (by omega) x1 hy rfl ⟨rfl, rfl⟩ h0 fun r _ _ => fanAboveFour_same e h r v
  have S : FanAboveBothPlace (fanAboveBothIn N whole v) h e e y (fanAboveFourSide e v) (h + v / 2) := S.swap rfl rfl rfl rfl
  have st := fanAboveThree_here H e (show h + N ≤ K by omega)
  nth_rw 2 [← fanAboveBoth_node (c := c) (e := e) (h := h) N] at st
  refine fanAboveBoth_wrap_in H hK x1 hy hy' (fanAboveBothFar_run (J := fanAboveBothIn N whole v) (E₂ := fun _ _ => 0) (D₂ := fun _ _ _ => False) H hK W hN (show 2 * N < 2 * N + 2 by omega) hy' (by omega) hUK hU (by omega) S ok st (fun r hr => ?_) (fun _ r k _ hk => ⟨k, _, fanAboveBoth_before (hk.imp id And.left) rfl (fun a j hj => ?_) ?_, fun w => ?_⟩) (fun _ _ _ _ => by simp) hT)
  · obtain rfl : r = v := Nat.eq_of_beq_eq_true hr
    obtain ⟨L, a1, a2, -⟩ := fanAboveThree_here H (fanAboveFourSide e r) (show h + r / 2 ≤ K by omega)
    exact ⟨L, a1, a2, fun _ _ h => h.elim⟩
  · unfold fanAboveRungsEnds
    rw [ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega)]
  · have := fanAboveFour_same e h 0 v
    rw [show fanAboveFourSide e 0 = e from rfl, show h + 0 / 2 = h by omega] at this
    unfold fanAboveRungsEnds fanAboveFourEnds fanAboveBothIn
    simp only [this]
    rw [ite_eq_right (show ¬ (e, h) = (e, y) by simp only [Prod.mk.injEq]; omega), ite_eq_right (show ¬ 0 = 2 * N by omega)]
  · rw [fanAboveBoth_front_const]; ring

/-- **`t` before the window**; the last leg may start on either side. -/
theorem fanAboveBothFar_run_back (h1 : 0 < N) (hN : N ≤ 3) (H : RungsLadder G B K c) (hK : h + N + L = K) (W : ∀ w, Ok w → FanAboveBothFarWeights c w σ (h + N) U K) (hUK : U ≤ K) (hx : x ≤ h) (hy : h + N ≤ y) (hy' : y ≤ K) (hU : y ≤ U)
    (ok : fanAboveBothFarGood (fanAboveBothBack N) (σ == !e) A = true) (hT : FanAboveThreeGoal G B Ok (c e y) (c b x) T) : FanAboveEndPlan G B Ok (c e y) (c b x) (· ∈ B) T := by
  have S : FanAboveBothPlace (fanAboveBothLow N) h e b x e y := fanAboveBoth_place (v := 99) h1 (Or.inr rfl) (by omega) (by omega) hy rfl ⟨rfl, rfl⟩ (fun h => by simp [fanAboveBothLow] at h) fun r hr h' => by
    have : 2 ≤ r := h'.resolve_left (by simp [fanAboveBothLow])
    simp only [Prod.mk.injEq]; omega
  have S : FanAboveBothPlace (fanAboveBothBack N) h e e y b x := S.swap rfl rfl rfl rfl
  have st := fanAboveThree_here H e (show h + N ≤ K by omega)
  nth_rw 2 [← fanAboveBoth_node (c := c) (e := e) (h := h) N] at st
  refine fanAboveBoth_wrap_in H hK (by omega) hy hy' (fanAboveBothFar_run (J := fanAboveBothBack N) (D₂ := fun _ _ _ => False) H hK W hN (show 2 * N < 2 * N + 2 by omega) hy' (by omega) hUK hU (by omega) S ok st (fun r hr => (fanAboveBoth_climb H h1 (by omega) hx b r (Nat.le_of_ble_eq_true hr)).back) (fun _ r k hr hk => ?_) (fun h => by simp [fanAboveBothBack] at h) hT)
  have hr := Nat.le_of_ble_eq_true hr
  have F := fanAboveBoth_before_low (J := fanAboveBothBack N) (e := e) (b := b) (x := x) (b' := e) (y := y) (r := r) (k := k) (d := !fanAboveFourSide e r) h1 rfl hx hy (by
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simp [fanAboveBothBack, fanAboveLastPass, fanAboveFourSide, show ¬ h < x by omega]
    · simp [fanAboveBothBack, fanAboveLastPass, fanAboveFourSide, show ¬ h < x by omega, show 0 < N by omega])
  refine ⟨_, _, ⟨F.sides, F.first, F.once, fun a j hj => ?_, ?_⟩, fun w => ?_⟩
  · rw [fanAboveBoth_ends_comm]; exact F.even a j hj
  · rw [fanAboveBoth_ends_comm]; exact F.key
  · obtain rfl : k = 1 := hk.resolve_right fun h => by simp [fanAboveBothBack] at h
    push_cast; ring

end Run

/-! ## The plan -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K U M x y : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {σ e b b' : Bool} {Ok : (Sym2 V → ℝ) → Prop} {T : (Sym2 V → ℝ) → ℝ}

/-- An online plan for the greatest price that every tour allows is a plan with ratio `1999/1000`. -/
theorem fanAboveBothFar_goal (H : RungsLadder G B K c) (W : ∀ w, ChordsOk G B lo θ w → FanAboveBothFarWeights c w σ M U K) (hx : x ≤ K) (hy : y ≤ K)
    (h : ∀ T, FanAboveThreeGoal G B (ChordsOk G B lo θ) (c b x) (c b' y) T → FanAboveEndPlan G B (ChordsOk G B lo θ) (c b x) (c b' y) (· ∈ B) T) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (1999 / 1000) W := by
  obtain ⟨L, hL, -⟩ := fanAboveLast_walk H hx hy b b'
  refine fanAboveThree_finish (h (fun w => sInf {r | ∃ Q, ModesTour G B (c b x) (c b' y) Q ∧ r = 1999 / 1000 * walkWeight w Q}) fun w _ C hC => ?_) fun w hw Q hQ => ?_
  · refine le_csInf ⟨_, L, hL, rfl⟩ ?_
    rintro r ⟨Q, hQ, rfl⟩
    exact hC Q hQ
  · refine csInf_le ⟨0, ?_⟩ ⟨Q, hQ, rfl⟩
    rintro r ⟨Q, hQ, rfl⟩
    obtain ⟨m, n, -, hu⟩ := fanAboveLast_use H hx hy hQ
    have ok := W w hw
    have r0 : ∀ j ≤ K, 0 ≤ rungsRung c w j := fun j hj => (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j).trans (ok.rung0 j hj)
    have : 0 ≤ walkWeight w Q := by
      rw [hu]
      refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) (r0 0 (Nat.zero_le _))) (Finset.sum_nonneg fun j hj => ?_)
      have hj := Finset.mem_range.1 hj
      exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (ok.side0 _ _ hj)) (mul_nonneg (Nat.cast_nonneg _) (ok.side0 _ _ hj))) (mul_nonneg (Nat.cast_nonneg _) (r0 _ hj))
    linarith

/-- **`t` is the farther end, `s` lies before the last heavy gap**, but not before the last column of the window, or the window begins at column `0`. -/
theorem fanAboveBothFar_plan_out (H : RungsLadder G B K c) (W : ∀ w, Ok w → FanAboveBothFarWeights c w σ M U K) (hM : M ≤ K) (hx : x < M) (near : M ≤ x + 1 ∨ M ≤ 2) (hy : M ≤ y) (hy' : y ≤ K) (hU : y ≤ U) (hUK : U ≤ K) (hT : FanAboveThreeGoal G B Ok (c b x) (c e y) T) : FanAboveEndPlan G B Ok (c b x) (c e y) (· ∈ B) T := by
  obtain rfl | rfl | ⟨h, rfl⟩ : M = 0 + 1 ∨ M = 0 + 2 ∨ ∃ h, M = h + 3 := by
    obtain h | h | h : M = 1 ∨ M = 2 ∨ 3 ≤ M := by omega
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨M - 3, by omega⟩)]
  · obtain ⟨v, v1, -, -, rfl, rfl⟩ := fanAboveBoth_number e b (Nat.zero_le x) hx
    exact fanAboveBothFar_run_out (L := K - 1) v1 (by norm_num) (fun _ => rfl) H (by omega) W hUK hy hy' hU (fanAboveBothFar_good_oneOut _ ⟨v, v1⟩) hT
  · obtain ⟨v, v1, -, -, rfl, rfl⟩ := fanAboveBoth_number e b (Nat.zero_le x) hx
    exact fanAboveBothFar_run_out (L := K - 2) v1 (by norm_num) (fun _ => rfl) H (by omega) W hUK hy hy' hU (fanAboveBothFar_good_twoOut _ ⟨v, v1⟩) hT
  · obtain ⟨v, v1, v2, -, rfl, rfl⟩ := fanAboveBoth_number e b (show h ≤ x by omega) hx
    have good := fanAboveBothFar_good_threeOut (σ == !e) ⟨v - 4, by omega⟩
    simp only [show v - 4 + 4 = v by omega] at good
    exact fanAboveBothFar_run_out (L := K - (h + 3)) v1 (by norm_num) (fun h => by simp at h) H (by omega) W hUK hy hy' hU good hT

/-- **`s` is the farther end, `t` lies before the last heavy gap**, in any column. -/
theorem fanAboveBothFar_plan_in (H : RungsLadder G B K c) (W : ∀ w, Ok w → FanAboveBothFarWeights c w σ M U K) (hM : M ≤ K) (hx : x < M) (hy : M ≤ y) (hy' : y ≤ K) (hU : y ≤ U) (hUK : U ≤ K) (hT : FanAboveThreeGoal G B Ok (c e y) (c b x) T) : FanAboveEndPlan G B Ok (c e y) (c b x) (· ∈ B) T := by
  obtain rfl | rfl | ⟨h, rfl⟩ : M = 0 + 1 ∨ M = 0 + 2 ∨ ∃ h, M = h + 3 := by
    obtain h | h | h : M = 1 ∨ M = 2 ∨ 3 ≤ M := by omega
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨M - 3, by omega⟩)]
  · obtain ⟨v, v1, -, -, rfl, rfl⟩ := fanAboveBoth_number e b (Nat.zero_le x) hx
    exact fanAboveBothFar_run_in (L := K - 1) v1 (by norm_num) (fun _ => rfl) H (by omega) W hUK hy hy' hU (fanAboveBothFar_good_oneIn _ ⟨v, v1⟩) hT
  · obtain ⟨v, v1, -, -, rfl, rfl⟩ := fanAboveBoth_number e b (Nat.zero_le x) hx
    exact fanAboveBothFar_run_in (L := K - 2) v1 (by norm_num) (fun _ => rfl) H (by omega) W hUK hy hy' hU (fanAboveBothFar_good_twoIn _ ⟨v, v1⟩) hT
  by_cases x1 : h + 1 ≤ x
  · obtain ⟨v, v1, v2, -, rfl, rfl⟩ := fanAboveBoth_number e b (show h ≤ x by omega) hx
    have good := fanAboveBothFar_good_threeIn (σ == !e) ⟨v - 2, by omega⟩
    simp only [show v - 2 + 2 = v by omega] at good
    exact fanAboveBothFar_run_in (L := K - (h + 3)) v1 (by norm_num) (fun h => by simp at h) H (by omega) W hUK hy hy' hU good hT
  · exact fanAboveBothFar_run_back (N := 3) (L := K - (h + 3)) (by norm_num) (by norm_num) H (by omega) W hUK (by omega) hy hy' hU (fanAboveBothFar_good_back _) hT

/-- **The plan**; `M` is the first column behind the last heavy gap before the farther end `max x y`. -/
theorem fanAboveBothFar_plan (H : RungsLadder G B K c) (W : ∀ w, ChordsOk G B lo θ w → FanAboveBothFarWeights c w σ M (max x y) K) (hM : M ≤ max x y) (hx : x ≤ K) (hy : y ≤ K) (near : x < M → M ≤ y → M ≤ x + 1 ∨ M ≤ 2) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (1999 / 1000) W := by
  have hUK : max x y ≤ K := max_le hx hy
  have good := fanAboveBothFar_goal H W hx hy (b := b) (b' := b')
  rcases Nat.lt_or_ge x M with x1 | x1
  · have y1 : M ≤ y := (le_max_iff.1 hM).resolve_left (by omega)
    exact good fun T hT => fanAboveBothFar_plan_out H W (hM.trans hUK) x1 (near x1 y1) y1 hy (le_max_right _ _) hUK hT
  rcases Nat.lt_or_ge y M with y1 | y1
  · exact good fun T hT => fanAboveBothFar_plan_in H W (hM.trans hUK) y1 x1 hx (le_max_left _ _) hUK hT
  · obtain ⟨L, l1, l2⟩ := fanAboveLast_walk H hx hy b b'
    exact fanAboveThree_finish (fanAboveEnd_fixed (looks_way l1) (fun v hv => (l1.mem v).2 hv) fun w _ => (l2 w).le) fun w hw Q hQ => fanAboveBothFar_fixed H (W w hw) hUK (le_max_left _ _) (le_max_right _ _) x1 y1 hQ

end Plan

/-! ## The instances -/

section Instances

/-- **Rungs `2 ^ i`, both side links of gap `j` anything in `(0, 2 ^ j]`, `1 ≤ ϑ ≤ 15/4`, any length**: ratio at most `1999/1000`, by one rule, for all places of `s = (b, x)` and `t = (b', y)` but these: `t` at least two columns beyond `s`, with a side link above `9/16 · 2 ^ j` in some gap `j ≥ 2`, `x < j < y`. -/
theorem fanAboveBothFar_ratio {n : ℕ} {θ : ℝ} {α β : ℕ → ℝ} (hα : ∀ j, 0 < α j ∧ α j ≤ 2 ^ j) (hβ : ∀ j, 0 < β j ∧ β j ≤ 2 ^ j) (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y))
    (near : ∀ j, 2 ≤ j → x < j → j < y → α j ≤ 9 / 16 * 2 ^ j ∧ β j ≤ 9 / 16 * 2 ^ j) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ 1999 / 1000 := by
  have p : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (r := fun i => 2 ^ i) (α := α) (β := β) p (fun j => (hα j).1) (fun j => (hβ j).1) h1 hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  obtain ⟨M, m1, m2, m3⟩ := fanAboveBoth_last (fun j => ¬ (α j ≤ 9 / 16 * 2 ^ j ∧ β j ≤ 9 / 16 * 2 ^ j)) (max x y)
  have mn : max x y ≤ n := max_le hx hy
  obtain ⟨σ, hσ⟩ : ∃ σ : Bool, ∀ j, j + 1 = M → 9 / 16 * 2 ^ j ≤ if σ then β j else α j := by
    cases M with
    | zero => exact ⟨true, fun j hj => by omega⟩
    | succ h =>
      rcases not_and_or.1 (m3 h rfl) with g | g
      · exact ⟨false, fun j hj => by obtain rfl : j = h := by omega
                                     simpa using (not_le.1 g).le⟩
      · exact ⟨true, fun j hj => by obtain rfl : j = h := by omega
                                    simpa using (not_le.1 g).le⟩
  have W : ∀ w, ChordsOk I'.G Finset.univ I'.lo I'.vartheta w → FanAboveBothFarWeights c w σ M (max x y) n := fun w hw => by
    obtain ⟨k1, k2⟩ := H.ok pos hw
    rw [hv] at k1 k2
    have up : ∀ {z u : ℝ}, 0 < z → z ≤ u → θ * z ≤ 15 / 4 * u := fun z0 hz => mul_le_mul h2 hz z0.le (by norm_num)
    refine ⟨fun a j hj => ?_, fun a j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun a j hj hM hj' => ?_, fun j hj => ?_⟩
    · linarith [(k1 a j hj).1, (k1 a j hj).2.1]
    · obtain ⟨q1, -, q3⟩ := k1 a j hj
      refine q3.trans (up q1 ?_)
      cases a
      · rw [e3 j hj]; exact (hα j).2
      · rw [e2 j hj]; exact (hβ j).2
    · have := (k2 j hj).2.1
      rwa [e1 j hj] at this
    · have := (k2 j hj).2.2
      rw [e1 j hj] at this
      exact this.trans (up (p j) le_rfl)
    · obtain ⟨q1, -, q3⟩ := k1 a j hj
      have l := not_not.1 (m2 j hj' hM)
      have : rungsSide c I'.lo a j ≤ 9 / 16 * 2 ^ j := by
        cases a
        · rw [e3 j hj]; exact l.1
        · rw [e2 j hj]; exact l.2
      linarith [up q1 this]
    · have q := (k1 σ j (by omega)).2.1
      have := hσ j hj
      cases σ
      · rw [e3 j (by omega)] at q; simp only [Bool.false_eq_true, ite_false] at this; linarith
      · rw [e2 j (by omega)] at q; simp only [ite_true] at this; linarith
  obtain ⟨W, hW⟩ := fanAboveBothFar_plan (b := b) (b' := b') H W m1 hx hy fun a1 a2 => by
    by_contra hc
    exact m3 (M - 1) (by omega) (near (M - 1) (by omega) (by omega) (by omega))
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by norm_num) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I' hab.1)⟩⟩

/-- **`t` at most one column beyond `s`**, in particular `s` the farther end or both in one column: no other condition.  For `2 < ϑ ≤ 15/4`, which contains the range `25/8 < ϑ < 941/251` of the task, the ratio is at most `min(ϑ, 2) - 1/1000`, for every length. -/
theorem fanAboveBothFar_back_ratio {n : ℕ} {θ : ℝ} {α β : ℕ → ℝ} (hα : ∀ j, 0 < α j ∧ α j ≤ 2 ^ j) (hβ : ∀ j, 0 < β j ∧ β j ≤ 2 ^ j) (h1 : 2 < θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) (hyx : y ≤ x + 1) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ min θ 2 - 1 / 1000 := by
  rw [min_eq_right h1.le, show (2 : ℝ) - 1 / 1000 = 1999 / 1000 by norm_num]
  exact fanAboveBothFar_ratio hα hβ (by linarith) h2 b b' hx hy hne fun j _ h3 h4 => by omega

end Instances


end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveBothFar
