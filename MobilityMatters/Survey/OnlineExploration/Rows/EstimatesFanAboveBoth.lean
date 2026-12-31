module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveFour
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ i` and both side links of a gap below `2 ^ j`, `ϑ ≤ 25/8`

Hub task #7871 (continues `EstimatesFanAboveFour`, #7851), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (2) of the task is proved up to the value `ϑ = 25/8`**: for `3 ≤ ϑ ≤ 25/8` one rule has ratio at most `1999/1000` on these ladders, for `s` and `t` anywhere and for every length.  So they give no lower bound `2` for these `ϑ`.
**The rest of the range, `25/8 < ϑ < 941/251`, stays open** (for gaps with both side links below `2 ^ j`).

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.  Both side links of gap `j` are anything in `(0, 2 ^ j]`, each for itself; rung `i` is `2 ^ i`.

1. `fanAboveBoth_ratio`: for `1 ≤ ϑ ≤ 25/8` and any two different nodes `s`, `t`, the rule `fanAboveLastRule (1999 / 1000)` has ratio at most `1999/1000`.
2. `fanAboveBoth_two_ratio`: for `2 < ϑ ≤ 25/8` this is `min(ϑ, 2) - 1/1000`.  The gain depends neither on `ϑ` nor on the length.

## Proof

*Heavy and light gaps.*  A gap is heavy if one of its side links is at least `3/4 * 2 ^ j`, and light otherwise.  In a light gap the weights are at most `25/8 * 3/4 = 75/32` times `2 ^ j`.  Let `M` be the first column behind the last heavy gap (`0` if there is none; `fanAboveBoth_last`).  All gaps from column `M` on are light, whatever their number.

*The light tail* (`fanAboveBoth_tail`).  There the robot passes every side link twice, except between the end and column `M` or the last column.  Against any tour it then has a reserve in proportion to `2 ^ M`; in units of `2 ^ M / 4000` its excess is at most `0, -29000, -6600, -15972` (passages of the tour through column `M` even; even and joined; odd; odd and joined).

*The window*: at most four gaps that end in column `M`; the last of them is heavy, and that is all that is known about it.  The robot looks at the links there and follows a decision tree (`FanAboveFourTree`, with the numbers for nodes and links of `EstimatesFanAboveFour`).  A leaf carries a certificate: combinations with natural coefficients of the possible prices and of the comparisons made before.  `fanAboveBothLeaf` runs through the classes of tours, from the reserves of the tail to the first gap of the window, with whole numbers.

*One lemma instead of many.*  `fanAboveBoth_tree` and `fanAboveBoth_price` say once and for all that a tree that passes the test (`fanAboveBothGood`) is an online plan with ratio `1999/1000`.  The theorems `fanAboveBoth_good_…` are the runs of the test, by the kernel (`decide +kernel`).

*The gaps before the window* (`fanAboveBoth_front`).  Again there is a reserve that goes from gap to gap.  In units of `2 ^ h / 4000` (`h` the first column of the window) the excess is at most `700, 25030, 4860, 12530` (passages of robot and tour together even; even and joined; odd; odd and joined), and `0, 0, 0, 12500` if the robot passes every side link there once.

*The cases* (`fanAboveBoth_plan`):
* `M = 0`, or both ends before column `M`, or both from column `M` on and on different sides: a fixed walk (`fanAboveBoth_fixed`);
* both ends from column `M` on and on the same side: a window of one gap (`fanAboveBoth_run_same`);
* one end from column `M` on, the other before it: a window of one or two gaps if `M ≤ 2`, else of three, and of four if `s` lies before the window and the heavy link of the last gap is not on the side of `t` (`fanAboveBoth_plan_out`, `fanAboveBoth_plan_in`).

## By computation (no theorem rests on this)

Local Python, one core.  The trees, their certificates and the reserves were found by search; the search took about `31` CPU-minutes, of which about `20` CPU-seconds were metered and the rest is an estimate afterwards.  What is said about the trees and reserves above is then proved in Lean, where the search plays no part.
The value `25/8` is the one for which the search was made.  Nothing was found out about larger values: they are neither known to work nor known to fail.

## Status

"Ladder" means `RungsLadder`, "weights" means `FanAboveBothWeights`, "place" means `FanAboveBothPlace`, "passages" means `FanAboveBothPasses`, "before" means `FanAboveBothBefore`, "bounds" means `FanAboveFourIn`, "goal" means `FanAboveThreeGoal`.  No source has any of these; they are our own.

| Lean | content | status |
|---|---|---|
| `fanAboveBothReserve`, `fanAboveBothTail`, `FanAboveBothJob`, `fanAboveBothKey`, `_Rows`, `_Leaf`, `_Test`, `_Check`, `_Cap`, `_Box`, `_Good`; `_Out`, `_In`, `_Low`, `_Back` | reserves, the test, and what plans are made for | DEFINED |
| `fanAboveBothTree…` | the trees | DEFINED |
| `fanAboveBothGate`, `_Behind`, `_Most`, `_Prev`, `_Excess`, `_TailExcess`, `_Front`, `_Beyond`; `FanAboveBothWeights`, `FanAboveBothPasses`, `FanAboveBothPlace`, `FanAboveBothBefore` | the terms of the proof | DEFINED |
| `fanAboveBoth_good_…` | **the runs of the test** | PROVED (by the kernel; no hypotheses, for each side of the heavy link that is named) |
| `fanAboveBoth_first_num`, `_front_num`, `_tail_num`, `_heavy_num`, `_zero_num`, `_gap`, `_small`, `_split` | the reserves from gap to gap | PROVED (hypotheses: about numbers only) |
| `fanAboveBoth_even`, `_pass_even`, `_ends_comm`, `_four_comm` | parities and ends | PROVED (hypotheses: for `_even` the passages of a tour and a column of the ladder; none for the others) |
| `fanAboveBoth_front` | **the gaps before the window** | PROVED (hypotheses: weights, the passages of a tour, the robot passes every side link there once or twice, with the parities of its ends; for the second set of reserves once) |
| `fanAboveBoth_tail` | **the light tail, any length** | PROVED (hypotheses: weights, the passages of a tour, both ends in the ladder, start from column `M` on) |
| `fanAboveBoth_fixed` | **the fixed walk** | PROVED (hypotheses: ladder, weights, both ends in the ladder, a tour, and either two passages of each side link of gap `M - 1` or both ends from column `M` on and on different sides) |
| `fanAboveBoth_rows`, `_leaf`, `_leaf_whole` | **the test at a leaf is sound** | PROVED (hypotheses: a unit `≥ 0`, passages, links in their bounds, a bound for the tail; for the last two a passed test; for `_leaf` a bound for the part before the window) |
| `fanAboveBoth_tree` | **a tree that passes the test is a plan** | PROVED (hypotheses: ladder, `h = 0` for whole windows, a last leg, the price at the leaves, a passed test, and the state of the robot) |
| `fanAboveBoth_price`, `fanAboveBoth_box` | **price against a tour**; the bounds at the start | PROVED (hypotheses: ladder, weights, both ends in the ladder, place, before, bounds, a passed test at the leaf, a tour; for `_box` at most four gaps, `h = 0` for whole windows, weights) |
| `fanAboveBoth_then`, `_around`, `_down`, `_over`, `_beyond`, `_climb`, `_wrap_out`, `_wrap_in` | walks in the tail and before the window | PROVED (hypotheses: ladder, the columns in range, and the plan or legs that are put together; for `_beyond` the passages of the robot) |
| `fanAboveBoth_front_const`, `_node`, `_number`, `_place`, `FanAboveBothPlace.swap`, `fanAboveBoth_before`, `_before_low` | the numbers of the nodes, the state before the window | PROVED (hypotheses: numbers in range, the kind of plan) |
| `fanAboveBoth_run`, `_run_out`, `_run_in`, `_run_low`, `_run_back`, `_run_same` | from a tree to a plan with a price | PROVED (hypotheses: ladder, weights, at most four gaps in the window, the place of the ends, a passed test, goal) |
| `fanAboveBoth_goal` | from plans with a price to a ratio | PROVED (hypotheses: ladder, weights, both ends in the ladder, a plan for every goal) |
| `fanAboveBoth_plan_out`, `_plan_in` | **one end from column `M` on** | PROVED (hypotheses: ladder, weights, the other end before column `M`, goal) |
| `fanAboveBoth_plan` | **the plan for any two nodes** | PROVED (hypotheses: ladder, weights, `M` and both ends in the ladder) |
| `fanAboveBoth_last` | the last gap with a property | PROVED (no hypotheses) |
| `fanAboveBoth_ratio` | **rungs `2 ^ i`, both side links in `(0, 2 ^ j]`, `1 ≤ ϑ ≤ 25/8`, any `s`, `t`** | PROVED (hypotheses: both side links in `(0, 2 ^ j]`, rungs exactly `2 ^ i`, `1 ≤ ϑ ≤ 25/8`, two different nodes of the ladder) |
| `fanAboveBoth_two_ratio` | **the same as `min(ϑ, 2) - 1/1000`** | PROVED (hypotheses: the same, with `2 < ϑ ≤ 25/8`) |
| none | the same for `25/8 < ϑ < 941/251` | OPEN |
| none | [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. `25/8 < ϑ < 941/251` on these ladders, when some gap has both side links below `2 ^ j`.  (If one side link of every gap is exactly `2 ^ j`, see `fanAboveFour_ratio`, for `ϑ ≤ 15/4`.  For `ϑ ≥ 941/251` row E2 itself holds, by other instances: `ratio_ge_upperI`.)
2. Rungs that are not exactly `2 ^ i`, and side links of gap `j` above `2 ^ j`.
3. The bound `ϑ` of row E2 for `ϑ ≤ 1999/1000`: there `1999/1000` is not below `min(ϑ, 2)`, so the ratio proved here says nothing against that bound.
4. Growing links with a factor other than `2`; graphs that are not ladders; randomised algorithms; lower bounds; row E2 itself.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveBoth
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

/-! ## The test for trees whose last leg may start on either side -/

/-- **The reserves before the window**, in units of `2 ^ h / 4000`: `true` if the robot passes every link there once. -/
def fanAboveBothReserve : Bool → ℕ → Bool → ℤ
  | false, 0, false => 700
  | false, 0, true => 25030
  | false, _, false => 4860
  | false, _, true => 12530
  | true, 0, _ => 0
  | true, _, false => 0
  | true, _, true => 12500

/-- **The reserves of the light tail**, in units of `2 ^ M / 4000`, `M` the first column of the tail. -/
def fanAboveBothTail : ℕ → Bool → ℤ
  | 0, false => 0
  | 0, true => -29000
  | _, false => -6600
  | _, true => -15972

/-- What a plan is made for: `N` gaps, `whole` if they are the first ones; the numbers of the ends (`99`: before column `h`), the first node, the nodes from which the last leg may start; `low` if one end lies before column `h`, and then `k` is the number of passages of the robot on the side `e` of gap `h`. -/
structure FanAboveBothJob where
  N : ℕ
  whole : Bool
  s : ℕ
  t : ℕ
  start : ℕ
  goal : ℕ → Bool
  low : Bool
  k : ℕ → ℕ

/-- The parity that goes into the reserve, for a last leg from node `r` after `q` ways around column `0`. -/
def fanAboveBothKey (J : FanAboveBothJob) (r q : ℕ) : ℕ := if J.low then J.k r else q + fanAboveFourEnds J.s J.t 0

/-- The classes of tours in the last `k` gaps of the window, for all states of the tail. -/
noncomputable def fanAboveBothRows (N s t : ℕ) (bx : List (ℕ × ℕ)) (fs : List (List ℤ × ℕ)) : ℕ → List FanAboveFourRow
  | 0 => [(0, false), (0, true), (1, false), (1, true)].map fun i => ⟨i.1, i.1, i.2, fs.map fun f => (1000 * f.1.getD (3 * N + 1) 0 + f.2 * 2 ^ N * fanAboveBothTail i.1 i.2 + (fanAboveFourShift : ℤ)).toNat⟩
  | k + 1 =>
    ((fanAboveBothRows N s t bx fs k).flatMap (fanAboveFourMore ([0, 1, 2].map (fanAboveFourTab bx fs (2 * N + (N - 1 - k)))) ([0, 1, 2].map (fanAboveFourTab bx fs (2 * (N - 1 - k)))) ([0, 1, 2].map (fanAboveFourTab bx fs (2 * (N - 1 - k) + 1)))
      (fanAboveFourEnds s t (2 * (N - 1 - k) + 2)) (fanAboveFourEnds s t (2 * (N - 1 - k) + 3)))).foldr fanAboveFourPut []

/-- **Every tour is dear enough for one of the forms**, for a last leg from node `r` after `q` ways around column `0`. -/
noncomputable def fanAboveBothLeaf (J : FanAboveBothJob) (r q : ℕ) (bx : List (ℕ × ℕ)) (fs : List (List ℤ × ℕ)) : Bool :=
  fs.all (fun f => Nat.ble 1 f.2 && (J.whole || decide (f.1.getD (3 * J.N) 0 = q * f.2))) &&
  (fanAboveBothRows J.N J.s J.t bx fs J.N).all fun y =>
    if J.whole then [0, 1, 2].all fun n => !(Nat.beq ((y.a + n + fanAboveFourEnds J.s J.t 0) % 2) 0 && (!Nat.beq n 0 || y.z)) || (fanAboveFourPlus y.v (fanAboveFourTab bx fs (3 * J.N) n)).any fun x => Nat.ble x ((3 * J.N + 2) * fanAboveFourShift)
    else (fanAboveFourPlus y.v (fs.map fun f => (f.2 * fanAboveBothReserve (!J.low && Nat.beq q 1) ((y.a + fanAboveBothKey J r q) % 2) y.z + (fanAboveFourShift : ℤ)).toNat)).any fun x => Nat.ble x ((3 * J.N + 2) * fanAboveFourShift)

/-- The test at a leaf. -/
noncomputable def fanAboveBothTest (J : FanAboveBothJob) (r : ℕ) (bx : List (ℕ × ℕ)) (fs : List (List ℤ × ℕ)) : Bool :=
  J.goal r && (if J.whole then fanAboveBothLeaf J r 0 bx fs else fanAboveBothLeaf J r 1 bx fs || (!J.low && fanAboveBothLeaf J r 2 bx fs))

/-- **The test for a tree**, as `fanAboveFourCheck`, but with any test `F` at the leaves; `F` also gets the node in which the leaf ends. -/
noncomputable def fanAboveBothCheck (N : ℕ) (whole : Bool) (F : ℕ → List (ℕ × ℕ) → List (List ℤ × ℕ) → Bool) : FanAboveFourTree → ℕ → List ℕ → Bool → List (ℕ × ℕ) → List (List ℤ) → List (List ℤ) → Bool
  | .cut l z L R, v, vis, low, bx, W, Cs => fanAboveFourSeen N whole vis l &&
      (fanAboveBothCheck N whole F L v vis low (bx.set l ((bx.getD l (0, 0)).1, z)) W Cs && fanAboveBothCheck N whole F R v vis low (bx.set l (z, (bx.getD l (0, 0)).2)) W Cs)
  | .split f z L R, v, vis, low, bx, W, Cs => fanAboveFourKnown N whole vis f [] &&
      (fanAboveBothCheck N whole F L v vis low bx W (Cs ++ [(fanAboveFourMul (-1) (fanAboveFourAdd f (List.replicate (3 * N + 1) 0 ++ [-z])))]) && fanAboveBothCheck N whole F R v vis low bx W (Cs ++ [fanAboveFourAdd f (List.replicate (3 * N + 1) 0 ++ [-z])]))
  | .go ps T, v, vis, low, bx, W, Cs =>
      let qs := ps.map (fanAboveFourDigits 20)
      let q := qs.headD []
      let g := fanAboveFourWalk N v q
      let r := fanAboveFourWalkEnd v q
      !qs.isEmpty && qs.all (fun p => fanAboveFourWalkOk N v p && Nat.beq (fanAboveFourWalkEnd v p) r && fanAboveFourKnown N whole vis (fanAboveFourWalk N v p) g) &&
        fanAboveBothCheck N whole F T r ((if qs.length = 1 then q else [r]) ++ vis) (low || decide (0 < g.getD (3 * N) 0)) bx (W.flatMap fun f => qs.map fun p => fanAboveFourAdd f (fanAboveFourWalk N v p)) Cs
  | .done ps cs, v, vis, low, bx, W, Cs =>
      let qs := ps.map (fanAboveFourDigits 20)
      let g := fanAboveFourWalk N v (qs.headD [])
      let r := fanAboveFourWalkEnd v (qs.headD [])
      !qs.isEmpty && qs.all (fun p => fanAboveFourWalkOk N v p && Nat.beq (fanAboveFourWalkEnd v p) r && fanAboveFourKnown N whole vis (fanAboveFourWalk N v p) g && (List.range (2 * N + 2)).all fun u => vis.contains u || p.contains u) &&
        (whole || low || decide (0 < g.getD (3 * N) 0)) &&
        F r bx (cs.map (fanAboveFourForm (W.flatMap fun f => qs.map fun p => fanAboveFourAdd f (fanAboveFourWalk N v p)) Cs))

/-- A bound above `25/8 · 2 ^ i`, in units of `2 ^ h / 4`. -/
def fanAboveBothCap (i : ℕ) : ℕ := if i = 0 then 13 else 25 * 2 ^ (i - 1)

/-- The bounds for the links, in units of `2 ^ h / 4`: only the last gap of the window has a side link that is not light; `g` says that it is on the side `!e`. -/
def fanAboveBothBox (N : ℕ) (g : Bool) : List (ℕ × ℕ) :=
  (List.range N).flatMap (fun i => [(if i + 1 = N ∧ g = false then 3 * 2 ^ i else 0, fanAboveBothCap i), (if i + 1 = N ∧ g = true then 3 * 2 ^ i else 0, fanAboveBothCap i)]) ++ (List.range N).map (fun i => (4 * 2 ^ (i + 1), 25 * 2 ^ i)) ++ [(4, 13)]

/-- A tree passes the test. -/
noncomputable def fanAboveBothGood (J : FanAboveBothJob) (g : Bool) (T : FanAboveFourTree) : Bool :=
  fanAboveBothCheck J.N J.whole (fanAboveBothTest J) T J.start [J.start] false (fanAboveBothBox J.N g) [[]] []

/-! ## The trees -/

section Trees
/-- Both ends behind the last heavy gap, on one side: one gap. -/
def fanAboveBothTreeSame : Bool → FanAboveFourTree
  | false => .go [10] (.go [11] (.go [13] (.go [101] (.done [12] [([(0, 1)], [])]))))
  | true => .go [10] (.go [11] (.go [13] (.go [101] (.done [12] [([(0, 1)], [])]))))

/-- `1` gap(s), from node `v` to node `2`. -/
def fanAboveBothTreeOneOut : Bool → ℕ → FanAboveFourTree
  | false, 0 => .go [11] (.go [13] (.go [12, 1201] (.done [1] [([(1, 1)], []), ([(0, 1)], [])])))
  | false, 1 => .go [13] (.go [101] (.go [12, 1231] (.done [1] [([(0, 1)], [])])))
  | true, 0 => .go [11] (.go [13] (.go [12, 1201] (.done [1] [([(1, 1)], [])])))
  | true, 1 => .cut 1 14 (.go [13] (.go [101] (.go [12] (.done [1] [([(0, 1)], [])])))) (.go [13] (.go [12] (.go [10] (.done [12] [([(0, 1)], [])]))))
  | _, _ => .done [] []

/-- `1` gap(s), from node `2` to node `v`. -/
def fanAboveBothTreeOneIn : Bool → ℕ → FanAboveFourTree
  | false, 0 => .go [10] (.go [11] (.go [13] (.done [101, 102] [([(0, 1)], []), ([(1, 1)], [])])))
  | false, 1 => .go [10] (.go [11] (.go [13] (.done [11] [([(0, 1)], [])])))
  | true, 0 => .go [10] (.go [11] (.go [13, 1320] (.done [101, 102] [([(0, 1)], [])])))
  | true, 1 => .go [10] (.go [11] (.go [13, 1320] (.done [11, 1102] [([(0, 1)], []), ([(1, 1)], [])])))
  | _, _ => .done [] []

/-- `2` gap(s), from node `v` to node `4`. -/
def fanAboveBothTreeTwoOut : Bool → ℕ → FanAboveFourTree
  | false, 0 => .cut 0 8 (.go [12] (.go [110] (.go [13, 1320] (.go [15] (.go [14, 1423, 142013] (.done [1] [([(1, 1)], []), ([(0, 1)], []), ([(2, 1)], [])])))))) (.go [11] (.go [13] (.go [15] (.go [123, 12013] (.go [14, 1453, 145310] (.done [1] [([(0, 1)], []), ([(3, 1)], [])]))))))
  | false, 1 => .go [13] (.split [0, 3, 0, 0, -1, 0, 4] 36 (.go [15] (.go [1013] (.go [12, 1231] (.go [14, 1453, 145310] (.done [1] [([(0, 1)], []), ([(0, 2)], [1]), ([(0, 4)], [1])]))))) (.go [15] (.go [123] (.go [10, 1013] (.go [142, 14531, 14231, 14532] (.done [1] [([(0, 3)], [1]), ([(0, 1)], []), ([(0, 1)], [1])]))))))
  | false, 2 => .go [10] (.go [11] (.go [13, 1320] (.go [15] (.go [14, 1423, 142013] (.done [1] [([(2, 1)], []), ([(0, 1)], [])])))))
  | false, 3 => .cut 3 15 (.go [15] (.go [113] (.go [10] (.go [12, 1231] (.go [14, 1453, 145310] (.done [1] [([(0, 1)], [])])))))) (.go [11] (.go [10] (.go [12, 1231] (.go [153, 15310] (.go [14, 1423, 142013] (.done [1] [([(0, 1)], []), ([(2, 1)], []), ([(3, 1)], [])]))))))
  | true, 0 => .cut 0 8 (.go [12] (.go [110] (.go [13, 1320] (.go [15] (.go [14, 1423, 142013] (.done [1] [([(2, 1)], []), ([(0, 1)], []), ([(1, 1)], [])])))))) (.go [11] (.go [13] (.go [15] (.go [123, 12013] (.go [14, 145310] (.done [1] [([(0, 1)], []), ([(2, 1)], [])]))))))
  | true, 1 => .cut 1 6 (.go [13] (.go [15] (.go [1013] (.go [12, 1231] (.go [14] (.done [1] [([(0, 1)], [])])))))) (.go [13] (.go [15] (.go [123] (.go [10, 1013] (.go [142, 14231, 14531] (.done [1] [([(0, 1)], [])]))))))
  | true, 2 => .go [10] (.go [11] (.go [13, 1320] (.go [15] (.go [14, 1423, 142013] (.done [1] [([(2, 1)], []), ([(0, 1)], [])])))))
  | true, 3 => .go [15] (.go [113] (.go [10] (.go [12, 1231] (.go [14] (.done [1] [([(0, 1)], [])])))))
  | _, _ => .done [] []

/-- `2` gap(s), from node `4` to node `v`. -/
def fanAboveBothTreeTwoIn : Bool → ℕ → FanAboveFourTree
  | false, 0 => .cut 2 12 (.go [12] (.split [2, 0, 0, 0, -1] 4 (.go [10] (.go [11] (.go [13, 1320] (.go [15, 154201] (.done [1013, 1024, 1023] [([(0, 1)], []), ([(1, 1)], [1])]))))) (.go [13] (.go [15] (.go [113] (.go [10, 1023] (.done [1] [([(0, 1)], [1]), ([(0, 1)], [])]))))))) (.split [0, 0, 1, 0, 0, -1] (-3) (.go [12] (.go [10] (.go [11] (.go [13, 1320] (.go [15] (.done [1013, 1023, 1024] [([(0, 1)], []), ([(1, 1)], [1])])))))) (.go [15] (.go [13] (.go [11] (.go [10] (.go [12, 1231] (.done [10, 1013] [([(0, 1)], []), ([(0, 1), (3, 1)], [4]), ([(0, 1)], [2])])))))))
  | false, 1 => .go [12] (.go [10] (.split [0, 0, 1, 0, -2, 0, 2] 10 (.go [11] (.go [13, 1320] (.go [15, 154201] (.done [113, 11024, 11023] [([(0, 1)], []), ([(0, 1)], [1]), ([(0, 2)], [1])])))) (.go [132] (.go [15] (.go [113, 11024, 11023] (.done [1] [([(0, 2)], [1]), ([(0, 1)], []), ([(0, 1)], [1])]))))))
  | false, 2 => .split [0, 0, 2, 0, 0, -1] 10 (.go [12] (.go [10] (.go [11] (.go [13, 1320] (.go [15, 154201] (.done [123, 12013, 124] [([(1, 1)], []), ([(0, 1)], []), ([(0, 1)], [1])])))))) (.go [15] (.go [13] (.go [11] (.go [10] (.go [12, 1231] (.done [1] [([(0, 1)], [1]), ([(0, 1)], [])]))))))
  | false, 3 => .go [12] (.split [-2, 0, -1, 0, -1] (-17) (.go [10] (.go [11] (.go [13, 1320] (.go [15, 154201] (.done [13, 131024] [([(0, 1)], []), ([(0, 1)], [1])]))))) (.go [10] (.go [132] (.go [11, 1102] (.go [153, 15420, 15320] (.done [13, 131024] [([(0, 1)], [1]), ([(2, 1)], []), ([(4, 1)], []), ([(3, 1)], [1])]))))))
  | true, 0 => .cut 2 8 (.cut 5 26 (.go [12] (.go [154] (.go [13, 1324] (.go [11] (.go [10, 1023] (.done [1] [([(0, 1)], []), ([(1, 1)], [])])))))) (.go [12] (.go [10] (.go [11] (.go [13, 1320] (.go [15, 1542, 154201] (.done [1013, 1024, 1023, 101324] [([(0, 1)], [])]))))))) (.cut 5 22 (.go [15] (.go [13] (.go [11] (.go [10] (.go [12, 1231] (.done [10, 1013] [([(0, 1)], [])])))))) (.go [12] (.go [10] (.go [11] (.go [13, 1320] (.go [15] (.done [1013, 1023, 1024] [([(0, 1)], []), ([(1, 1)], [])])))))))
  | true, 1 => .go [12] (.go [10] (.split [0, 0, 2, 0, -3, 0, 6] 45 (.go [11] (.go [13, 1320] (.go [15, 1542, 154201] (.done [113, 11024, 11023, 11324] [([(0, 1)], []), ([(1, 1)], []), ([(0, 3), (14, 1)], [2]), ([(0, 2), (7, 3)], [1])])))) (.go [132] (.go [15, 1542] (.go [113, 11024, 11023, 11324] (.done [1] [([(0, 2)], [1]), ([(0, 1)], []), ([(3, 1)], [])]))))))
  | true, 2 => .split [0, 0, 2, 0, 0, -1] 7 (.go [12] (.go [10] (.go [11] (.go [13, 1320] (.go [15, 1542, 154201] (.done [123, 12013, 124] [([(1, 1)], []), ([(0, 1)], [1]), ([(2, 1)], [])])))))) (.go [15] (.go [13] (.go [11] (.go [10] (.go [12, 1231] (.done [1] [([(0, 1)], [1]), ([(0, 1)], [])]))))))
  | true, 3 => .go [12] (.split [-1, 0, -1, 0, -3, -2] (-74) (.go [10] (.go [11] (.go [13, 1320] (.go [15, 1542, 154201] (.done [13, 1324, 131024] [([(0, 1)], []), ([(2, 1)], []), ([(0, 2)], [1])]))))) (.go [10] (.go [1542] (.go [13, 1324] (.go [11, 1102] (.done [13, 1320] [([(0, 2)], [1]), ([(0, 1)], [2]), ([(0, 1)], []), ([(3, 2)], [1])]))))))
  | _, _ => .done [] []

/-- `3` gap(s), from node `v` to node `6`. -/
def fanAboveBothTreeThreeOut : Bool → ℕ → FanAboveFourTree
  | false, 2 => .cut 2 6 (.go [14] (.go [102] (.go [11] (.go [13] (.go [15, 1542] (.go [17] (.split [0, 1, 0, 1, 0, 1, 0, -1] 0 (.go [10135] (.go [142] (.go [16] (.done [1] [([(0, 1)], []), ([(0, 1)], [2])])))) (.go [16, 1645, 164235] (.done [1] [([(2, 1)], []), ([(0, 1)], []), ([(1, 1)], [2])]))))))))) (.go [10] (.go [11] (.go [13] (.go [15] (.go [17] (.split [0, 1, 0, 1, 0, 1, 0, -1] 10 (.go [10135] (.go [14532, 142] (.go [16, 1675, 167532] (.done [1] [([(3, 1)], [])])))) (.go [145, 14235] (.go [16, 1675, 167532] (.done [1] [([(3, 1)], []), ([(0, 1)], []), ([(0, 1)], [2])])))))))))
  | false, 3 => .split [0, 2, 0, -1] 0 (.go [11] (.cut 3 13 (.go [153] (.go [17] (.go [10135] (.go [12] (.go [14, 1453] (.go [16, 1675, 167532] (.done [1] [([(0, 1)], []), ([(0, 1)], [2])]))))))) (.go [10] (.go [12] (.cut 2 6 (.go [14] (.go [1102] (.go [153, 15423] (.go [17] (.go [16, 1645, 164235] (.done [1] [([(2, 1)], []), ([(1, 1)], []), ([(0, 1)], [])])))))) (.go [110] (.go [153] (.go [17] (.go [145, 14235] (.go [16, 1675] (.done [1] [([(0, 1)], []), ([(2, 1)], [])]))))))))))) (.go [15] (.split [0, 3, 0, 2, 0, 0, 0, -1] 40 (.go [17] (.go [1135] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 1675, 167532] (.done [1] [([(0, 1)], []), ([(0, 1)], [1]), ([(0, 1)], [1, 1])]))))))) (.go [17] (.go [145] (.go [12, 1235] (.go [10] (.go [11] (.go [10] (.go [1642, 167532, 164532, 167542] (.done [1] [([(0, 1)], [0, 1]), ([(0, 1)], [1]), ([(0, 2)], [0, 1])]))))))))))
  | false, 4 => .go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.split [0, 0, -1, -1, -1, -1] (-36) (.go [17] (.go [16, 1645, 164235] (.done [1] [([(1, 1)], []), ([(0, 1)], []), ([(2, 1)], [1])]))) (.go [17] (.go [10135, 1013245] (.go [1642, 167532, 164532, 167542] (.done [1] [([(0, 1)], [1]), ([(0, 1)], [])])))))))))
  | false, 5 => .split [0, 0, 0, -2, 0, 3, 0, -1] 44 (.go [17] (.go [135] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 1675, 167532] (.done [1] [([(0, 1)], []), ([(0, 2)], [1])])))))))) (.go [13] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.go [1102, 110235] (.go [1753, 175423] (.go [16, 1645, 164235] (.done [1] [([(0, 1)], []), ([(1, 1)], []), ([(1, 3)], [2])])))))))))
  | true, 2 => .cut 2 15 (.go [14] (.go [102] (.go [11] (.go [13] (.go [15, 1542] (.split [0, 0, 0, 0, -2, -3, 0, 2] 7 (.go [17] (.go [16, 1645, 164235] (.done [1] [([(1, 1)], []), ([(0, 1)], []), ([(2, 1)], []), ([(1, 2)], [1])]))) (.go [17] (.go [10135, 1013245] (.go [1642, 167532] (.done [1] [([(0, 2)], [1]), ([(0, 1)], []), ([(0, 3)], [2]), ([(0, 1)], [1])])))))))))) (.go [10] (.go [11] (.go [13] (.go [15] (.go [17] (.split [0, 0, 0, -1, 0, 3, 0, 1, -1] 135 (.go [145, 14235] (.go [16] (.done [1] [([(0, 1)], []), ([(0, 2), (1, 1)], [2]), ([(1, 1)], [])]))) (.go [16] (.go [14] (.done [16] [([(0, 3)], [1]), ([(0, 1)], [1])])))))))))
  | true, 3 => .cut 3 20 (.go [15] (.go [17] (.go [1135] (.go [10] (.go [12] (.go [14, 1453] (.go [16] (.done [1] [([(0, 1)], [])])))))))) (.go [11] (.go [10] (.go [12] (.go [14] (.go [1102] (.go [153, 15423] (.go [17] (.go [16, 1645, 164235] (.done [1] [([(1, 1)], []), ([(0, 1)], [])])))))))))
  | true, 4 => .go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.split [0, 0, 0, 0, -1, -1] (-36) (.go [17] (.go [16, 1645, 164235] (.done [1] [([(1, 1)], []), ([(0, 1)], []), ([(2, 1)], []), ([(2, 1)], [1])]))) (.go [17] (.go [10135, 1013245] (.go [1642, 167532, 164532] (.done [1] [([(0, 1)], [1]), ([(0, 1)], [])])))))))))
  | true, 5 => .go [17] (.go [135] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.go [16] (.done [1] [([(0, 1)], [])])))))))
  | _, _ => .done [] []

/-- `3` gap(s), from node `6` to node `v`. -/
def fanAboveBothTreeThreeIn : Bool → ℕ → FanAboveFourTree
  | false, 2 => .split [0, 0, 0, 0, 2, 0, 0, 0, -1] 44 (.go [14] (.split [0, 0, 2, 0, 0, 0, 0, -1] 22 (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.split [0, 0, 0, 5, -3, 3, 0, -2] (-17) (.go [17, 176423] (.go [10135, 1013246, 1013245] (.done [12] [([(0, 1)], []), ([(0, 3)], [0, 0, 1]), ([(0, 3)], [3, 0, 1]), ([(0, 2)], [1]), ([(0, 2)], [0, 1])]))) (.go [17, 176423] (.done [1235, 1245, 1246] [([(0, 1)], []), ([(1, 1)], []), ([(2, 1)], [0, 1]), ([(1, 4), (2, 6)], [5, 0, 2]), ([(2, 1)], []), ([(1, 2)], [0, 0, 1]), ([(1, 5)], [0, 5, 1]), ([(1, 2)], [1])])))))))) (.go [15] (.go [17] (.go [135] (.go [11] (.go [10] (.go [12] (.done [1] [([(0, 1)], [0, 1]), ([(0, 1)], [])]))))))))) (.go [17] (.go [15] (.go [13] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.done [12, 1235] [([(0, 1)], [1]), ([(0, 1)], [])]))))))))
  | false, 3 => .split [0, 0, 0, 0, 2, 0, 0, 0, -1] 36 (.go [14] (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.go [17] (.done [135, 13245, 13246] [([(0, 1)], []), ([(0, 2)], [1])])))))))) (.go [17] (.go [15] (.go [13] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.done [132, 135, 13576] [([(0, 1)], [1]), ([(0, 1)], []), ([(1, 1)], [1])]))))))))
  | false, 4 => .split [0, 0, 0, 0, 2, 0, 0, 0, -1] 44 (.go [14] (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.split [0, 0, 5, 5, -3, 3, 0, -2] (-18) (.go [17, 176423] (.go [10135, 1013246, 1013245] (.done [142, 14532] [([(0, 1)], []), ([(0, 3)], [3, 1]), ([(0, 3)], [0, 1]), ([(0, 2)], [1])]))) (.go [17, 176423] (.done [145, 14235, 146] [([(0, 1)], []), ([(1, 1)], []), ([(0, 4), (2, 6)], [5, 2]), ([(2, 1)], []), ([(0, 2)], [1]), ([(0, 2)], [0, 1])]))))))))) (.go [17] (.go [15] (.go [13] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.done [1] [([(0, 1)], [1]), ([(0, 1)], [])]))))))))
  | false, 5 => .go [14] (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.go [17] (.done [15] [([(0, 1)], [])])))))))
  | true, 2 => .split [0, 0, 0, 0, 2, 0, 0, 0, -1] 36 (.go [14] (.split [0, 0, 2, 0, 0, 0, 0, -1] 22 (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.split [0, 0, 0, -4, 2, -2, 0, 1, 1] 32 (.go [17, 1764, 176423] (.done [1235, 1245, 1246] [([(0, 1)], []), ([(1, 1)], []), ([(2, 1)], []), ([(1, 2), (2, 6)], [5, 0, 2]), ([(2, 1)], [0, 1]), ([(1, 2)], [1]), ([(1, 1), (2, 1)], [0, 0, 1]), ([(0, 2)], [0, 1])])) (.go [17, 1764, 176423] (.go [10135, 1013246, 1013245, 1013546] (.done [12] [([(0, 1)], []), ([(0, 2)], [0, 0, 1]), ([(0, 2)], [1]), ([(0, 2)], [2, 0, 1])]))))))))) (.go [15] (.go [17, 1764] (.go [135, 13546] (.go [11] (.go [10] (.go [12] (.done [1] [([(0, 1)], [0, 1]), ([(1, 1)], [])]))))))))) (.go [17] (.go [15] (.go [13] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.done [12, 1235] [([(0, 1)], [1]), ([(0, 1)], [])]))))))))
  | true, 3 => .split [0, 0, 0, 0, 2, 0, 0, 0, -1] 28 (.go [14] (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.go [17, 1764, 176423] (.done [135, 13246, 13245, 13546] [([(0, 1)], []), ([(0, 2)], [1])])))))))) (.go [17] (.go [15] (.go [13] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.done [132, 135, 13576] [([(0, 1)], [1]), ([(0, 1)], [])]))))))))
  | true, 4 => .split [0, 0, 0, 0, 2, 0, 0, 0, -1] 14 (.go [14] (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.cut 5 36 (.go [17, 1764, 176423] (.go [10135, 1013246, 1013546, 1013245] (.done [142, 14532] [([(0, 1)], []), ([(0, 2)], [1])]))) (.go [17, 1764, 176423] (.done [145, 14235, 146] [([(0, 1)], []), ([(2, 1)], []), ([(2, 1)], [1]), ([(1, 1)], [])]))))))))) (.go [17] (.go [15] (.go [13] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.done [1] [([(0, 1)], [1]), ([(0, 1)], [])]))))))))
  | true, 5 => .go [14] (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.go [17, 1764, 176423] (.done [15, 1546, 153246] [([(0, 1)], [])])))))))
  | _, _ => .done [] []

/-- Three gaps, from node `v` of the first column to node `6`, the heavy side is `!e`. -/
def fanAboveBothTreeThreeFar : ℕ → FanAboveFourTree
  | 0 => .go [11] (.go [13] (.go [15] (.split [0, 0, 0, 3, 0, 0, 0, -1] 46 (.go [17] (.go [10135] (.go [12] (.go [14, 1453] (.go [16] (.done [1] [([(0, 1)], []), ([(0, 2)], [1])])))))) (.go [17] (.go [145] (.go [12, 1235] (.go [164, 16453, 16753] (.done [1] [([(0, 2)], [1]), ([(0, 1)], [1]), ([(0, 1)], [])]))))))))
  | 1 => .go [13] (.cut 3 21 (.go [15] (.go [17] (.go [10135] (.go [12] (.go [14, 1453] (.go [16] (.done [1] [([(0, 1)], [])]))))))) (.go [101] (.go [12] (.go [14] (.go [15, 1532] (.go [17] (.go [16, 1645, 164235] (.done [1] [([(1, 1)], []), ([(0, 1)], []), ([(5, 1)], [])]))))))))
  | _ => .done [] []

/-- The same for ladders in which these are the first three gaps. -/
def fanAboveBothTreeWhole : ℕ → FanAboveFourTree
  | 0 => .go [12] (.cut 2 15 (.split [1, 0, 0, 0, 0, 0, -1] (-4) (.go [14] (.go [1102] (.go [13, 1320] (.go [15, 1542, 154201] (.go [17] (.go [16, 1645, 164235, 16420135] (.done [1] [([(1, 1)], []), ([(0, 1)], []), ([(2, 1)], []), ([(3, 1)], []), ([(2, 1)], [1]), ([(0, 1)], [2])]))))))) (.go [14] (.go [132] (.go [11, 1102] (.go [153, 15420, 15423, 15320] (.go [17] (.go [16, 1645, 164235, 16420135] (.done [1] [([(1, 1)], []), ([(0, 1)], [1]), ([(2, 1)], []), ([(3, 1)], [1]), ([(0, 1)], []), ([(1, 1)], [3])])))))))) (.go [110] (.go [13, 1320] (.go [15] (.go [17] (.split [0, 0, 0, -2, 0, 2, 0, 0, -1] 64 (.go [145, 14235, 1420135] (.go [16] (.done [1] [([(0, 1)], []), ([(1, 1)], [1]), ([(1, 1)], []), ([(0, 2)], [1])]))) (.go [16] (.go [14] (.done [16] [([(0, 2)], [1])])))))))))
  | 1 => .go [13] (.split [0, -1, 0, 2, 0, 0, 0, 0, 0, 1] 42 (.go [15] (.go [17] (.go [10135] (.go [12, 1231] (.go [14, 1453, 145310] (.go [16, 16753102] (.done [1] [([(0, 1)], []), ([(0, 1)], [1])]))))))) (.go [101] (.go [12, 1231] (.go [14] (.go [15, 1532, 153102] (.go [17] (.go [16, 1645, 164235, 16420135] (.done [1] [([(0, 1)], [1]), ([(1, 1), (11, 1)], [3]), ([(1, 1)], [1]), ([(6, 1)], [])]))))))))
  | _ => .done [] []

/-- `s` before the last three gaps (`false`) or four gaps (`true`), `t` is node `6` or `8`. -/
def fanAboveBothTreeLow : Bool → FanAboveFourTree
  | false => .go [13] (.split [0, 0, 0, 20, 0, 0, -1] 418 (.go [15] (.go [17] (.go [10135] (.go [12] (.go [14, 1453] (.go [16, 1675, 167532] (.done [1] [([(0, 1)], []), ([(0, 10)], [1])]))))))) (.go [101] (.go [12] (.go [14] (.go [15, 1532] (.go [17] (.go [16, 1645, 164235] (.done [1] [([(1, 6)], [1]), ([(3, 1)], []), ([(2, 6)], [1])]))))))))
  | true => .go [13] (.split [0, 0, 0, 20, 0, 0, 0, 0, -1] 418 (.go [15] (.split [0, 0, 0, -6, 0, 20, 0, 0, 0, -5] 640 (.go [17] (.go [19] (.go [101357] (.go [12] (.go [14, 1453] (.go [16, 1675] (.go [18, 1897, 189754] (.done [1] [([(0, 1)], []), ([(0, 10)], [0, 1])])))))))) (.go [1013] (.go [12] (.go [14, 1453] (.cut 4 30 (.go [16] (.go [17, 1754] (.go [19] (.go [18, 1867, 186457, 18642357] (.done [1] [([(1, 6)], [0, 1]), ([(0, 5), (4, 3)], [0, 1]), ([(3, 1), (7, 5)], [0, 1]), ([(6, 1)], [])]))))) (.go [15] (.go [17] (.go [19] (.go [167, 16457] (.go [18, 1897, 189754] (.done [1] [([(0, 12)], [0, 1])])))))))))))) (.go [101] (.go [12] (.go [14] (.cut 4 30 (.go [16] (.go [154, 15324] (.go [17] (.go [19] (.go [18, 1867, 186457, 18642357] (.done [1] [([(2, 6)], [1]), ([(4, 12)], [1]), ([(2, 2), (7, 2)], [1]), ([(5, 12)], [1])])))))) (.go [15, 1532] (.go [17] (.go [19] (.go [167, 16457] (.go [18, 1897, 189754] (.done [1] [([(9, 4)], [1]), ([(6, 1)], [])])))))))))))

/-- `t` before the last three gaps, `s` is node `6`. -/
def fanAboveBothTreeBack : Bool → FanAboveFourTree
  | false => .split [0, 0, 0, 0, 2, 0, 0, 0, -1] 36 (.go [14] (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.go [17, 1764, 176423] (.done [1135, 113246, 113245, 113546] [([(0, 1)], []), ([(0, 2)], [1])])))))))) (.go [17] (.go [15] (.go [13] (.go [11] (.go [10] (.go [12] (.go [14, 1453] (.done [102, 10235] [([(0, 1)], [1]), ([(0, 1)], [])]))))))))
  | true => .split [0, 0, 0, 0, 2, 0, 0, 0, -1] 36 (.go [14] (.go [12] (.go [10] (.go [11] (.go [13] (.go [15, 1542] (.go [17, 1764, 176423] (.done [1135, 113246, 113245, 113546] [([(0, 1)], []), ([(0, 2)], [1])])))))))) (.go [17] (.go [15] (.go [13] (.go [12] (.go [14, 1453] (.done [1102, 110235] [([(0, 1)], [1]), ([(0, 1)], [])]))))))

/-- Both ends in the window or behind it: node `v` and the last node on the side `e`. -/
def fanAboveBothOut (N : ℕ) (whole : Bool) (v : ℕ) : FanAboveBothJob := ⟨N, whole, v, 2 * N, v, fun r => Nat.beq r (2 * N), false, fun _ => 0⟩

/-- The same backwards. -/
def fanAboveBothIn (N : ℕ) (whole : Bool) (v : ℕ) : FanAboveBothJob := ⟨N, whole, 2 * N, v, 2 * N, fun r => Nat.beq r v, false, fun _ => 0⟩

/-- `s` before the window; the robot climbs to node `1`. -/
def fanAboveBothLow (N : ℕ) : FanAboveBothJob := ⟨N, false, 99, 2 * N, 1, fun r => Nat.beq r (2 * N), true, fun _ => 1⟩

/-- `t` before the window; the last leg starts from node `0` or `1`. -/
def fanAboveBothBack (N : ℕ) : FanAboveBothJob := ⟨N, false, 2 * N, 99, 2 * N, fun r => Nat.ble r 1, true, fun r => 2 - r⟩

/-! Each of these theorems is one run of the test in the kernel. -/

theorem fanAboveBoth_good_same : ∀ g : Bool, fanAboveBothGood (fanAboveBothOut 1 false 2) g (fanAboveBothTreeSame g) = true := by decide +kernel

theorem fanAboveBoth_good_oneOut : ∀ (g : Bool) (v : Fin 2), fanAboveBothGood (fanAboveBothOut 1 true v) g (fanAboveBothTreeOneOut g v) = true := by decide +kernel

theorem fanAboveBoth_good_oneIn : ∀ (g : Bool) (v : Fin 2), fanAboveBothGood (fanAboveBothIn 1 true v) g (fanAboveBothTreeOneIn g v) = true := by decide +kernel

theorem fanAboveBoth_good_twoOut : ∀ (g : Bool) (v : Fin 4), fanAboveBothGood (fanAboveBothOut 2 true v) g (fanAboveBothTreeTwoOut g v) = true := by decide +kernel

theorem fanAboveBoth_good_twoIn : ∀ (g : Bool) (v : Fin 4), fanAboveBothGood (fanAboveBothIn 2 true v) g (fanAboveBothTreeTwoIn g v) = true := by decide +kernel

theorem fanAboveBoth_good_threeOut : ∀ (g : Bool) (v : Fin 4), fanAboveBothGood (fanAboveBothOut 3 false (v + 2)) g (fanAboveBothTreeThreeOut g (v + 2)) = true := by decide +kernel

theorem fanAboveBoth_good_threeIn : ∀ (g : Bool) (v : Fin 4), fanAboveBothGood (fanAboveBothIn 3 false (v + 2)) g (fanAboveBothTreeThreeIn g (v + 2)) = true := by decide +kernel

theorem fanAboveBoth_good_threeFar : ∀ v : Fin 2, fanAboveBothGood (fanAboveBothOut 3 false v) true (fanAboveBothTreeThreeFar v) = true := by decide +kernel

theorem fanAboveBoth_good_whole : ∀ v : Fin 2, fanAboveBothGood (fanAboveBothOut 3 true v) true (fanAboveBothTreeWhole v) = true := by decide +kernel

theorem fanAboveBoth_good_low : fanAboveBothGood (fanAboveBothLow 3) false (fanAboveBothTreeLow false) = true := by decide +kernel

theorem fanAboveBoth_good_lowFour : fanAboveBothGood (fanAboveBothLow 4) true (fanAboveBothTreeLow true) = true := by decide +kernel

theorem fanAboveBoth_good_back : ∀ g : Bool, fanAboveBothGood (fanAboveBothBack 3) g (fanAboveBothTreeBack g) = true := by decide +kernel

end Trees

/-! ## The price outside the window, in whole numbers -/

/-- What is known about the passages of one gap: `α`, `β` of the robot and `p`, `q` of the tour on the two sides, `n` of the tour on the rung behind it; `z`: the tour is joined behind that rung. -/
def fanAboveBothGate (z : Bool) (α β p q n : ℕ) : Bool :=
  decide ((p + α) % 2 = (q + β) % 2) && (decide (p ≠ 0) || decide (q ≠ 0)) && ((decide (p ≠ 0) && decide (q ≠ 0)) || decide (n ≠ 0) || z)

/-- The tour is joined behind the gap. -/
def fanAboveBothBehind (z : Bool) (p q n : ℕ) : Bool := decide (p ≠ 0) && (decide (q ≠ 0) && (decide (n ≠ 0) || z))

/-- What the robot pays in one gap above `1999/1000` times the tour, at most. -/
def fanAboveBothMost (b₁ b₂ b₃ : ℕ × ℕ) (α β p q n : ℕ) : ℤ := fanAboveFourTop b₁ (1000 * α - 1999 * p) + fanAboveFourTop b₂ (1000 * β - 1999 * q) + fanAboveFourTop b₃ (-1999 * n)

/-- Rung `0`. -/
theorem fanAboveBoth_first_num : ∀ (κ z : Bool) (o n : Fin 3), (o.1 ≠ 0 ∧ (κ = true → o.1 = 1) ∧ (n.1 ≠ 0 ∨ z = true)) → fanAboveFourTop (8, 25) (1000 * o.1 - 1999 * n.1) ≤ 2 * fanAboveBothReserve κ ((n.1 + o.1) % 2) z := by decide +kernel

/-- **The reserves before the window go from gap to gap.** -/
theorem fanAboveBoth_front_num : ∀ (κ z : Bool) (α β p q n : Fin 3), (α.1 = 1 ∨ α.1 = 2) → (β.1 = 1 ∨ β.1 = 2) → (κ = true → α.1 = 1 ∧ β.1 = 1) → fanAboveBothGate z α β p q n = true →
    fanAboveBothMost (0, 25) (0, 25) (16, 50) α β p q n + 2 * fanAboveBothReserve κ ((p.1 + α.1) % 2) (fanAboveBothBehind z p q n) ≤ 4 * fanAboveBothReserve κ ((p.1 + α.1 + n.1) % 2) z := by decide +kernel

/-- **The reserves of the light tail go from gap to gap**, towards column `0`. -/
theorem fanAboveBoth_tail_num : ∀ (z : Bool) (α β p q n : Fin 3), (α.1 = 1 ∨ α.1 = 2) → (β.1 = 1 ∨ β.1 = 2) → fanAboveBothGate z α β p q n = true →
    fanAboveBothMost (0, 75) (0, 75) (64, 200) α β p q n + 16 * fanAboveBothTail ((p.1 + α.1 + n.1) % 2) z ≤ 8 * fanAboveBothTail ((p.1 + α.1) % 2) (fanAboveBothBehind z p q n) := by decide +kernel

/-- **The fixed walk in the last heavy gap**: once along each side, or twice. -/
theorem fanAboveBoth_heavy_num : ∀ (κ z : Bool) (p q n : Fin 3), fanAboveBothGate z (if κ then 1 else 2) (if κ then 1 else 2) p q n = true →
    fanAboveBothMost (24, 100) (0, 100) (64, 200) (if κ then 1 else 2) (if κ then 1 else 2) p q n + 8 * fanAboveBothReserve κ ((p.1 + (if κ then 1 else 2)) % 2) (fanAboveBothBehind z p q n) + 16 * fanAboveBothTail ((p.1 + (if κ then 1 else 2) + n.1) % 2) z ≤ 0 := by decide +kernel

/-- Rung `0`, if all gaps are light. -/
theorem fanAboveBoth_zero_num : ∀ (z : Bool) (o n d : Fin 3), d.1 < 2 → (o.1 ≠ 0 ∧ (n.1 + o.1 + d.1) % 2 = 0 ∧ (n.1 ≠ 0 ∨ z = true)) → fanAboveFourTop (8, 25) (1000 * o.1 - 1999 * n.1) + 2 * fanAboveBothTail d z ≤ 0 := by decide +kernel

section Ledger

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K h M x y : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {b b' σ : Bool} {m α : Bool → ℕ → ℕ} {n : ℕ → ℕ} {o : ℕ} {κ : Bool}

/-- One gap: from the numbers to the weights. -/
theorem fanAboveBoth_gap {v F T R : ℝ} {b₁ b₂ b₃ : ℕ × ℕ} {α β p q n p' q' n' : ℕ} (hp : p' ≤ p) (hq : q' ≤ q) (hn : n' ≤ n) (F0 : 0 ≤ F) (T0 : 0 ≤ T) (R0 : 0 ≤ R)
    (F1 : b₁.1 * v ≤ F) (F2 : F ≤ b₁.2 * v) (T1 : b₂.1 * v ≤ T) (T2 : T ≤ b₂.2 * v) (R1 : b₃.1 * v ≤ R) (R2 : R ≤ b₃.2 * v) :
    (1000 * α - 1999 * p) * F + (1000 * β - 1999 * q) * T - 1999 * n * R ≤ v * fanAboveBothMost b₁ b₂ b₃ α β p' q' n' := by
  have t1 := fanAboveFour_top F1 F2 (1000 * (α : ℤ) - 1999 * (p' : ℤ))
  have t2 := fanAboveFour_top T1 T2 (1000 * (β : ℤ) - 1999 * (q' : ℤ))
  have t3 := fanAboveFour_top R1 R2 (-1999 * (n' : ℤ))
  have m1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 hp) F0
  have m2 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 hq) T0
  have m3 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 hn) R0
  unfold fanAboveBothMost
  push_cast at t1 t2 t3 ⊢
  linarith

/-- Small numbers of passages are enough. -/
theorem fanAboveBoth_small {z : Bool} {α β p q n : ℕ} (par : (p + α) % 2 = (q + β) % 2) (used : ¬ (p = 0 ∧ q = 0)) (join : p = 0 ∨ q = 0 → n ≠ 0 ∨ z = true) :
    ∃ p' q' n' : Fin 3, p'.1 ≤ p ∧ q'.1 ≤ q ∧ n'.1 ≤ n ∧ p'.1 % 2 = p % 2 ∧ q'.1 % 2 = q % 2 ∧ n'.1 % 2 = n % 2 ∧ (p ≠ 0 ∧ q ≠ 0 ∧ (n ≠ 0 ∨ z = true) → fanAboveBothBehind z p' q' n' = true) ∧ fanAboveBothGate z α β p' q' n' = true := by
  obtain ⟨p', p1, p2, p3, p4⟩ := fanAboveRungs_small p
  obtain ⟨q', q1, q2, q3, q4⟩ := fanAboveRungs_small q
  obtain ⟨n', n1, n2, n3, n4⟩ := fanAboveRungs_small n
  refine ⟨⟨p', by omega⟩, ⟨q', by omega⟩, ⟨n', by omega⟩, p2, q2, n2, p3, q3, n3, fun h => ?_, ?_⟩
  · simp only [fanAboveBothBehind, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, ne_eq, p4, q4, n4]
    exact h
  · simp only [fanAboveBothGate, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, ne_eq, p4, q4, n4]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_cases h : p = 0 ∨ q = 0
    · exact (join h).elim (fun h => Or.inl (Or.inr h)) Or.inr
    · exact Or.inl (Or.inl (not_or.1 h))

/-- The passages before column `j` on the side `a`; `o` before column `0`. -/
def fanAboveBothPrev (o : ℕ) (α : Bool → ℕ → ℕ) (a : Bool) : ℕ → ℕ
  | 0 => o
  | j + 1 => α a j

/-- `1000` times what the robot pays before column `h`, less `1999` times what the tour pays there. -/
noncomputable def fanAboveBothExcess (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (o : ℕ) (α m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (h : ℕ) : ℝ :=
  1000 * (o * rungsRung c w 0 + ∑ j ∈ Finset.range h, (α false j * rungsSide c w false j + α true j * rungsSide c w true j)) -
    1999 * (n 0 * rungsRung c w 0 + ∑ j ∈ Finset.range h, (m false j * rungsSide c w false j + m true j * rungsSide c w true j + n (j + 1) * rungsRung c w (j + 1)))

/-- The same for the gaps `M, …, M + L - 1`. -/
noncomputable def fanAboveBothTailExcess (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (α m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (M L : ℕ) : ℝ :=
  1000 * ∑ i ∈ Finset.range L, (α false (M + i) * rungsSide c w false (M + i) + α true (M + i) * rungsSide c w true (M + i)) -
    1999 * ∑ i ∈ Finset.range L, (m false (M + i) * rungsSide c w false (M + i) + m true (M + i) * rungsSide c w true (M + i) + n (M + i + 1) * rungsRung c w (M + i + 1))

/-- **The weights** for `ϑ ≤ 25/8`: side links of gap `j` at most `25/8 · 2 ^ j`, rung `j` between `2 ^ j` and `25/8 · 2 ^ j`; from column `M` on the side links are at most `75/32 · 2 ^ j`, and in the gap before column `M` the one on the side `σ` is at least `3/4` of its size. -/
structure FanAboveBothWeights (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (σ : Bool) (M K : ℕ) : Prop where
  side0 : ∀ a, ∀ j < K, 0 ≤ rungsSide c w a j
  side1 : ∀ a, ∀ j < K, rungsSide c w a j ≤ 25 / 8 * 2 ^ j
  rung0 : ∀ j ≤ K, 2 ^ j ≤ rungsRung c w j
  rung1 : ∀ j ≤ K, rungsRung c w j ≤ 25 / 8 * 2 ^ j
  light : ∀ a, ∀ j < K, M ≤ j → rungsSide c w a j ≤ 75 / 32 * 2 ^ j
  heavy : ∀ j, j + 1 = M → 3 / 4 * 2 ^ j ≤ rungsSide c w σ j

omit [DecidableEq V] in
theorem fanAboveBoth_even (u : FanAboveLastUse K x y b b' m n) (a : Bool) {j : ℕ} (hj : j ≤ K) : (n j + fanAboveBothPrev 0 m a j + m a j + fanAboveRungsEnds b x b' y a j) % 2 = 0 := by
  unfold fanAboveRungsEnds
  cases j with
  | zero => have := u.first_even a; simp only [fanAboveBothPrev]; omega
  | succ j => have := u.even a j (by omega); simp only [fanAboveBothPrev]; omega

/-- The same for the fixed walk. -/
theorem fanAboveBoth_pass_even (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) (a : Bool) (j : ℕ) : (fanAboveBothPrev (fanAboveLastOver b b') (fanAboveLastPass b x b' y) a j + fanAboveLastPass b x b' y a j + fanAboveRungsEnds b x b' y a j) % 2 = 0 := by
  unfold fanAboveRungsEnds
  cases j with
  | zero => have := fanAboveLast_pass_first b x b' y a; simp only [fanAboveBothPrev]; omega
  | succ j => have := fanAboveLast_pass_even b x b' y a j; simp only [fanAboveBothPrev]; omega

omit [DecidableEq V] in
/-- **The gaps before column `h`.** -/
theorem fanAboveBoth_front (W : FanAboveBothWeights c w σ M K) (u : FanAboveLastUse K x y b b' m n) (hh : h ≤ K) (α2 : ∀ a j, α a j = 1 ∨ α a j = 2) (o2 : o = 1 ∨ o = 2) (once : κ = true → o = 1 ∧ ∀ a, ∀ j < h, α a j = 1)
    (par : ∀ a, ∀ j < h, (fanAboveBothPrev o α a j + α a j + fanAboveRungsEnds b x b' y a j) % 2 = 0) :
    (n h + fanAboveBothPrev 0 m false h + fanAboveBothPrev o α false h) % 2 = (n h + fanAboveBothPrev 0 m true h + fanAboveBothPrev o α true h) % 2 ∧
      ∀ z : Bool, (fanAboveLastJoined m n h → z = true) → fanAboveBothExcess c w o α m n h ≤ 2 ^ h / 4 * fanAboveBothReserve κ ((n h + fanAboveBothPrev 0 m false h + fanAboveBothPrev o α false h) % 2) z := by
  have go : ∀ j ≤ h, (n j + fanAboveBothPrev 0 m false j + fanAboveBothPrev o α false j) % 2 = (n j + fanAboveBothPrev 0 m true j + fanAboveBothPrev o α true j) % 2 ∧
      ∀ z : Bool, (fanAboveLastJoined m n j → z = true) → fanAboveBothExcess c w o α m n j ≤ 2 ^ j / 4 * fanAboveBothReserve κ ((n j + fanAboveBothPrev 0 m false j + fanAboveBothPrev o α false j) % 2) z := by
    intro j
    induction j with
    | zero =>
      refine fun _ => ⟨rfl, fun z hz => ?_⟩
      have r0 := W.rung0 0 (Nat.zero_le _)
      have r1 := W.rung1 0 (Nat.zero_le _)
      rw [pow_zero] at r0 r1
      obtain ⟨n', n1, n2, n3, n4⟩ := fanAboveRungs_small (n 0)
      have key := fanAboveBoth_first_num κ z ⟨o, by omega⟩ ⟨n', by omega⟩ ⟨by simp only; omega, fun h => (once h).1, u.first.imp (fun h => by simpa only [ne_eq, n4] using h) hz⟩
      simp only at key
      rw [show (n' + o) % 2 = (n 0 + 0 + o) % 2 by omega] at key
      have top := fanAboveFour_top (b := (8, 25)) (u := 1 / 8) (y := rungsRung c w 0) (by push_cast; linarith) (by push_cast; linarith) (1000 * (o : ℤ) - 1999 * (n' : ℤ))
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
      have key := fanAboveBoth_front_num κ z ⟨α false j, by have := α2 false j; omega⟩ ⟨α true j, by have := α2 true j; omega⟩ p' q' n' (α2 _ _) (α2 _ _) (fun h => ⟨(once h).2 _ _ (by omega), (once h).2 _ _ (by omega)⟩) gt
      simp only at key
      have r0 := W.rung0 (j + 1) (by omega)
      have r1 := W.rung1 (j + 1) (by omega)
      rw [pow_succ] at r0 r1
      have pj : (0 : ℝ) < 2 ^ j := by positivity
      have s0 := fun a => W.side0 a j (by omega)
      have s1 := fun a => W.side1 a j (by omega)
      have gap := fanAboveBoth_gap (b₁ := (0, 25)) (b₂ := (0, 25)) (b₃ := (16, 50)) (v := 2 ^ j / 8) (α := α false j) (β := α true j) p1 q1 n1 (s0 false) (s0 true) (by linarith) (by simpa using s0 false) (by push_cast; linarith [s1 false]) (by simpa using s0 true) (by push_cast; linarith [s1 true]) (R := rungsRung c w (j + 1)) (by push_cast; linarith) (by push_cast; linarith)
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
/-- **The light tail**: from column `j` on, for the passages of the fixed walk. -/
theorem fanAboveBoth_tail (W : FanAboveBothWeights c w σ M K) (u : FanAboveLastUse K x y b b' m n) (hx : x ≤ K) (hy : y ≤ K) : ∀ (L j : ℕ), j + L = K → M ≤ j →
    (m false j + fanAboveLastPass b x b' y false j) % 2 = (m true j + fanAboveLastPass b x b' y true j) % 2 ∧
      ∃ z : Bool, (fanAboveLastJoined m n j → z = true) ∧ fanAboveBothTailExcess c w (fanAboveLastPass b x b' y) m n j L ≤ 2 ^ j / 4 * fanAboveBothTail ((m false j + fanAboveLastPass b x b' y false j) % 2) z
  | 0, j, hj, _ => by
    obtain rfl : j = K := by omega
    have e : ∀ a, fanAboveLastPass b x b' y a j = 2 := fun a => by simp [fanAboveLastPass, show ¬ j < x by omega, show ¬ j < y by omega]
    rw [e, e, u.last, u.last]
    refine ⟨rfl, false, fun z => absurd (u.last false) z.1, ?_⟩
    simp [fanAboveBothTailExcess, fanAboveBothTail]
  | L + 1, j, hj, hM => by
    obtain ⟨i1, z, i2, i3⟩ := fanAboveBoth_tail W u hx hy L (j + 1) (by omega) (by omega)
    have e := fun a => u.even a j (by omega)
    have f := fun a => fanAboveLast_pass_even b x b' y a j
    have e0 := e false; have e1 := e true; have f0 := f false; have f1 := f true
    have pr : (m false j + fanAboveLastPass b x b' y false j) % 2 = (m true j + fanAboveLastPass b x b' y true j) % 2 := by omega
    obtain ⟨p', q', n', p1, q1, n1, p2, q2, n2, be, gt⟩ := fanAboveBoth_small (z := z) pr (u.used j (by omega)) fun h => (u.joined j (by omega) h).imp id i2
    refine ⟨pr, fanAboveBothBehind z p' q' n', fun hZ => be ⟨hZ.1, hZ.2.1, (u.behind j hZ).imp id i2⟩, ?_⟩
    have a2 := fun a => fanAboveLast_pass b x b' y a j
    have key := fanAboveBoth_tail_num z ⟨fanAboveLastPass b x b' y false j, by have := a2 false; omega⟩ ⟨fanAboveLastPass b x b' y true j, by have := a2 true; omega⟩ p' q' n' (a2 _) (a2 _) gt
    simp only at key
    have r0 := W.rung0 (j + 1) (by omega)
    have r1 := W.rung1 (j + 1) (by omega)
    rw [pow_succ] at r0 r1
    have pj : (0 : ℝ) < 2 ^ j := by positivity
    have s0 := fun a => W.side0 a j (by omega)
    have s1 := fun a => W.light a j (by omega) hM
    have gap := fanAboveBoth_gap (b₁ := (0, 75)) (b₂ := (0, 75)) (b₃ := (64, 200)) (v := 2 ^ j / 32) (α := fanAboveLastPass b x b' y false j) (β := fanAboveLastPass b x b' y true j) p1 q1 n1 (s0 false) (s0 true) (by linarith) (by simpa using s0 false) (by push_cast; linarith [s1 false]) (by simpa using s0 true) (by push_cast; linarith [s1 true]) (R := rungsRung c w (j + 1)) (by push_cast; linarith) (by push_cast; linarith)
    rw [show (m false (j + 1) + fanAboveLastPass b x b' y false (j + 1)) % 2 = (p'.1 + fanAboveLastPass b x b' y false j + n'.1) % 2 by omega, pow_succ] at i3
    rw [show (m false j + fanAboveLastPass b x b' y false j) % 2 = (p'.1 + fanAboveLastPass b x b' y false j) % 2 by omega]
    have key := mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℝ)).2 key) (show (0 : ℝ) ≤ 2 ^ j / 32 by positivity)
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
    push_cast at key
    linarith

/-- The price and the tour in three parts. -/
theorem fanAboveBoth_split {L N : ℕ} (hK : h + N + L = K) (f : ℕ → ℝ) : ∑ j ∈ Finset.range K, f j = ∑ j ∈ Finset.range h, f j + ∑ i ∈ Finset.range N, f (h + i) + ∑ i ∈ Finset.range L, f (h + N + i) := by
  rw [← hK, Finset.sum_range_add, Finset.sum_range_add]

/-- **The fixed walk**: all gaps light, or both ends before the last heavy gap (`κ = false`), or both behind it on different sides (`κ = true`). -/
theorem fanAboveBoth_fixed (H : RungsLadder G B K c) (W : FanAboveBothWeights c w σ M K) (hM : M ≤ K) (hx : x ≤ K) (hy : y ≤ K) (κ : Bool) (h0 : κ = false → ∀ a, ∀ j, j + 1 = M → fanAboveLastPass b x b' y a j = 2) (h1 : κ = true → b ≠ b' ∧ M ≤ x ∧ M ≤ y)
    {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) : fanAboveLastPrice K c w b x b' y ≤ 1999 / 1000 * walkWeight w Q := by
  obtain ⟨m, n, u, hu⟩ := fanAboveLast_use H hx hy hQ
  obtain ⟨t1, z, t2, t3⟩ := fanAboveBoth_tail W u hx hy (K - M) M (by omega) le_rfl
  have o2 : fanAboveLastOver b b' = 1 ∨ fanAboveLastOver b b' = 2 := by unfold fanAboveLastOver; split_ifs <;> simp
  suffices h : fanAboveBothExcess c w (fanAboveLastOver b b') (fanAboveLastPass b x b' y) m n M + fanAboveBothTailExcess c w (fanAboveLastPass b x b' y) m n M (K - M) ≤ 0 by
    have sp := fun f => fanAboveBoth_split (K := K) (h := M) (N := 0) (L := K - M) (by omega) f
    rw [hu, fanAboveLastPrice, sp, sp]
    unfold fanAboveBothExcess fanAboveBothTailExcess at h
    simp only [Finset.sum_range_zero, Nat.add_zero] at h ⊢
    linarith
  cases M with
  | zero =>
    have r0 := W.rung0 0 (Nat.zero_le _)
    have r1 := W.rung1 0 (Nat.zero_le _)
    rw [pow_zero] at r0 r1
    obtain ⟨n', n1, n2, n3, n4⟩ := fanAboveRungs_small (n 0)
    have e := fanAboveBoth_even u false (Nat.zero_le K)
    have f := fanAboveBoth_pass_even b x b' y false 0
    simp only [fanAboveBothPrev] at e f
    have key := fanAboveBoth_zero_num z ⟨fanAboveLastOver b b', by omega⟩ ⟨n', by omega⟩ ⟨(m false 0 + fanAboveLastPass b x b' y false 0) % 2, by omega⟩ (by simp only; omega) ⟨by simp only; omega, by simp only; omega, u.first.imp (fun h => by simpa only [ne_eq, n4] using h) t2⟩
    simp only at key
    have top := fanAboveFour_top (b := (8, 25)) (u := 1 / 8) (y := rungsRung c w 0) (by push_cast; linarith) (by push_cast; linarith) (1000 * (fanAboveLastOver b b' : ℤ) - 1999 * (n' : ℤ))
    have key := (Int.cast_le (R := ℝ)).2 key
    have n2 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n2) (show 0 ≤ rungsRung c w 0 by linarith)
    rw [pow_zero] at t3
    simp only [fanAboveBothExcess, Finset.sum_range_zero]
    push_cast at top key
    linarith
  | succ h =>
    have pass : ∀ a, fanAboveLastPass b x b' y a h = if κ then 1 else 2 := fun a => by
      cases κ
      · exact h0 rfl a h rfl
      · obtain ⟨n1, n2, n3⟩ := h1 rfl
        unfold fanAboveLastPass
        cases a <;> cases b <;> cases b' <;> simp_all
    obtain ⟨f1, f2⟩ := fanAboveBoth_front (κ := κ) W u (h := h) (by omega) (fanAboveLast_pass b x b' y) o2 (fun hκ => by
      obtain ⟨n1, n2, n3⟩ := h1 hκ
      refine ⟨by simp [fanAboveLastOver, n1], fun a j hj => ?_⟩
      have g1 : j < x := by omega
      have g2 : j < y := by omega
      unfold fanAboveLastPass
      cases a <;> cases b <;> cases b' <;> simp_all) fun a j _ => fanAboveBoth_pass_even b x b' y a j
    have e := fun a => fanAboveBoth_even u a (show h ≤ K by omega)
    have f := fun a => fanAboveBoth_pass_even b x b' y a h
    have e' := fun a => u.even a h (by omega)
    have f' := fun a => fanAboveLast_pass_even b x b' y a h
    have r0 := W.rung0 (h + 1) (by omega)
    have r1 := W.rung1 (h + 1) (by omega)
    rw [pow_succ] at r0 r1
    have pj : (0 : ℝ) < 2 ^ h := by positivity
    have s0 := fun a => W.side0 a h (by omega)
    have s1 := fun a => W.side1 a h (by omega)
    have hv := W.heavy h rfl
    have both : ∀ {A₀ A₁ : ℕ}, A₀ = m false h ∧ A₁ = m true h ∨ A₀ = m true h ∧ A₁ = m false h → (m false h ≠ 0 ∧ m true h ≠ 0 ↔ A₀ ≠ 0 ∧ A₁ ≠ 0) := by
      rintro A₀ A₁ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [Iff.rfl, and_comm]
    have ps := pass σ
    have pn := pass (!σ)
    have eσ := e σ; have fσ := f σ; have en := e (!σ); have fn := f (!σ)
    have e'σ := e' σ; have f'σ := f' σ
    have fr : (n h + fanAboveBothPrev 0 m false h + fanAboveBothPrev (fanAboveLastOver b b') (fanAboveLastPass b x b' y) false h) % 2 = (n h + fanAboveBothPrev 0 m σ h + fanAboveBothPrev (fanAboveLastOver b b') (fanAboveLastPass b x b' y) σ h) % 2 := by cases σ; exacts [rfl, f1]
    have fr' : (n h + fanAboveBothPrev 0 m false h + fanAboveBothPrev (fanAboveLastOver b b') (fanAboveLastPass b x b' y) false h) % 2 = (n h + fanAboveBothPrev 0 m (!σ) h + fanAboveBothPrev (fanAboveLastOver b b') (fanAboveLastPass b x b' y) (!σ) h) % 2 := by cases σ; exacts [f1, rfl]
    have tl : (m false (h + 1) + fanAboveLastPass b x b' y false (h + 1)) % 2 = (m σ (h + 1) + fanAboveLastPass b x b' y σ (h + 1)) % 2 := by cases σ; exacts [rfl, t1]
    have sw : (m σ h = m false h ∧ m (!σ) h = m true h) ∨ (m σ h = m true h ∧ m (!σ) h = m false h) := by cases σ <;> simp
    obtain ⟨p', q', n', p1, q1, n1, p2, q2, n2, be, gt⟩ := fanAboveBoth_small (z := z) (α := if κ then 1 else 2) (β := if κ then 1 else 2) (p := m σ h) (q := m (!σ) h) (n := n (h + 1)) (by omega) (fun hh => u.used h (by omega) (by omega)) fun hh => (u.joined h (by omega) (by omega)).imp id t2
    have key := fanAboveBoth_heavy_num κ z p' q' n' gt
    have before := f2 (fanAboveBothBehind z p' q' n') fun hZ => be (by
      have := (both sw).1 ⟨hZ.1, hZ.2.1⟩
      exact ⟨this.1, this.2, (u.behind h hZ).imp id t2⟩)
    rw [show (n h + fanAboveBothPrev 0 m false h + fanAboveBothPrev (fanAboveLastOver b b') (fanAboveLastPass b x b' y) false h) % 2 = (p'.1 + (if κ then 1 else 2)) % 2 by omega] at before
    rw [show (m false (h + 1) + fanAboveLastPass b x b' y false (h + 1)) % 2 = (p'.1 + (if κ then 1 else 2) + n'.1) % 2 by omega, pow_succ] at t3
    have gap := fanAboveBoth_gap (b₁ := (24, 100)) (b₂ := (0, 100)) (b₃ := (64, 200)) (v := 2 ^ h / 32) (α := if κ then 1 else 2) (β := if κ then 1 else 2) p1 q1 n1 (s0 σ) (s0 (!σ)) (by linarith) (by push_cast; linarith) (by push_cast; linarith [s1 σ]) (by simpa using s0 (!σ)) (by push_cast; linarith [s1 (!σ)]) (R := rungsRung c w (h + 1)) (by push_cast; linarith) (by push_cast; linarith)
    have key := mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℝ)).2 key) (show (0 : ℝ) ≤ 2 ^ h / 32 by positivity)
    have ex : fanAboveBothExcess c w (fanAboveLastOver b b') (fanAboveLastPass b x b' y) m n (h + 1) = fanAboveBothExcess c w (fanAboveLastOver b b') (fanAboveLastPass b x b' y) m n h + ((1000 * (if κ then 1 else 2 : ℕ) - 1999 * m σ h) * rungsSide c w σ h + (1000 * (if κ then 1 else 2 : ℕ) - 1999 * m (!σ) h) * rungsSide c w (!σ) h - 1999 * n (h + 1) * rungsRung c w (h + 1)) := by
      unfold fanAboveBothExcess
      rw [Finset.sum_range_succ, Finset.sum_range_succ, pass, pass]
      cases σ <;> simp only [Bool.not_false, Bool.not_true] <;> ring
    rw [ex]
    push_cast at key gap ⊢
    linarith

end Ledger

/-! ## The test at a leaf is sound -/

section Leaf

variable {N s t d : ℕ} {x : ℕ → ℝ} {P Q R : ℕ → ℕ} {Z : ℕ → Prop} {bx : List (ℕ × ℕ)} {fs : List (List ℤ × ℕ)}

/-- **The passages of a tour in the window**, at most two of every link, as in `FanAboveFourPasses`; `d` is the parity of the passages of robot and tour on a side of the first gap of the tail.  An end in the tail is counted as if it were in the last column of the window. -/
structure FanAboveBothPasses (N s t d : ℕ) (P Q R : ℕ → ℕ) (Z : ℕ → Prop) : Prop where
  P2 : ∀ i < N, P i ≤ 2
  Q2 : ∀ i < N, Q i ≤ 2
  R2 : ∀ i < N, R i ≤ 2
  PN : P N = d
  QN : Q N = d
  d2 : d < 2
  evenP : ∀ i < N, (P i + (P (i + 1) + R i + fanAboveFourEnds s t (2 * i + 2))) % 2 = 0
  evenQ : ∀ i < N, (Q i + (Q (i + 1) + R i + fanAboveFourEnds s t (2 * i + 3))) % 2 = 0
  used : ∀ i < N, ¬ (P i = 0 ∧ Q i = 0)
  joined : ∀ i < N, P i = 0 ∨ Q i = 0 → R i ≠ 0 ∨ Z (i + 1)
  behind : ∀ i < N, Z i → P i ≠ 0 ∧ Q i ≠ 0 ∧ (R i ≠ 0 ∨ Z (i + 1))

/-- **The rows bound all tours.** -/
theorem fanAboveBoth_rows (u0 : 0 ≤ x (3 * N + 1)) (h : FanAboveBothPasses N s t d P Q R Z) {z₀ : Bool} (hz : Z N → z₀ = true) {YT : ℝ} (hT : YT ≤ x (3 * N + 1) * (2 ^ N * fanAboveBothTail d z₀)) (hb : ∀ l < 3 * N, (bx.getD l (0, 0)).1 * x (3 * N + 1) ≤ x l ∧ x l ≤ (bx.getD l (0, 0)).2 * x (3 * N + 1)) :
    ∀ k ≤ N, ∃ r ∈ fanAboveBothRows N s t bx fs k, r.a = P (N - k) % 2 ∧ r.b = Q (N - k) % 2 ∧ (Z (N - k) → r.z = true) ∧ FanAboveFourUp (x (3 * N + 1)) fs (fun f => f.2 * YT + fanAboveFourPart N x P Q R k f) (3 * k + 1) r.v := by
  intro k
  induction k with
  | zero =>
    intro _
    have d2 := h.d2
    refine ⟨_, List.mem_map.2 ⟨(d, z₀), ?_, rfl⟩, ?_, ?_, hz, ?_⟩
    · interval_cases d <;> cases z₀ <;> simp
    · rw [Nat.sub_zero, h.PN]; exact (Nat.mod_eq_of_lt d2).symm
    · rw [Nat.sub_zero, h.QN]; exact (Nat.mod_eq_of_lt d2).symm
    refine FanAboveFourUp.one (fun f => 1000 * f.1.getD (3 * N + 1) 0 + f.2 * 2 ^ N * fanAboveBothTail d z₀) u0 fun f _ => ?_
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
    have mem : s' ∈ (fanAboveBothRows (i + k + 1) s t bx fs k).flatMap (fanAboveFourMore ([0, 1, 2].map (fanAboveFourTab bx fs (2 * (i + k + 1) + i))) ([0, 1, 2].map (fanAboveFourTab bx fs (2 * i))) ([0, 1, 2].map (fanAboveFourTab bx fs (2 * i + 1))) (fanAboveFourEnds s t (2 * i + 2)) (fanAboveFourEnds s t (2 * i + 3))) := List.mem_flatMap.2 ⟨r, r1, s1⟩
    obtain ⟨y, y1, y2, y3, y4, y5⟩ := fanAboveFour_put s' mem
    refine ⟨y, by rw [fanAboveBothRows, e2]; exact y1, y2.symm.trans s2, y3.symm.trans s3, fun z => ?_, ?_⟩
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
theorem fanAboveBoth_leaf (hw : J.whole = false) (ok : fanAboveBothLeaf J r q bx fs = true) (u0 : 0 ≤ x (3 * J.N + 1)) (h : FanAboveBothPasses J.N J.s J.t d P Q R Z) {z₀ : Bool} (hz : Z J.N → z₀ = true) {YT Y : ℝ} (hT : YT ≤ x (3 * J.N + 1) * (2 ^ J.N * fanAboveBothTail d z₀))
    (hb : ∀ l < 3 * J.N, (bx.getD l (0, 0)).1 * x (3 * J.N + 1) ≤ x l ∧ x l ≤ (bx.getD l (0, 0)).2 * x (3 * J.N + 1))
    (hr : ∀ z : Bool, (Z 0 → z = true) → Y ≤ x (3 * J.N + 1) * fanAboveBothReserve (!J.low && Nat.beq q 1) ((P 0 + fanAboveBothKey J r q) % 2) z) :
    ∃ f ∈ fs, 0 < f.2 ∧ 1000 * (fanAboveFourEv J.N x f.1 - q * f.2 * x (3 * J.N)) - 1999 * f.2 * fanAboveFourTour J.N x P Q R + f.2 * YT + f.2 * Y ≤ 0 := by
  unfold fanAboveBothLeaf at ok
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at ok
  obtain ⟨o1, o2⟩ := ok
  obtain ⟨y, r1, r2, r3, r4, r5⟩ := fanAboveBoth_rows (fs := fs) u0 h hz hT hb J.N le_rfl
  rw [Nat.sub_self] at r2 r3 r4
  have o2 := o2 y r1
  rw [hw, ite_eq_right (by simp)] at o2
  have key := r5.plus (.one (T := fun f => f.2 * Y) (fun f => f.2 * fanAboveBothReserve (!J.low && Nat.beq q 1) ((y.a + fanAboveBothKey J r q) % 2) y.z) u0 fun f _ => ?_)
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
theorem fanAboveBoth_leaf_whole (hw : J.whole = true) (ok : fanAboveBothLeaf J r q bx fs = true) (u0 : 0 ≤ x (3 * J.N + 1)) (h : FanAboveBothPasses J.N J.s J.t d P Q R Z) {z₀ : Bool} (hz : Z J.N → z₀ = true) {YT : ℝ} (hT : YT ≤ x (3 * J.N + 1) * (2 ^ J.N * fanAboveBothTail d z₀))
    (hb : ∀ l ≤ 3 * J.N, (bx.getD l (0, 0)).1 * x (3 * J.N + 1) ≤ x l ∧ x l ≤ (bx.getD l (0, 0)).2 * x (3 * J.N + 1)) {n : ℕ} (hn : n ≤ 2) (par : (P 0 + n + fanAboveFourEnds J.s J.t 0) % 2 = 0) (first : n ≠ 0 ∨ Z 0) :
    ∃ f ∈ fs, 0 < f.2 ∧ 1000 * fanAboveFourEv J.N x f.1 - 1999 * f.2 * fanAboveFourTour J.N x P Q R + f.2 * YT - 1999 * f.2 * n * x (3 * J.N) ≤ 0 := by
  unfold fanAboveBothLeaf at ok
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at ok
  obtain ⟨o1, o2⟩ := ok
  obtain ⟨y, r1, r2, r3, r4, r5⟩ := fanAboveBoth_rows (fs := fs) u0 h hz hT (fun l hl => hb l hl.le) J.N le_rfl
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

/-! ## A tree is a plan -/

section Tree

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K h N : ℕ} {c : Bool → ℕ → V} {e : Bool} {q : V}

/-- **A tree that passes the test is a plan**, for any test `F` at the leaves.  `E` is what the robot has paid before, `E' r` the price of the last leg from node `r` to `q`; `hT` compares the price with the tours.  The ladder of the tree is a part `B'` of the nodes, the legs may leave it. -/
theorem fanAboveBoth_tree {whole : Bool} {B' : Finset V} {F : ℕ → List (ℕ × ℕ) → List (List ℤ × ℕ) → Bool} {Ok : (Sym2 V → ℝ) → Prop} {T E : (Sym2 V → ℝ) → ℝ} {E' : ℕ → (Sym2 V → ℝ) → ℝ} {D' : ℕ → Bool → ℕ → Prop} (H : RungsLadder G B' (h + N) c) (sub : ∀ v ∈ B', v ∈ B) (h0 : whole = true → h = 0) (last : ∀ r bx fs, F r bx fs = true → FanAboveThreeLeg G B c (fanAboveFourNode c e h r) q (E' r) (D' r))
    (hT : ∀ w, Ok w → ∀ r bx fs, F r bx fs = true → FanAboveFourIn N whole bx (fanAboveFourLinks c e h N w) → ∀ C, (∀ f ∈ fs, f.2 * C ≤ fanAboveFourEv N (fanAboveFourLinks c e h N w) f.1) → C + (E w + E' r w) ≤ T w) :
    ∀ (A : FanAboveFourTree) (v : ℕ) (vis : List ℕ) (low : Bool) (bx : List (ℕ × ℕ)) (W Cs : List (List ℤ)) (Kn : (Sym2 V → ℝ) → Prop) (S : Bool → ℕ → Prop) (C : (Sym2 V → ℝ) → ℝ), fanAboveBothCheck N whole F A v vis low bx W Cs = true → v < 2 * N + 2 → (∀ w, Kn w → Ok w) →
      (∀ r ∈ vis, S (fanAboveFourSide e r) (h + r / 2)) → (whole = false → low = true → ∀ a i, i ≤ h → S a i) → (∀ w, Kn w → FanAboveFourIn N whole bx (fanAboveFourLinks c e h N w)) → W ≠ [] → (∀ w, Kn w → ∀ f ∈ W, C w ≤ E w + fanAboveFourEv N (fanAboveFourLinks c e h N w) f) →
      (∀ w, Kn w → ∀ f ∈ Cs, 0 ≤ fanAboveFourEv N (fanAboveFourLinks c e h N w) f) → FanAboveThreeGo G B (h + N) c T q Kn S C (fanAboveFourNode c e h v) := by
  have unit : ∀ w, fanAboveFourLinks c e h N w (3 * N + 1) = 2 ^ h / 4 := fun w => by
    unfold fanAboveFourLinks; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  -- the cheapest way
  have pick : ∀ {qs : List (List ℕ)} {F : List ℤ} {v : ℕ} {vis : List ℕ} {Kn : (Sym2 V → ℝ) → Prop} {S : Bool → ℕ → Prop}, FanAboveThreeDet c Kn S → (∀ r ∈ vis, S (fanAboveFourSide e r) (h + r / 2)) → (!qs.isEmpty) = true → (∀ p ∈ qs, fanAboveFourKnown N whole vis (fanAboveFourWalk N v p) F = true) →
      ∃ p ∈ qs, ∀ w, Kn w → ∀ p' ∈ qs, fanAboveFourEv N (fanAboveFourLinks c e h N w) (fanAboveFourWalk N v p) ≤ fanAboveFourEv N (fanAboveFourLinks c e h N w) (fanAboveFourWalk N v p') := fun d hS hq hk =>
    fanAboveFour_cheapest (f := fun p w => fanAboveFourEv N (fanAboveFourLinks c e h N w) (fanAboveFourWalk N _ p)) (by rintro rfl; simp at hq) fun p hp => fanAboveFour_known h0 d hS (hk p hp)
  have grow : ∀ {W : List (List ℤ)} {qs : List (List ℕ)} {v : ℕ} {Kn : (Sym2 V → ℝ) → Prop} {C : (Sym2 V → ℝ) → ℝ} {p : List ℕ}, (∀ w, Kn w → ∀ f ∈ W, C w ≤ E w + fanAboveFourEv N (fanAboveFourLinks c e h N w) f) →
      (∀ w, Kn w → ∀ p' ∈ qs, fanAboveFourEv N (fanAboveFourLinks c e h N w) (fanAboveFourWalk N v p) ≤ fanAboveFourEv N (fanAboveFourLinks c e h N w) (fanAboveFourWalk N v p')) →
      ∀ w, Kn w → ∀ f ∈ W.flatMap fun f => qs.map fun p => fanAboveFourAdd f (fanAboveFourWalk N v p), C w + fanAboveFourEv N (fanAboveFourLinks c e h N w) (fanAboveFourWalk N v p) ≤ E w + fanAboveFourEv N (fanAboveFourLinks c e h N w) f := fun h1 h2 w hw f hf => by
    obtain ⟨g, hg, hf⟩ := List.mem_flatMap.1 hf
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hf
    rw [fanAboveFour_ev_add]
    linarith [h1 w hw g hg, h2 w hw p' hp']
  have ne : ∀ {W : List (List ℤ)} {qs : List (List ℕ)} {v : ℕ} {p : List ℕ}, W ≠ [] → p ∈ qs → (W.flatMap fun f => qs.map fun p => fanAboveFourAdd f (fanAboveFourWalk N v p)) ≠ [] := fun hW hp e => by
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hW
    have := List.flatMap_eq_nil_iff.1 e f hf
    rw [List.map_eq_nil_iff] at this
    rw [this] at hp
    exact absurd hp List.not_mem_nil
  have walk : ∀ (p : List ℕ) (u : ℕ), u < 2 * N + 2 → fanAboveFourWalkOk N u p = true → fanAboveFourWalkEnd u p < 2 * N + 2 ∧ ∃ D, FanAboveThreeLeg G B c (fanAboveFourNode c e h u) (fanAboveFourNode c e h (fanAboveFourWalkEnd u p)) (fun w => fanAboveFourEv N (fanAboveFourLinks c e h N w) (fanAboveFourWalk N u p)) D ∧
      (∀ r, r = u ∨ r ∈ p → D (fanAboveFourSide e r) (h + r / 2)) ∧ (0 < (fanAboveFourWalk N u p).getD (3 * N) 0 → ∀ a i, i ≤ h → D a i) := fun p u hu hp => by
    obtain ⟨l1, D, ⟨L, a1, a2⟩, l3⟩ := fanAboveFour_walk (e := e) H p u hu hp
    exact ⟨l1, D, ⟨L, fanAboveRungs_way sub a1, a2⟩, l3⟩
  intro A
  induction A with
  | cut l z L R ihL ihR =>
    intro v vis low bx W Cs Kn S C ok hv hK hS hlow hb hW hC hc
    rw [fanAboveBothCheck, Bool.and_eq_true, Bool.and_eq_true] at ok
    refine fanAboveThree_know fun d => ?_
    rcases (fanAboveFour_seen h0 d hS ok.1).split (z * (2 ^ h / 4)) with s | s
    · exact ihL v vis low _ W Cs Kn S C ok.2.1 hv hK hS hlow (fun w hw => (hb w hw).set fun hl => ⟨(hb w hw l hl).1, by rw [unit]; exact s w hw⟩) hW hC hc
    · exact ihR v vis low _ W Cs Kn S C ok.2.2 hv hK hS hlow (fun w hw => (hb w hw).set fun hl => ⟨by rw [unit]; exact s w hw, (hb w hw l hl).2⟩) hW hC hc
  | split f z L R ihL ihR =>
    intro v vis low bx W Cs Kn S C ok hv hK hS hlow hb hW hC hc
    rw [fanAboveBothCheck, Bool.and_eq_true, Bool.and_eq_true] at ok
    refine fanAboveThree_know fun d => ?_
    rcases (fanAboveFour_known h0 d hS ok.1).split (z * (2 ^ h / 4)) with s | s
    · refine ihL v vis low _ W _ Kn S C ok.2.1 hv hK hS hlow hb hW hC fun w hw g hg => ?_
      rcases List.mem_append.1 hg with hg | hg
      · exact hc w hw g hg
      · rw [List.mem_singleton.1 hg, fanAboveFour_ev_mul, fanAboveFour_ev_const, unit]
        have := s w hw
        rw [fanAboveFour_ev_nil] at this
        push_cast; linarith
    · refine ihR v vis low _ W _ Kn S C ok.2.2 hv hK hS hlow hb hW hC fun w hw g hg => ?_
      rcases List.mem_append.1 hg with hg | hg
      · exact hc w hw g hg
      · rw [List.mem_singleton.1 hg, fanAboveFour_ev_const, unit]
        have := s w hw
        rw [fanAboveFour_ev_nil] at this
        linarith
  | go ps A ih =>
    intro v vis low bx W Cs Kn S C ok hv hK hS hlow hb hW hC hc
    rw [fanAboveBothCheck] at ok
    simp only [Bool.and_eq_true, List.all_eq_true] at ok
    obtain ⟨⟨o1, o2⟩, o3⟩ := ok
    refine fanAboveThree_know fun d => ?_
    obtain ⟨p, hp, le⟩ := pick d hS o1 fun p hp => (o2 p hp).2
    obtain ⟨⟨p1, p2⟩, p3⟩ := o2 p hp
    obtain ⟨l1, D, l2, l3, l4⟩ := walk p v hv p1
    have p2 := Nat.eq_of_beq_eq_true p2
    rw [p2] at l1 l2
    refine fanAboveThree_go l2 fun Kn' s => ih _ _ _ bx _ Cs Kn' _ _ o3 l1 (fun w hw => hK w (s w hw)) (fun r hr => ?_) (fun w0 hl a i hi => ?_) (fun w hw => hb w (s w hw)) (ne hW hp) (grow (fun w hw => hC w (s w hw)) fun w hw => le w (s w hw)) (fun w hw => hc w (s w hw))
    · rcases List.mem_append.1 hr with hr | hr
      · refine Or.inr ?_
        split_ifs at hr with one
        · obtain ⟨q, hq⟩ := List.length_eq_one_iff.1 one
          rw [hq] at hr hp
          obtain rfl := List.mem_singleton.1 hp
          exact l3 r (Or.inr hr)
        · obtain rfl := List.mem_singleton.1 hr
          have mem : ∀ (p : List ℕ) (u : ℕ), fanAboveFourWalkEnd u p = u ∨ fanAboveFourWalkEnd u p ∈ p := fun p => by
            induction p with
            | nil => exact fun u => Or.inl rfl
            | cons a p ih => exact fun u => Or.inr ((ih a).elim (fun e => by rw [fanAboveFourWalkEnd, e]; exact List.mem_cons_self) fun e => List.mem_cons_of_mem _ e)
          rw [← p2]
          exact l3 _ (mem p v)
      · exact Or.inl (hS r hr)
    · rw [Bool.or_eq_true, decide_eq_true_iff] at hl
      rcases hl with hl | hl
      · exact Or.inl (hlow w0 hl a i hi)
      · refine Or.inr (l4 ?_ a i hi)
        have := List.all_eq_true.1 p3 (3 * N) (List.mem_range.2 (by omega))
        rw [Bool.or_eq_true, decide_eq_true_iff] at this
        rw [this.resolve_right (fanAboveFour_unseen (by simpa using w0))]
        exact hl
  | done ps cs =>
    intro v vis low bx W Cs Kn S C ok hv hK hS hlow hb hW hC hc
    rw [fanAboveBothCheck] at ok
    simp only [Bool.and_eq_true, List.all_eq_true] at ok
    obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := ok
    refine fanAboveThree_know fun d => ?_
    obtain ⟨p, hp, le⟩ := pick d hS o1 fun p hp => (o2 p hp).1.2
    obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := o2 p hp
    obtain ⟨l1, D, l2, l3, l4⟩ := walk p v hv p1
    rw [Nat.eq_of_beq_eq_true p2] at l2
    refine fanAboveThree_done (l2.glue (last _ _ _ o4)) (fun a j hj => ?_) fun w hw => ?_
    · by_cases hj' : h ≤ j
      · have key : ∀ r, r < 2 * N + 2 → S (fanAboveFourSide e r) (h + r / 2) ∨ D (fanAboveFourSide e r) (h + r / 2) := fun r hr => by
          have := p4 r (List.mem_range.2 hr)
          rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at this
          exact this.imp (hS r) fun m => l3 r (Or.inr m)
        rw [← or_assoc]
        left
        rcases Bool.eq_or_eq_not a e with rfl | rfl
        · have := key (2 * (j - h)) (by omega)
          rwa [show fanAboveFourSide a (2 * (j - h)) = a by unfold fanAboveFourSide; rw [ite_eq_left (by omega)], show h + 2 * (j - h) / 2 = j by omega] at this
        · have := key (2 * (j - h) + 1) (by omega)
          rwa [show fanAboveFourSide e (2 * (j - h) + 1) = !e by unfold fanAboveFourSide; rw [ite_eq_right (by omega)], show h + (2 * (j - h) + 1) / 2 = j by omega] at this
      · have w0 : ¬ whole = true := fun w0 => hj' (by rw [h0 w0]; exact Nat.zero_le _)
        rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_iff] at o3
        rcases o3 with (o3 | o3) | o3
        · exact absurd o3 w0
        · exact Or.inl (hlow (by simpa using w0) o3 a j (by omega))
        · refine Or.inr (Or.inl (l4 ?_ a j (by omega)))
          have := List.all_eq_true.1 p3 (3 * N) (List.mem_range.2 (by omega))
          rw [Bool.or_eq_true, decide_eq_true_iff] at this
          rw [this.resolve_right (fanAboveFour_unseen (by simpa using w0))]
          exact o3
    · have key := hT w (hK w hw) _ bx _ o4 (hb w hw) (C w + fanAboveFourEv N (fanAboveFourLinks c e h N w) (fanAboveFourWalk N v p) - E w) fun f hf => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
        exact fanAboveFour_form (ne hW hp) (fun f hf => by linarith [grow hC le w hw f hf]) (hc w hw) a
      linarith


end Tree

/-! ## The price of a plan against a tour -/

section Price

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K h L x y o r q : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {e b b' σ : Bool} {J : FanAboveBothJob} {α : Bool → ℕ → ℕ}

/-- **Where the ends lie**: `J` describes the tours from `(b, x)` to `(b', y)`, seen from column `h`; an end behind the window counts as an end in its last column. -/
structure FanAboveBothPlace (J : FanAboveBothJob) (h : ℕ) (e b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) : Prop where
  pos : 0 < J.N
  zero : J.whole = true → h = 0
  ends : ∀ v < 2 * J.N, J.whole = true ∨ 2 ≤ v → fanAboveRungsEnds b x b' y (fanAboveFourSide e v) (h + v / 2) = fanAboveFourEnds J.s J.t v
  top : (fanAboveRungsEnds b x b' y e (h + J.N) + fanAboveLastPass b x b' y e (h + J.N)) % 2 = fanAboveFourEnds J.s J.t (2 * J.N) % 2 ∧ (fanAboveRungsEnds b x b' y (!e) (h + J.N) + fanAboveLastPass b x b' y (!e) (h + J.N)) % 2 = fanAboveFourEnds J.s J.t (2 * J.N + 1) % 2

/-- **What the robot does before column `h`**: `α a j` passages of the side link `a` of gap `j` and `o` of rung `0`, for a last leg from node `r` after `q` ways around column `0`. -/
structure FanAboveBothBefore (J : FanAboveBothJob) (h : ℕ) (e b : Bool) (x : ℕ) (b' : Bool) (y r q : ℕ) (o : ℕ) (α : Bool → ℕ → ℕ) : Prop where
  sides : ∀ a j, α a j = 1 ∨ α a j = 2
  first : o = 1 ∨ o = 2
  once : (!J.low && Nat.beq q 1) = true → o = 1 ∧ ∀ a, ∀ j < h, α a j = 1
  even : ∀ a, ∀ j < h, (fanAboveBothPrev o α a j + α a j + fanAboveRungsEnds b x b' y a j) % 2 = 0
  key : (fanAboveBothPrev o α e h + fanAboveRungsEnds b x b' y e h + fanAboveBothKey J r q) % 2 = 0

/-- What the robot pays before column `h`. -/
noncomputable def fanAboveBothFront (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (o : ℕ) (α : Bool → ℕ → ℕ) (h : ℕ) : ℝ := o * rungsRung c w 0 + ∑ j ∈ Finset.range h, (α false j * rungsSide c w false j + α true j * rungsSide c w true j)

/-- What it pays in the tail: as much as the fixed walk. -/
noncomputable def fanAboveBothBeyond (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (b : Bool) (x : ℕ) (b' : Bool) (y M L : ℕ) : ℝ := ∑ i ∈ Finset.range L, (fanAboveLastPass b x b' y false (M + i) * rungsSide c w false (M + i) + fanAboveLastPass b x b' y true (M + i) * rungsSide c w true (M + i))

/-- **The price against a tour.** -/
theorem fanAboveBoth_price (H : RungsLadder G B K c) (hK : h + J.N + L = K) (W : FanAboveBothWeights c w σ (h + J.N) K) (hx : x ≤ K) (hy : y ≤ K) (S : FanAboveBothPlace J h e b x b' y) {bx : List (ℕ × ℕ)} {fs : List (List ℤ × ℕ)} (ok : fanAboveBothLeaf J r q bx fs = true) (before : J.whole = false → FanAboveBothBefore J h e b x b' y r q o α)
    (hb : FanAboveFourIn J.N J.whole bx (fanAboveFourLinks c e h J.N w)) {C : ℝ} (hC : ∀ f ∈ fs, f.2 * C ≤ fanAboveFourEv J.N (fanAboveFourLinks c e h J.N w) f.1) {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) :
    C + (if J.whole then 0 else fanAboveBothFront c w o α h - q * fanAboveThreeAround c w h) + fanAboveBothBeyond c w b x b' y (h + J.N) L ≤ 1999 / 1000 * walkWeight w Q := by
  obtain ⟨m, n, u, hu⟩ := fanAboveLast_use H hx hy hQ
  obtain ⟨t1, z₀, t2, t3⟩ := fanAboveBoth_tail W u hx hy L (h + J.N) hK le_rfl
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
  have tail : fanAboveBothTailExcess c w (fanAboveLastPass b x b' y) m n (h + J.N) L ≤ fanAboveFourLinks c e h J.N w (3 * J.N + 1) * (2 ^ J.N * fanAboveBothTail d z₀) := by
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
    obtain ⟨p1, p2⟩ := fanAboveBoth_front (κ := !J.low && Nat.beq q 1) W u (h := h) (by omega) F.sides F.first F.once F.even
    obtain ⟨f, f1, f2, f4⟩ := fanAboveBoth_leaf (Y := fanAboveBothExcess c w o α m n h) hw ok u0 pass t2 tail (fun l hl => hb l (Or.inl hl)) fun z hz => by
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
    obtain ⟨f, f1, f2, f4⟩ := fanAboveBoth_leaf_whole hw ok u0 pass t2 tail (fun l hl => hb l (hl.lt_or_eq.imp id fun h => ⟨hw, h⟩)) (n := sm (n 0)) (s1 _) (by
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
theorem fanAboveBoth_box {N : ℕ} (hN : N ≤ 4) {whole : Bool} (h0 : whole = true → h = 0) (W : FanAboveBothWeights c w σ (h + N) K) (hK : h + N ≤ K) : FanAboveFourIn N whole (fanAboveBothBox N (σ == !e)) (fanAboveFourLinks c e h N w) := by
  have unit : fanAboveFourLinks c e h N w (3 * N + 1) = 2 ^ h / 4 := by
    unfold fanAboveFourLinks; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have p : (0 : ℝ) < 2 ^ h := by positivity
  have cap : ∀ i, 25 / 2 * 2 ^ i ≤ (fanAboveBothCap i : ℝ) := fun i => by
    unfold fanAboveBothCap
    cases i with
    | zero => norm_num
    | succ i => simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; push_cast; rw [pow_succ]; linarith
  have side : ∀ i < N, ∀ a, ((if i + 1 = N ∧ σ = a then 3 * 2 ^ i else 0 : ℕ) : ℝ) * (2 ^ h / 4) ≤ rungsSide c w a (h + i) ∧ rungsSide c w a (h + i) ≤ (fanAboveBothCap i : ℝ) * (2 ^ h / 4) := fun i hi a => by
    have a1 := W.side0 a (h + i) (by omega)
    have a2 := W.side1 a (h + i) (by omega)
    rw [pow_add] at a2
    refine ⟨?_, by have := mul_le_mul_of_nonneg_right (cap i) (show (0 : ℝ) ≤ 2 ^ h / 4 by positivity); linarith⟩
    split_ifs with q
    · obtain ⟨q1, rfl⟩ := q
      have a3 := W.heavy (h + i) (by omega)
      rw [pow_add] at a3
      push_cast; linarith
    · simpa using a1
  have rung : ∀ i < N, ((4 * 2 ^ (i + 1) : ℕ) : ℝ) * (2 ^ h / 4) ≤ rungsRung c w (h + (i + 1)) ∧ rungsRung c w (h + (i + 1)) ≤ ((25 * 2 ^ i : ℕ) : ℝ) * (2 ^ h / 4) := fun i hi => by
    have a1 := W.rung0 (h + (i + 1)) (by omega)
    have a2 := W.rung1 (h + (i + 1)) (by omega)
    rw [pow_add] at a1 a2
    push_cast
    rw [pow_succ] at a1 a2 ⊢
    exact ⟨by linarith, by linarith⟩
  intro l hl
  rw [unit]
  have key : ∀ (g : Bool) l, l < 3 * N ∨ l = 3 * N → (fanAboveBothBox N g).getD l (0, 0) = if l < 2 * N then (if l / 2 + 1 = N ∧ g = decide (l % 2 = 1) then 3 * 2 ^ (l / 2) else 0, fanAboveBothCap (l / 2)) else if l < 3 * N then (4 * 2 ^ (l - 2 * N + 1), 25 * 2 ^ (l - 2 * N)) else (4, 13) := fun g l hl => by
    unfold fanAboveBothBox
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

/-! ## The light tail as a part of the plan -/

section Tail

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K M L u v y : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {e : Bool} {p q s t r : V} {Kn Ok : (Sym2 V → ℝ) → Prop} {U U₁ : V → Prop} {C C₁ E₁ E₂ T : (Sym2 V → ℝ) → ℝ} {D₁ D₂ : Bool → ℕ → Prop}

/-- **A plan, then a fixed walk.** -/
theorem fanAboveBoth_then (P : FanAboveEndPlan G B Kn p q U₁ C₁) {l : List V} (hl : LooksWay G B q r l) (hU : ∀ v, U v → U₁ v ∨ v ∈ l) (hC : ∀ w, Kn w → C₁ w + walkWeight w l ≤ C w) : FanAboveEndPlan G B Kn p r U C := by
  obtain ⟨W, w1, w2⟩ := P
  have pre : ∀ w, W w <+: (W w).dropLast ++ l := fun w => by
    obtain ⟨A, T', h1, -, h3⟩ := looks_glue (w2 w).1.last hl.head
    rw [h3]; nth_rw 1 [h1]; exact ⟨T', by simp⟩
  refine ⟨fun w => (W w).dropLast ++ l, fun w w' => ?_, fun w => ⟨(w2 w).1.glue hl, fun v hv => (looks_glue_mem (w2 w).1.last hl.head v).2 ((hU v hv).imp ((w2 w).2.1 v) id), fun hw => ?_⟩⟩
  · rcases w1 w w' with h | ⟨a, E, a1, a2, a3⟩
    · left; simp only [h]
    · exact Or.inr ⟨a, E, a1.trans (pre w), a2.trans (pre w'), a3⟩
  · rw [looks_glue_weight w (w2 w).1.last hl.head]
    linarith [(w2 w).2.2 hw, hC w hw]

/-- **A plan for the columns up to `M` becomes a plan for the whole ladder**: the first and the last leg go through the tail on the side `e`, and the other side of the tail is a detour at its first node. -/
theorem fanAboveBoth_around (H : RungsLadder G B K c) (hM : M ≤ K) (l₁ : FanAboveThreeLeg G B c s p E₁ D₁) (l₂ : FanAboveThreeLeg G B c q t E₂ D₂) (P : FanAboveEndPlan G B Ok p q (fun v => ∃ a, ∃ j ≤ M, c a j = v) C) (cover : ∀ j, M < j → j ≤ K → D₁ e j ∨ D₂ e j)
    (hC : ∀ w, Ok w → E₁ w + C w + E₂ w + 2 * ∑ j ∈ Finset.Ico M K, rungsSide c w (!e) j ≤ T w) : FanAboveEndPlan G B Ok s t (· ∈ B) T := by
  obtain ⟨A, a1, a2, a3⟩ := fanAbove_up H (!e) hM le_rfl
  obtain ⟨A', b1, b2, b3⟩ := longRungs_glue a1 (ladders_reverse a1)
  obtain ⟨L₁, c1, c2, c3⟩ := l₁
  obtain ⟨L₂, d1, d2, d3⟩ := l₂
  have P₁ := fanAboveEnd_insert (U := fun v => (∃ a, ∃ j ≤ M, c a j = v) ∨ v ∈ A') (C := fun w => C w + 2 * ∑ j ∈ Finset.Ico M K, rungsSide c w (!e) j) P (fanAboveEnd_fixed (Kn := Ok) (U := (· ∈ A')) (C := fun w => 2 * ∑ j ∈ Finset.Ico M K, rungsSide c w (!e) j) b1 (fun _ => id) fun w _ => by rw [b2, looks_reverse, a2]; linarith) ⟨_, M, le_rfl, rfl⟩ (fun _ => id) fun _ _ => le_rfl
  have P₂ := fanAboveBoth_then (U := fun v => ((∃ a, ∃ j ≤ M, c a j = v) ∨ v ∈ A') ∨ v ∈ L₂) (C := fun w => C w + 2 * ∑ j ∈ Finset.Ico M K, rungsSide c w (!e) j + E₂ w) P₁ d1 (fun _ => id) fun w _ => by rw [d2]
  refine fanAboveEnd_after c1 (fun ν => P₂.mono (fun w hw => hw.1) (fun _ => id) fun w hw => ?_) fun v hv => ?_
  · rw [c2]; linarith [hC w hw.1]
  · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    by_cases hj' : j ≤ M
    · exact Or.inr (Or.inl (Or.inl ⟨a, j, hj', rfl⟩))
    · rcases Bool.eq_or_eq_not a e with rfl | rfl
      · exact (cover j (by omega) hj).imp (c3 _ _) fun h => Or.inr (d3 _ _ h)
      · exact Or.inr (Or.inl (Or.inr ((b3 _).2 (Or.inl (a3 j (by omega) hj)))))

/-- From a node of the tail straight to its first column. -/
theorem fanAboveBoth_down (H : RungsLadder G B K c) (e : Bool) (hy : M ≤ y) (hy' : y ≤ K) : FanAboveThreeLeg G B c (c e y) (c e M) (fun w => ∑ j ∈ Finset.Ico M y, rungsSide c w e j) (fun _ _ => False) := by
  obtain ⟨A, a1, a2, -⟩ := fanAbove_up H e hy hy'
  exact ⟨A.reverse, ladders_reverse a1, fun w => by rw [looks_reverse, a2], fun _ _ h => h.elim⟩

/-- The same by way of the last column. -/
theorem fanAboveBoth_over (H : RungsLadder G B K c) (e : Bool) (hy : M ≤ y) (hy' : y ≤ K) : FanAboveThreeLeg G B c (c e y) (c e M) (fun w => ∑ j ∈ Finset.Ico y K, rungsSide c w e j + ∑ j ∈ Finset.Ico M K, rungsSide c w e j) (fun a j => a = e ∧ M ≤ j ∧ j ≤ K) := by
  obtain ⟨A, a1, a2, -⟩ := fanAbove_up H e hy' le_rfl
  obtain ⟨A', b1, b2, b3⟩ := fanAbove_up H e (hy.trans hy') le_rfl
  obtain ⟨A'', c1, c2, c3⟩ := longRungs_glue a1 (ladders_reverse b1)
  refine ⟨A'', c1, fun w => by rw [c2, looks_reverse, a2, b2], ?_⟩
  rintro a j ⟨rfl, h1, h2⟩
  exact (c3 _).2 (Or.inr (List.mem_reverse.2 (b3 j h1 h2)))

/-- The price of the tail: between the columns `u` and `v` the robot passes the side `e` once. -/
theorem fanAboveBoth_beyond {b b' : Bool} {x y : ℕ} (hK : M + L = K) (hu : M ≤ u) (huv : u ≤ v) (hv : v ≤ K) (e : Bool) (other : ∀ j, M ≤ j → fanAboveLastPass b x b' y (!e) j = 2) (own : ∀ j, M ≤ j → fanAboveLastPass b x b' y e j = if u ≤ j ∧ j < v then 1 else 2) :
    fanAboveBothBeyond c w b x b' y M L = ∑ j ∈ Finset.Ico M u, rungsSide c w e j + (∑ j ∈ Finset.Ico v K, rungsSide c w e j + ∑ j ∈ Finset.Ico M K, rungsSide c w e j) + 2 * ∑ j ∈ Finset.Ico M K, rungsSide c w (!e) j := by
  have e1 : fanAboveBothBeyond c w b x b' y M L = ∑ j ∈ Finset.Ico M K, (fanAboveLastPass b x b' y e j : ℝ) * rungsSide c w e j + ∑ j ∈ Finset.Ico M K, (fanAboveLastPass b x b' y (!e) j : ℝ) * rungsSide c w (!e) j := by
    rw [← Finset.sum_add_distrib, Finset.sum_Ico_eq_sum_range, show K - M = L by omega]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases e
    · rfl
    · exact add_comm _ _
  have e2 : ∑ j ∈ Finset.Ico M K, (fanAboveLastPass b x b' y (!e) j : ℝ) * rungsSide c w (!e) j = 2 * ∑ j ∈ Finset.Ico M K, rungsSide c w (!e) j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [other j (Finset.mem_Ico.1 hj).1]; norm_num
  have cut : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.Ico M K, f j = ∑ j ∈ Finset.Ico M u, f j + ∑ j ∈ Finset.Ico u v, f j + ∑ j ∈ Finset.Ico v K, f j := fun f => by
    rw [Finset.sum_Ico_consecutive _ hu huv, Finset.sum_Ico_consecutive _ (hu.trans huv) hv]
  have p1 : ∑ j ∈ Finset.Ico M u, (fanAboveLastPass b x b' y e j : ℝ) * rungsSide c w e j = 2 * ∑ j ∈ Finset.Ico M u, rungsSide c w e j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_Ico.1 hj
    rw [own j this.1, ite_eq_right (by omega)]; norm_num
  have p2 : ∑ j ∈ Finset.Ico u v, (fanAboveLastPass b x b' y e j : ℝ) * rungsSide c w e j = ∑ j ∈ Finset.Ico u v, rungsSide c w e j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_Ico.1 hj
    rw [own j (by omega), ite_eq_left (by omega)]; norm_num
  have p3 : ∑ j ∈ Finset.Ico v K, (fanAboveLastPass b x b' y e j : ℝ) * rungsSide c w e j = 2 * ∑ j ∈ Finset.Ico v K, rungsSide c w e j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_Ico.1 hj
    rw [own j (by omega), ite_eq_right (by omega)]; norm_num
  rw [e1, e2, cut fun j => (fanAboveLastPass b x b' y e j : ℝ) * rungsSide c w e j, p1, p2, p3, cut fun j => rungsSide c w e j]
  ring

end Tail

/-! ## From a tree to a plan -/

section Run

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K L N h x y v : ℕ} {c : Bool → ℕ → V} {σ e b b' : Bool} {J : FanAboveBothJob} {Ok : (Sym2 V → ℝ) → Prop} {T E₁ : (Sym2 V → ℝ) → ℝ} {E₂ : ℕ → (Sym2 V → ℝ) → ℝ} {D₁ : Bool → ℕ → Prop} {D₂ : ℕ → Bool → ℕ → Prop} {A : FanAboveFourTree}

/-- **A tree that passes the test gives a plan for the columns up to `h + N`**, with a price that leaves room for the tail. -/
theorem fanAboveBoth_run (H : RungsLadder G B K c) (hK : h + J.N + L = K) (W : ∀ w, Ok w → FanAboveBothWeights c w σ (h + J.N) K) (hN : J.N ≤ 4) (hs : J.start < 2 * J.N + 2) (hx : x ≤ K) (hy : y ≤ K) (S : FanAboveBothPlace J h e b x b' y)
    (ok : fanAboveBothGood J (σ == !e) A = true) {p q : V} (l₁ : FanAboveThreeLeg G B c p (fanAboveFourNode c e h J.start) E₁ D₁) (l₂ : ∀ r, J.goal r = true → FanAboveThreeLeg G B c (fanAboveFourNode c e h r) q (E₂ r) (D₂ r))
    (before : J.whole = false → ∀ r k, J.goal r = true → k = 1 ∨ (k = 2 ∧ J.low = false) → ∃ o α, FanAboveBothBefore J h e b x b' y r k o α ∧ ∀ w, E₁ w + E₂ r w + k * fanAboveThreeAround c w h = fanAboveBothFront c w o α h)
    (zero : J.whole = true → ∀ r, J.goal r = true → ∀ w, E₁ w + E₂ r w = 0) (hT : FanAboveThreeGoal G B Ok (c b x) (c b' y) T) :
    FanAboveEndPlan G B Ok p q (fun v => ∃ a, ∃ j ≤ h + J.N, c a j = v) (fun w => T w - fanAboveBothBeyond c w b x b' y (h + J.N) L) := by
  obtain ⟨B', H', sub⟩ := fanAboveRungs_cut H (show h + J.N ≤ K by omega)
  have l₁ : FanAboveThreeLeg G B c p (fanAboveFourNode c e h J.start) E₁ (fun a j => a = fanAboveFourSide e J.start ∧ j = h + J.start / 2) := by
    obtain ⟨L, a1, a2, -⟩ := l₁
    refine ⟨L, a1, a2, ?_⟩
    rintro a j ⟨rfl, rfl⟩
    exact List.mem_of_getLast? a1.last
  have goal : ∀ {r bx fs}, fanAboveBothTest J r bx fs = true → J.goal r = true := fun h => by
    unfold fanAboveBothTest at h
    rw [Bool.and_eq_true] at h
    exact h.1
  have go : FanAboveThreeGo G B (h + J.N) c (fun w => T w - fanAboveBothBeyond c w b x b' y (h + J.N) L) q Ok (fun _ _ => False) (fun _ => 0) p := by
    refine fanAboveThree_go l₁ fun Kn s => ?_
    refine fanAboveBoth_tree (E := E₁) (E' := E₂) (D' := D₂) H' sub S.zero (fun r bx fs h => l₂ r (goal h)) (fun w hw r bx fs o i C hC => ?_) A J.start [J.start] false _ [[]] [] Kn _ _ ok hs s (fun r hr => ?_) (fun _ h => by simp at h) (fun w hw => fanAboveBoth_box hN S.zero (W w (s w hw)) (by omega)) (by simp) (fun w _ f hf => ?_) (fun w _ f hf => by simp at hf)
    · suffices h : C + (E₁ w + E₂ r w) + fanAboveBothBeyond c w b x b' y (h + J.N) L ≤ T w by linarith
      refine hT w hw _ fun Q hQ => ?_
      have g := goal o
      unfold fanAboveBothTest at o
      rw [Bool.and_eq_true] at o
      cases hw' : J.whole
      · have o2 := o.2
        rw [hw', ite_eq_right (by simp), Bool.or_eq_true, Bool.and_eq_true] at o2
        obtain ⟨k, k1, k2⟩ : ∃ k, (k = 1 ∨ (k = 2 ∧ J.low = false)) ∧ fanAboveBothLeaf J r k bx fs = true := by
          rcases o2 with o2 | ⟨o2, o3⟩
          · exact ⟨1, Or.inl rfl, o2⟩
          · exact ⟨2, Or.inr ⟨rfl, by simpa using o2⟩, o3⟩
        obtain ⟨o, α, F, f1⟩ := before hw' r k g k1
        have key := fanAboveBoth_price H hK (W w hw) hx hy S k2 (fun _ => F) i hC hQ
        rw [hw', ite_eq_right (by simp), ← f1 w] at key
        linarith
      · have o2 := o.2
        rw [hw', ite_eq_left rfl] at o2
        have key := fanAboveBoth_price (o := 0) (α := fun _ _ => 0) H hK (W w hw) hx hy S o2 (fun h => by simp [hw'] at h) i hC hQ
        rw [hw', ite_eq_left rfl] at key
        rw [zero hw' r g]
        exact key
    · obtain rfl := List.mem_singleton.1 hr
      exact Or.inr ⟨rfl, rfl⟩
    · rw [List.mem_singleton.1 hf, fanAboveFour_ev_nil]; linarith
  exact (go fun _ _ h => h.elim).mono (fun _ => id) (fun v ⟨a, j, hj, e⟩ => ⟨a, j, hj, e, id⟩) fun w _ => by simp

omit [DecidableEq V] in
/-- The price of the once or twice repeated way around column `0`. -/
theorem fanAboveBoth_front_const (k : ℕ) (w : Sym2 V → ℝ) : fanAboveBothFront c w k (fun _ _ => k) h = k * fanAboveThreeAround c w h := by
  unfold fanAboveBothFront fanAboveThreeAround
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.range_eq_Ico]
  ring

/-- The ends are exchanged. -/
theorem fanAboveBoth_ends_comm (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) (a : Bool) (i : ℕ) : fanAboveRungsEnds b x b' y a i = fanAboveRungsEnds b' y b x a i := by unfold fanAboveRungsEnds; exact add_comm _ _

theorem fanAboveBoth_four_comm (s t v : ℕ) : fanAboveFourEnds s t v = fanAboveFourEnds t s v := by unfold fanAboveFourEnds; exact add_comm _ _

/-- One end behind the window, the other one is node `v` or lies before the window. -/
theorem fanAboveBoth_place (hN : 0 < N) (hv : v < 2 * N ∨ v = 99) (hN4 : N ≤ 4) (hx : x < h + N) (hy : h + N ≤ y) (hs : J.N = N) (st : (J.s = v ∧ J.t = 2 * N)) (h0 : J.whole = true → h = 0) (same : ∀ r < 2 * N, J.whole = true ∨ 2 ≤ r → ((fanAboveFourSide e r, h + r / 2) = (b, x) ↔ r = v)) :
    FanAboveBothPlace J h e b x e y := by
  refine ⟨by omega, h0, fun r hr h' => ?_, ?_⟩
  · rw [hs] at hr
    unfold fanAboveRungsEnds fanAboveFourEnds
    rw [st.1, st.2, ite_eq_right (show ¬ (fanAboveFourSide e r, h + r / 2) = (e, y) by simp only [Prod.mk.injEq]; omega), ite_eq_right (show ¬ r = 2 * N by omega)]
    simp only [same r hr h']
  · rw [hs]
    unfold fanAboveRungsEnds fanAboveFourEnds fanAboveLastPass
    rw [st.1, st.2]
    simp only [Prod.mk.injEq, show ¬ h + N = x by omega, show ¬ h + N < x by omega, show ¬ 2 * N = v by omega, show ¬ 2 * N + 1 = v by omega, and_false, ite_false]
    constructor
    · obtain h1 | h1 : h + N = y ∨ h + N < y := by omega
      · simp [h1]
      · simp [h1, show ¬ h + N = y by omega]
    · simp

/-- The same with the ends exchanged. -/
theorem FanAboveBothPlace.swap {J' : FanAboveBothJob} (S : FanAboveBothPlace J h e b x b' y) (h1 : J'.N = J.N) (h2 : J'.whole = J.whole) (h3 : J'.s = J.t) (h4 : J'.t = J.s) : FanAboveBothPlace J' h e b' y b x := by
  refine ⟨h1 ▸ S.pos, h2 ▸ S.zero, fun v hv hw => ?_, ?_⟩
  · rw [fanAboveBoth_ends_comm, h3, h4, fanAboveBoth_four_comm]
    exact S.ends v (h1 ▸ hv) (h2 ▸ hw)
  · rw [h1, h3, h4, fanAboveBoth_ends_comm b' y b x, fanAboveBoth_ends_comm b' y b x, fanAboveLast_pass_comm b' y b x, fanAboveLast_pass_comm b' y b x, fanAboveBoth_four_comm J.t, fanAboveBoth_four_comm J.t]
    exact S.top

/-- What the robot does before column `h` if no end lies there. -/
theorem fanAboveBoth_before {r k : ℕ} (hk : k = 1 ∨ k = 2) (low : J.low = false) (none : ∀ a, ∀ j < h, fanAboveRungsEnds b x b' y a j = 0) (own : fanAboveRungsEnds b x b' y e h = fanAboveFourEnds J.s J.t 0) : FanAboveBothBefore J h e b x b' y r k k fun _ _ => k := by
  have prev : ∀ a j, fanAboveBothPrev k (fun _ _ => k) a j = k := fun a j => by cases j <;> rfl
  refine ⟨fun _ _ => hk, hk, fun h => ?_, fun a j hj => ?_, ?_⟩
  · rw [Bool.and_eq_true] at h
    have := Nat.eq_of_beq_eq_true h.2
    exact ⟨this, fun _ _ _ => this⟩
  · rw [prev, none a j hj]; omega
  · rw [prev, own]; unfold fanAboveBothKey; rw [low, ite_eq_right (by simp)]; omega

/-- What it does there if `(b, x)` lies there and the robot climbs to the side `!d`, or comes from it. -/
theorem fanAboveBoth_before_low {r k : ℕ} {d : Bool} (hN : 0 < N) (low : J.low = true) (_hx : x ≤ h) (hy : h + N ≤ y) (hk : J.k r = fanAboveLastPass b x d (h + N) e h) : FanAboveBothBefore J h e b x b' y r k (fanAboveLastOver b d) (fanAboveLastPass b x d (h + N)) := by
  have ends : ∀ a, ∀ j ≤ h, fanAboveRungsEnds b x b' y a j = fanAboveRungsEnds b x d (h + N) a j := fun a j hj => by
    unfold fanAboveRungsEnds
    rw [ite_eq_right (show ¬ (a, j) = (b', y) by simp only [Prod.mk.injEq]; omega), ite_eq_right (show ¬ (a, j) = (d, h + N) by simp only [Prod.mk.injEq]; omega)]
  refine ⟨fanAboveLast_pass _ _ _ _, by unfold fanAboveLastOver; split_ifs <;> simp, fun h => by simp [low] at h, fun a j hj => ?_, ?_⟩
  · rw [ends a j hj.le]; exact fanAboveBoth_pass_even b x d (h + N) a j
  · have := fanAboveBoth_pass_even b x d (h + N) e h
    rw [ends e h le_rfl]; unfold fanAboveBothKey; rw [low, ite_eq_left rfl, hk]; omega

omit [DecidableEq V] in
/-- **`t` in the tail or in its first column**: the last leg is the way over the last column. -/
theorem fanAboveBoth_wrap_out (H : RungsLadder G B K c) (hK : h + N + L = K) (hx : x < h + N) (hy : h + N ≤ y) (hy' : y ≤ K) (P : FanAboveEndPlan G B Ok (c b x) (c e (h + N)) (fun v => ∃ a, ∃ j ≤ h + N, c a j = v) (fun w => T w - fanAboveBothBeyond c w b x e y (h + N) L)) : FanAboveEndPlan G B Ok (c b x) (c e y) (· ∈ B) T := by
  refine fanAboveBoth_around (e := e) H (show h + N ≤ K by omega) (fanAboveThree_here H b (show x ≤ K by omega)) (fanAboveBoth_over H e hy hy').back P (fun j h1 h2 => Or.inr ⟨rfl, h1.le, h2⟩) fun w _ => ?_
  have key := fanAboveBoth_beyond (c := c) (w := w) (b := b) (x := x) (b' := e) (y := y) hK le_rfl hy hy' e (fun j hj => by simp [fanAboveLastPass, show ¬ j < x by omega]) fun j hj => by
    by_cases h1 : j < y <;> simp [fanAboveLastPass, show ¬ j < x by omega, h1, hj]
  rw [Finset.Ico_self, Finset.sum_empty] at key
  rw [key]; linarith

omit [DecidableEq V] in
/-- **`s` in the tail or in its first column.** -/
theorem fanAboveBoth_wrap_in (H : RungsLadder G B K c) (hK : h + N + L = K) (hx : x < h + N) (hy : h + N ≤ y) (hy' : y ≤ K) (P : FanAboveEndPlan G B Ok (c e (h + N)) (c b x) (fun v => ∃ a, ∃ j ≤ h + N, c a j = v) (fun w => T w - fanAboveBothBeyond c w e y b x (h + N) L)) : FanAboveEndPlan G B Ok (c e y) (c b x) (· ∈ B) T := by
  refine fanAboveBoth_around (e := e) H (show h + N ≤ K by omega) (fanAboveBoth_over H e hy hy') (fanAboveThree_here H b (show x ≤ K by omega)) P (fun j h1 h2 => Or.inl ⟨rfl, h1.le, h2⟩) fun w _ => ?_
  have key := fanAboveBoth_beyond (c := c) (w := w) (b := e) (x := y) (b' := b) (y := x) hK le_rfl hy hy' e (fun j hj => by simp [fanAboveLastPass, show ¬ j < x by omega]) fun j hj => by
    by_cases h1 : j < y <;> simp [fanAboveLastPass, show ¬ j < x by omega, h1, hj]
  rw [Finset.Ico_self, Finset.sum_empty] at key
  rw [key]; linarith

omit [DecidableEq V] in
theorem fanAboveBoth_node (N : ℕ) : fanAboveFourNode c e h (2 * N) = c e (h + N) := by
  unfold fanAboveFourNode fanAboveFourSide; rw [ite_eq_left (by omega), show 2 * N / 2 = N by omega]

/-- **`s` is node `v` of the window.** -/
theorem fanAboveBoth_run_out {whole : Bool} (hv : v < 2 * N) (hN : N ≤ 4) (h0 : whole = true → h = 0) (H : RungsLadder G B K c) (hK : h + N + L = K) (W : ∀ w, Ok w → FanAboveBothWeights c w σ (h + N) K) (hy : h + N ≤ y) (hy' : y ≤ K)
    (ok : fanAboveBothGood (fanAboveBothOut N whole v) (σ == !e) A = true) (hT : FanAboveThreeGoal G B Ok (c (fanAboveFourSide e v) (h + v / 2)) (c e y) T) : FanAboveEndPlan G B Ok (c (fanAboveFourSide e v) (h + v / 2)) (c e y) (· ∈ B) T := by
  have x1 : h + v / 2 < h + N := by omega
  have S : FanAboveBothPlace (fanAboveBothOut N whole v) h e (fanAboveFourSide e v) (h + v / 2) e y := fanAboveBoth_place (v := v) (by omega) (Or.inl hv) hN x1 hy rfl ⟨rfl, rfl⟩ h0 fun r _ _ => fanAboveFour_same e h r v
  refine fanAboveBoth_wrap_out H hK x1 hy hy' (fanAboveBoth_run (J := fanAboveBothOut N whole v) (E₂ := fun _ _ => 0) (D₂ := fun _ _ _ => False) H hK W hN (show v < 2 * N + 2 by omega) (by omega) hy' S ok (fanAboveThree_here H _ (by omega)) (fun r hr => ?_) (fun _ r k _ hk => ⟨k, _, fanAboveBoth_before (hk.imp id And.left) rfl (fun a j hj => ?_) ?_, fun w => ?_⟩) (fun _ _ _ _ => by simp) hT)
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
theorem fanAboveBoth_run_in {whole : Bool} (hv : v < 2 * N) (hN : N ≤ 4) (h0 : whole = true → h = 0) (H : RungsLadder G B K c) (hK : h + N + L = K) (W : ∀ w, Ok w → FanAboveBothWeights c w σ (h + N) K) (hy : h + N ≤ y) (hy' : y ≤ K)
    (ok : fanAboveBothGood (fanAboveBothIn N whole v) (σ == !e) A = true) (hT : FanAboveThreeGoal G B Ok (c e y) (c (fanAboveFourSide e v) (h + v / 2)) T) : FanAboveEndPlan G B Ok (c e y) (c (fanAboveFourSide e v) (h + v / 2)) (· ∈ B) T := by
  have x1 : h + v / 2 < h + N := by omega
  have S : FanAboveBothPlace (fanAboveBothOut N whole v) h e (fanAboveFourSide e v) (h + v / 2) e y := fanAboveBoth_place (v := v) (by omega) (Or.inl hv) hN x1 hy rfl ⟨rfl, rfl⟩ h0 fun r _ _ => fanAboveFour_same e h r v
  have S : FanAboveBothPlace (fanAboveBothIn N whole v) h e e y (fanAboveFourSide e v) (h + v / 2) := S.swap rfl rfl rfl rfl
  have st := fanAboveThree_here H e (show h + N ≤ K by omega)
  nth_rw 2 [← fanAboveBoth_node (c := c) (e := e) (h := h) N] at st
  refine fanAboveBoth_wrap_in H hK x1 hy hy' (fanAboveBoth_run (J := fanAboveBothIn N whole v) (E₂ := fun _ _ => 0) (D₂ := fun _ _ _ => False) H hK W hN (show 2 * N < 2 * N + 2 by omega) hy' (by omega) S ok st (fun r hr => ?_) (fun _ r k _ hk => ⟨k, _, fanAboveBoth_before (hk.imp id And.left) rfl (fun a j hj => ?_) ?_, fun w => ?_⟩) (fun _ _ _ _ => by simp) hT)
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

omit [DecidableEq V] in
/-- From `(b, x)` to column `h`, before the window. -/
theorem fanAboveBoth_climb (H : RungsLadder G B K c) (hN : 0 < N) (hK : h + N ≤ K) (hx : x ≤ h) (b : Bool) (r : ℕ) (hr : r ≤ 1) :
    FanAboveThreeLeg G B c (c b x) (fanAboveFourNode c e h r) (fun w => fanAboveBothFront c w (fanAboveLastOver b (!fanAboveFourSide e r)) (fanAboveLastPass b x (!fanAboveFourSide e r) (h + N)) h - fanAboveThreeAround c w h) (fun _ _ => False) := by
  obtain ⟨B', H', sub⟩ := fanAboveRungs_cut H hK
  obtain ⟨L, a1, a2⟩ := fanAboveThree_climb H' hx (show h < h + N by omega) b (!fanAboveFourSide e r)
  rw [Bool.not_not] at a1
  refine ⟨L, ?_, a2⟩
  unfold fanAboveFourNode
  rw [show h + r / 2 = h by omega]
  exact fanAboveRungs_way sub a1

/-- **`s` before the window.** -/
theorem fanAboveBoth_run_low (h1 : 0 < N) (hN : N ≤ 4) (H : RungsLadder G B K c) (hK : h + N + L = K) (W : ∀ w, Ok w → FanAboveBothWeights c w σ (h + N) K) (hx : x ≤ h) (hy : h + N ≤ y) (hy' : y ≤ K)
    (ok : fanAboveBothGood (fanAboveBothLow N) (σ == !e) A = true) (hT : FanAboveThreeGoal G B Ok (c b x) (c e y) T) : FanAboveEndPlan G B Ok (c b x) (c e y) (· ∈ B) T := by
  have S : FanAboveBothPlace (fanAboveBothLow N) h e b x e y := fanAboveBoth_place (v := 99) h1 (Or.inr rfl) hN (by omega) hy rfl ⟨rfl, rfl⟩ (fun h => by simp [fanAboveBothLow] at h) fun r hr h' => by
    have : 2 ≤ r := h'.resolve_left (by simp [fanAboveBothLow])
    simp only [Prod.mk.injEq]; omega
  refine fanAboveBoth_wrap_out H hK (by omega) hy hy' (fanAboveBoth_run (J := fanAboveBothLow N) (E₂ := fun _ _ => 0) (D₂ := fun _ _ _ => False) H hK W hN (show 1 < 2 * N + 2 by omega) (by omega) hy' S ok (fanAboveBoth_climb H h1 (by omega) hx b 1 le_rfl) (fun r hr => ?_) (fun _ r k _ hk => ⟨_, _, fanAboveBoth_before_low (d := !fanAboveFourSide e 1) h1 rfl hx hy ?_, fun w => ?_⟩) (fun h => by simp [fanAboveBothLow] at h) hT)
  · obtain rfl : r = 2 * N := Nat.eq_of_beq_eq_true hr
    rw [fanAboveBoth_node]
    obtain ⟨L, a1, a2, -⟩ := fanAboveThree_here H e (show h + N ≤ K by omega)
    exact ⟨L, a1, a2, fun _ _ h => h.elim⟩
  · simp [fanAboveBothLow, fanAboveLastPass, fanAboveFourSide, show ¬ h < x by omega, show 0 < N by omega]
  · obtain rfl : k = 1 := hk.resolve_right fun h => by simp [fanAboveBothLow] at h
    push_cast; ring

/-- **`t` before the window**; the last leg may start on either side. -/
theorem fanAboveBoth_run_back (h1 : 0 < N) (hN : N ≤ 4) (H : RungsLadder G B K c) (hK : h + N + L = K) (W : ∀ w, Ok w → FanAboveBothWeights c w σ (h + N) K) (hx : x ≤ h) (hy : h + N ≤ y) (hy' : y ≤ K)
    (ok : fanAboveBothGood (fanAboveBothBack N) (σ == !e) A = true) (hT : FanAboveThreeGoal G B Ok (c e y) (c b x) T) : FanAboveEndPlan G B Ok (c e y) (c b x) (· ∈ B) T := by
  have S : FanAboveBothPlace (fanAboveBothLow N) h e b x e y := fanAboveBoth_place (v := 99) h1 (Or.inr rfl) hN (by omega) hy rfl ⟨rfl, rfl⟩ (fun h => by simp [fanAboveBothLow] at h) fun r hr h' => by
    have : 2 ≤ r := h'.resolve_left (by simp [fanAboveBothLow])
    simp only [Prod.mk.injEq]; omega
  have S : FanAboveBothPlace (fanAboveBothBack N) h e e y b x := S.swap rfl rfl rfl rfl
  have st := fanAboveThree_here H e (show h + N ≤ K by omega)
  nth_rw 2 [← fanAboveBoth_node (c := c) (e := e) (h := h) N] at st
  refine fanAboveBoth_wrap_in H hK (by omega) hy hy' (fanAboveBoth_run (J := fanAboveBothBack N) (D₂ := fun _ _ _ => False) H hK W hN (show 2 * N < 2 * N + 2 by omega) hy' (by omega) S ok st (fun r hr => (fanAboveBoth_climb H h1 (by omega) hx b r (Nat.le_of_ble_eq_true hr)).back) (fun _ r k hr hk => ?_) (fun h => by simp [fanAboveBothBack] at h) hT)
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

/-- **Both ends behind the last heavy gap, on one side**; the window is this gap. -/
theorem fanAboveBoth_run_same (H : RungsLadder G B K c) (hK : h + 1 + L = K) (W : ∀ w, Ok w → FanAboveBothWeights c w σ (h + 1) K) (hx : h + 1 ≤ x) (hx' : x ≤ K) (hy : h + 1 ≤ y) (hy' : y ≤ K)
    (ok : fanAboveBothGood (fanAboveBothOut 1 false 2) (σ == !e) A = true) (hT : FanAboveThreeGoal G B Ok (c e x) (c e y) T) : FanAboveEndPlan G B Ok (c e x) (c e y) (· ∈ B) T := by
  have S : FanAboveBothPlace (fanAboveBothOut 1 false 2) h e e x e y := by
    refine ⟨Nat.one_pos, fun h => by simp [fanAboveBothOut] at h, fun v hv h' => ?_, ?_⟩
    · have a1 : v < 2 := hv
      have a2 : 2 ≤ v := h'.resolve_left (by simp [fanAboveBothOut])
      omega
    · change (fanAboveRungsEnds e x e y e (h + 1) + fanAboveLastPass e x e y e (h + 1)) % 2 = 0 ∧ (fanAboveRungsEnds e x e y (!e) (h + 1) + fanAboveLastPass e x e y (!e) (h + 1)) % 2 = 0
      unfold fanAboveRungsEnds fanAboveLastPass
      constructor
      · obtain h1 | h1 : h + 1 = x ∨ h + 1 < x := by omega
        all_goals obtain h2 | h2 : h + 1 = y ∨ h + 1 < y := by omega
        · subst h1; subst h2; simp
        · subst h1; simp [h2, show ¬ h + 1 = y by omega]
        · subst h2; simp [h1, show ¬ h + 1 = x by omega]
        · simp [h1, h2, show ¬ h + 1 = y by omega, show ¬ h + 1 = x by omega]
      · simp
  have st := fanAboveThree_here H e (show h + 1 ≤ K by omega)
  nth_rw 2 [← fanAboveBoth_node (c := c) (e := e) (h := h) 1] at st
  have P := fanAboveBoth_run (J := fanAboveBothOut 1 false 2) (E₂ := fun _ _ => 0) (D₂ := fun _ _ _ => False) H hK W (show 1 ≤ 4 by omega) (show 2 < 2 * 1 + 2 by omega) hx' hy' S ok st (q := c e (h + 1)) (fun r hr => by
    obtain rfl : r = 2 * 1 := Nat.eq_of_beq_eq_true hr
    rw [fanAboveBoth_node]
    obtain ⟨L, a1, a2, -⟩ := fanAboveThree_here H e (show h + 1 ≤ K by omega)
    exact ⟨L, a1, a2, fun _ _ h => h.elim⟩) (fun _ r k _ hk => ⟨k, _, fanAboveBoth_before (hk.imp id And.left) rfl (fun a j hj => by
      unfold fanAboveRungsEnds
      rw [ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega)]) (by
      unfold fanAboveRungsEnds
      rw [ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega)]; rfl), fun w => by rw [fanAboveBoth_front_const]; ring⟩) (fun h => by simp [fanAboveBothOut] at h) hT
  change FanAboveEndPlan G B Ok _ _ (fun v => ∃ a, ∃ j ≤ h + 1, c a j = v) (fun w => T w - fanAboveBothBeyond c w e x e y (h + 1) L) at P
  rcases Nat.le_total x y with hxy | hxy
  · refine fanAboveBoth_around (e := e) H (show h + 1 ≤ K by omega) (fanAboveBoth_down H e hx hx') (fanAboveBoth_over H e hy hy').back P (fun j h1 h2 => Or.inr ⟨rfl, h1.le, h2⟩) fun w _ => ?_
    have key := fanAboveBoth_beyond (c := c) (w := w) (b := e) (x := x) (b' := e) (y := y) hK hx hxy hy' e (fun j hj => by simp [fanAboveLastPass]) fun j hj => by
      unfold fanAboveLastPass
      simp only [true_and]
      split_ifs <;> omega
    rw [key]; linarith
  · refine fanAboveBoth_around (e := e) H (show h + 1 ≤ K by omega) (fanAboveBoth_over H e hx hx') (fanAboveBoth_down H e hy hy').back P (fun j h1 h2 => Or.inl ⟨rfl, h1.le, h2⟩) fun w _ => ?_
    have key := fanAboveBoth_beyond (c := c) (w := w) (b := e) (x := x) (b' := e) (y := y) hK hy hxy hx' e (fun j hj => by simp [fanAboveLastPass]) fun j hj => by
      unfold fanAboveLastPass
      simp only [true_and]
      split_ifs <;> omega
    rw [key]; linarith

end Run

/-! ## The plan for every two nodes -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K M x y : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {σ e b b' : Bool} {Ok : (Sym2 V → ℝ) → Prop} {T : (Sym2 V → ℝ) → ℝ}

/-- An online plan for the greatest price that every tour allows is a plan with ratio `1999/1000`. -/
theorem fanAboveBoth_goal (H : RungsLadder G B K c) (W : ∀ w, ChordsOk G B lo θ w → FanAboveBothWeights c w σ M K) (hx : x ≤ K) (hy : y ≤ K)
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

/-- The number of a node behind column `h`. -/
theorem fanAboveBoth_number (e b : Bool) {h x N : ℕ} (h1 : h ≤ x) (h2 : x < h + N) : ∃ v, v < 2 * N ∧ 2 * (x - h) ≤ v ∧ v ≤ 2 * (x - h) + 1 ∧ fanAboveFourSide e v = b ∧ h + v / 2 = x := by
  unfold fanAboveFourSide
  rcases Bool.eq_or_eq_not b e with rfl | rfl
  · exact ⟨2 * (x - h), by omega, le_rfl, by omega, ite_eq_left (by omega), by omega⟩
  · exact ⟨2 * (x - h) + 1, by omega, by omega, le_rfl, ite_eq_right (by omega), by omega⟩

/-- **`t` behind the last heavy gap, `s` before it.** -/
theorem fanAboveBoth_plan_out (H : RungsLadder G B K c) (W : ∀ w, Ok w → FanAboveBothWeights c w σ M K) (hM : M ≤ K) (hx : x < M) (hy : M ≤ y) (hy' : y ≤ K) (hT : FanAboveThreeGoal G B Ok (c b x) (c e y) T) : FanAboveEndPlan G B Ok (c b x) (c e y) (· ∈ B) T := by
  obtain rfl | rfl | ⟨h, rfl⟩ : M = 0 + 1 ∨ M = 0 + 2 ∨ ∃ h, M = h + 3 := by
    obtain h | h | h : M = 1 ∨ M = 2 ∨ 3 ≤ M := by omega
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨M - 3, by omega⟩)]
  · obtain ⟨v, v1, -, -, rfl, rfl⟩ := fanAboveBoth_number e b (Nat.zero_le x) hx
    exact fanAboveBoth_run_out (L := K - 1) v1 (by norm_num) (fun _ => rfl) H (by omega) W hy hy' (fanAboveBoth_good_oneOut _ ⟨v, v1⟩) hT
  · obtain ⟨v, v1, -, -, rfl, rfl⟩ := fanAboveBoth_number e b (Nat.zero_le x) hx
    exact fanAboveBoth_run_out (L := K - 2) v1 (by norm_num) (fun _ => rfl) H (by omega) W hy hy' (fanAboveBoth_good_twoOut _ ⟨v, v1⟩) hT
  by_cases x1 : h + 1 ≤ x
  · obtain ⟨v, v1, v2, -, rfl, rfl⟩ := fanAboveBoth_number e b (show h ≤ x by omega) hx
    have good := fanAboveBoth_good_threeOut (σ == !e) ⟨v - 2, by omega⟩
    simp only [show v - 2 + 2 = v by omega] at good
    exact fanAboveBoth_run_out (L := K - (h + 3)) v1 (by norm_num) (fun h => by simp at h) H (by omega) W hy hy' good hT
  cases hσ : (σ == !e)
  · exact fanAboveBoth_run_low (N := 3) (L := K - (h + 3)) (by norm_num) (by norm_num) H (by omega) W (by omega) hy hy' (by rw [hσ]; exact fanAboveBoth_good_low) hT
  · by_cases x2 : x = h
    · obtain ⟨v, v1, -, v3, rfl, e2⟩ := fanAboveBoth_number e b (show h ≤ x by omega) hx
      rw [← e2] at hT ⊢
      cases h with
      | zero => exact fanAboveBoth_run_out (L := K - 3) v1 (by norm_num) (fun _ => rfl) H (by omega) W hy hy' (by rw [hσ]; exact fanAboveBoth_good_whole ⟨v, by omega⟩) hT
      | succ h => exact fanAboveBoth_run_out (whole := false) (L := K - (h + 1 + 3)) v1 (by norm_num) (fun h => by simp at h) H (by omega) W hy hy' (by rw [hσ]; exact fanAboveBoth_good_threeFar ⟨v, by omega⟩) hT
    · obtain ⟨h, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
      exact fanAboveBoth_run_low (N := 4) (h := h) (L := K - (h + 4)) (by norm_num) (by norm_num) H (by omega) W (by omega) hy hy' (by rw [hσ]; exact fanAboveBoth_good_lowFour) hT

/-- **`s` behind the last heavy gap, `t` before it.** -/
theorem fanAboveBoth_plan_in (H : RungsLadder G B K c) (W : ∀ w, Ok w → FanAboveBothWeights c w σ M K) (hM : M ≤ K) (hx : x < M) (hy : M ≤ y) (hy' : y ≤ K) (hT : FanAboveThreeGoal G B Ok (c e y) (c b x) T) : FanAboveEndPlan G B Ok (c e y) (c b x) (· ∈ B) T := by
  obtain rfl | rfl | ⟨h, rfl⟩ : M = 0 + 1 ∨ M = 0 + 2 ∨ ∃ h, M = h + 3 := by
    obtain h | h | h : M = 1 ∨ M = 2 ∨ 3 ≤ M := by omega
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨M - 3, by omega⟩)]
  · obtain ⟨v, v1, -, -, rfl, rfl⟩ := fanAboveBoth_number e b (Nat.zero_le x) hx
    exact fanAboveBoth_run_in (L := K - 1) v1 (by norm_num) (fun _ => rfl) H (by omega) W hy hy' (fanAboveBoth_good_oneIn _ ⟨v, v1⟩) hT
  · obtain ⟨v, v1, -, -, rfl, rfl⟩ := fanAboveBoth_number e b (Nat.zero_le x) hx
    exact fanAboveBoth_run_in (L := K - 2) v1 (by norm_num) (fun _ => rfl) H (by omega) W hy hy' (fanAboveBoth_good_twoIn _ ⟨v, v1⟩) hT
  by_cases x1 : h + 1 ≤ x
  · obtain ⟨v, v1, v2, -, rfl, rfl⟩ := fanAboveBoth_number e b (show h ≤ x by omega) hx
    have good := fanAboveBoth_good_threeIn (σ == !e) ⟨v - 2, by omega⟩
    simp only [show v - 2 + 2 = v by omega] at good
    exact fanAboveBoth_run_in (L := K - (h + 3)) v1 (by norm_num) (fun h => by simp at h) H (by omega) W hy hy' good hT
  · exact fanAboveBoth_run_back (N := 3) (L := K - (h + 3)) (by norm_num) (by norm_num) H (by omega) W (by omega) hy hy' (fanAboveBoth_good_back _) hT

/-- **The plan**, for `s` and `t` any two nodes; `M` is the first column behind the last heavy gap. -/
theorem fanAboveBoth_plan (H : RungsLadder G B K c) (W : ∀ w, ChordsOk G B lo θ w → FanAboveBothWeights c w σ M K) (hM : M ≤ K) (hx : x ≤ K) (hy : y ≤ K) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (1999 / 1000) W := by
  have fix : (∀ w, ChordsOk G B lo θ w → ∀ Q, ModesTour G B (c b x) (c b' y) Q → fanAboveLastPrice K c w b x b' y ≤ 1999 / 1000 * walkWeight w Q) → ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (1999 / 1000) W := fun hC => by
    obtain ⟨L, l1, l2⟩ := fanAboveLast_walk H hx hy b b'
    exact fanAboveThree_finish (fanAboveEnd_fixed (looks_way l1) (fun v hv => (l1.mem v).2 hv) fun w _ => (l2 w).le) hC
  have good := fanAboveBoth_goal H W hx hy (b := b) (b' := b')
  rcases Nat.lt_or_ge x M with x1 | x1 <;> rcases Nat.lt_or_ge y M with y1 | y1
  · exact fix fun w hw Q hQ => fanAboveBoth_fixed H (W w hw) hM hx hy false (fun _ a j hj => by simp [fanAboveLastPass, show ¬ j < x by omega, show ¬ j < y by omega]) (fun h => by simp at h) hQ
  · exact good fun T hT => fanAboveBoth_plan_out H W hM x1 y1 hy hT
  · exact good fun T hT => fanAboveBoth_plan_in H W hM y1 x1 hx hT
  · cases M with
    | zero => exact fix fun w hw Q hQ => fanAboveBoth_fixed H (W w hw) hM hx hy false (fun _ a j hj => by omega) (fun h => by simp at h) hQ
    | succ h =>
      by_cases hb : b = b'
      · subst hb
        exact good fun T hT => fanAboveBoth_run_same (L := K - (h + 1)) H (by omega) W x1 hx y1 hy (fanAboveBoth_good_same _) hT
      · exact fix fun w hw Q hQ => fanAboveBoth_fixed H (W w hw) hM hx hy true (fun h => by simp at h) (fun _ => ⟨hb, x1, y1⟩) hQ

/-- The last gap with a property. -/
theorem fanAboveBoth_last (P : ℕ → Prop) : ∀ K, ∃ M ≤ K, (∀ j < K, M ≤ j → ¬ P j) ∧ ∀ j, j + 1 = M → P j
  | 0 => ⟨0, le_rfl, fun j hj => by omega, fun j hj => by omega⟩
  | K + 1 => by
    by_cases h : P K
    · exact ⟨K + 1, le_rfl, fun j hj hj' => by omega, fun j hj => by obtain rfl : j = K := by omega
                                                                     exact h⟩
    · obtain ⟨M, h1, h2, h3⟩ := fanAboveBoth_last P K
      refine ⟨M, by omega, fun j hj hj' => ?_, h3⟩
      obtain h4 | rfl : j < K ∨ j = K := by omega
      exacts [h2 j h4 hj', h]

end Plan

/-! ## The instances -/

section Instances

/-- **Rungs `2 ^ i`, both side links of gap `j` anything in `(0, 2 ^ j]`, `1 ≤ ϑ ≤ 25/8`, `s` and `t` any two different nodes, any length**: ratio at most `1999/1000`, by one rule. -/
theorem fanAboveBoth_ratio {n : ℕ} {θ : ℝ} {α β : ℕ → ℝ} (hα : ∀ j, 0 < α j ∧ α j ≤ 2 ^ j) (hβ : ∀ j, 0 < β j ∧ β j ≤ 2 ^ j) (h1 : 1 ≤ θ) (h2 : θ ≤ 25 / 8) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ 1999 / 1000 := by
  have p : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (r := fun i => 2 ^ i) (α := α) (β := β) p (fun j => (hα j).1) (fun j => (hβ j).1) h1 hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  obtain ⟨M, m1, m2, m3⟩ := fanAboveBoth_last (fun j => 3 / 4 * 2 ^ j ≤ α j ∨ 3 / 4 * 2 ^ j ≤ β j) n
  obtain ⟨σ, hσ⟩ : ∃ σ : Bool, ∀ j, j + 1 = M → 3 / 4 * 2 ^ j ≤ if σ then β j else α j := by
    cases M with
    | zero => exact ⟨true, fun j hj => by omega⟩
    | succ h =>
      rcases m3 h rfl with g | g
      · exact ⟨false, fun j hj => by obtain rfl : j = h := by omega
                                     simpa using g⟩
      · exact ⟨true, fun j hj => by obtain rfl : j = h := by omega
                                    simpa using g⟩
  have W : ∀ w, ChordsOk I'.G Finset.univ I'.lo I'.vartheta w → FanAboveBothWeights c w σ M n := fun w hw => by
    obtain ⟨k1, k2⟩ := H.ok pos hw
    rw [hv] at k1 k2
    have up : ∀ {z u : ℝ}, 0 < z → z ≤ u → θ * z ≤ 25 / 8 * u := fun z0 hz => mul_le_mul h2 hz z0.le (by norm_num)
    refine ⟨fun a j hj => ?_, fun a j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun a j hj hM => ?_, fun j hj => ?_⟩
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
      have l := not_or.1 (m2 j hj hM)
      have : rungsSide c I'.lo a j ≤ 3 / 4 * 2 ^ j := by
        cases a
        · rw [e3 j hj]; exact (not_le.1 l.1).le
        · rw [e2 j hj]; exact (not_le.1 l.2).le
      linarith [up q1 this]
    · have q := (k1 σ j (by omega)).2.1
      have := hσ j hj
      cases σ
      · rw [e3 j (by omega)] at q; simp only [Bool.false_eq_true, ite_false] at this; linarith
      · rw [e2 j (by omega)] at q; simp only [ite_true] at this; linarith
  obtain ⟨W, hW⟩ := fanAboveBoth_plan (b := b) (b' := b') H W m1 hx hy
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by norm_num) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I' hab.1)⟩⟩

/-- **The same against row E2**: for `2 < ϑ ≤ 25/8`, which contains the part `3 ≤ ϑ ≤ 25/8` of the range of the task, ratio at most `min(ϑ, 2) - 1/1000`, for every length. -/
theorem fanAboveBoth_two_ratio {n : ℕ} {θ : ℝ} {α β : ℕ → ℝ} (hα : ∀ j, 0 < α j ∧ α j ≤ 2 ^ j) (hβ : ∀ j, 0 < β j ∧ β j ≤ 2 ^ j) (h1 : 2 < θ) (h2 : θ ≤ 25 / 8) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ min θ 2 - 1 / 1000 := by
  rw [min_eq_right h1.le, show (2 : ℝ) - 1 / 1000 = 1999 / 1000 by norm_num]
  exact fanAboveBoth_ratio hα hβ (by linarith) h2 b b' hx hy hne

end Instances

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveBoth
