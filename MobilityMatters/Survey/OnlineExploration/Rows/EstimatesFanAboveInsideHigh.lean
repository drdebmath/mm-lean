module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveInside
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ i` and side links up to `2 ^ j`, `ϑ ≤ 71/20`, without one corner

Hub task #8018 (continues `EstimatesFanAboveInside`, #8000), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task is reached in part**: the bound `ϑ ≤ 7/2` for ladders with a heavy interior gap goes to `ϑ ≤ 71/20`, for all pairs `s`, `t` and all sizes **but one corner**, which is written out as a hypothesis.  For `7/2 < ϑ ≤ 71/20` the corner is open.
**For item (2), a family that forces the ratio `2`, nothing is proved**, except that these ladders outside the corner cannot do it for `2 < ϑ ≤ 71/20`.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.  The side link `L a j` of gap `j` on the side `a` is anything in `(0, 2 ^ j]`; rung `i` is `2 ^ i`.  Let `x` be the column of `s` and `y` that of `t`, and `e` the side of `t`.  A side link of gap `j` is heavy if it is above `9/16 * 2 ^ j`, and light otherwise; a gap is heavy if one of its side links is.  The rule is always `fanAboveLastRule (1999 / 1000)`.

*The corner* (`FanAboveInsideHighCorner`): the last heavy gap `j` before column `y` has `j ≥ 3` and `j ≥ x + 3`, its link on the side of `t` is above `7/8 * 2 ^ j`, and the link of gap `j - 2` on the other side is above `3/4 * 2 ^ (j - 2)`.

1. `fanAboveInsideHigh_ratio`: for `1 ≤ ϑ ≤ 71/20` and any two different nodes that are not in the corner, the ratio is at most `1999/1000`, for every completion of the instance.
2. `fanAboveInsideHigh_two_ratio`: for `2 < ϑ ≤ 71/20` this is `min(ϑ, 2) - 1/1000`.
3. Three classes without the corner: `y ≤ x + 3` (`_back`); the links on the side of `t` at most `7/8 * 2 ^ j` (`_side`); those on the other side at most `3/4 * 2 ^ j` (`_other`).  In each of them all other links are free, so heavy interior gaps are allowed: `_heavy` gives ladders where all gaps are heavy.  `_open` shows that the corner is not empty: all side links `2 ^ j`, `y ≥ x + 4`.

## Proof

*What is used again.*  `fanAboveInterior_run_out` and `fanAboveInterior_run_low` take any bounds at the start, and the reserves `fanAboveBetweenWide` are proved for `ϑ ≤ 15/4`.  As in `EstimatesFanAboveInside`, the lower ends of the eight side links of the window are cut into boxes, and each box has its own tree.  The rule does not change.

*A cheaper test.*  The list of all tours in the window does not depend on the forms.  So the packed blocks of `EstimatesFanAboveInside` are made once, with a digit `1` for each link and each number of passages (`_One`); for a form, one sum of `44` products (`_Dot`) then gives the entries of all tours.  `fanAboveInsideHigh_leaf` proves that this test implies the old one.  `_Check` leaves out the sums with multiplier `0`; `fanAboveInsideHigh_check` proves that this changes nothing.

*Packed trees.*  The trees are data.  Each is written as one hexadecimal number, which `_Tree` reads.  Nothing has to be proved about the reading: the kernel tests the tree that comes out.

*The cases.*  If all gaps `j ≥ 3` with `x + 1 < j < y` are light, use `fanAboveBetween_next_ratio`.  Otherwise let `M` be the first column behind the last heavy gap before `t`; then `M ≥ x + 3` and `M ≥ 4`.  Take the window of the four gaps before `M`.  There are seven runs, with `20 + 77 + 67 + 11 + 11 + 34 + 13 = 233` boxes and `2639` leaves in all.  Only the case "`s` before the window, the heavy link on the side of `t`" lacks some boxes: those with link `6` above `14/16` and link `3` above `12/16`.  That is the corner.

## By computation (no theorem rests on this)

Own search program (C++, the one of #8000 with a part that repairs a tree of a neighbouring box), about `29.6` CPU-minutes by its own clock, up to six runs at a time with one thread each.  The trees, their certificates and the boxes were found by it; that they are right is proved in Lean by the kernel, where the search plays no part.
Kernel cost, measured on scratch copies of the same runs, start-up subtracted: about `150` CPU-seconds, against about `211` for the runs of `EstimatesFanAboveInside`.
Also seen, and not proved here:
* In the corner, for `71/20`, the search found trees for many small boxes, but no full set.  For `351/100` it did not get through either, within `20` seconds.  With sharper reserves, made for `ϑ ≤ 71/20` and `ϑ ≤ 88/25`, quick repairs worked for `1` of `6` and `1` of `5` boxes.
* For `18/5` there were full sets of boxes for `s` in node `2`, and for `s` in node `3` with the heavy link on its side; the other three cases were not finished.
* For `15/4` trees were found for some boxes only.
None of this proves that a plan exists for all lower ends, or that none does.

## Status

"Ladder" means `RungsLadder`, "weights" means `FanAboveBetweenWeights` for `fanAboveBetweenWide` (with the columns `M` and `U`), "ends `L`" means `FanAboveInsideHighEnds`, "goal" means `FanAboveThreeGoal`, "coefficients" means `FanAboveInsideHighCoef`; "ends in range" means that both ends are at most `U`, and `U` at most the last column; "sizes" means the side links of gap `j` in `(0, 2 ^ j]` and rungs exactly `2 ^ i`.  No source has any of these; they are our own.

| Lean | content | status |
|---|---|---|
| `fanAboveInsideHighUnit`, `_Rows`, `_One`, `_Dot`, `_Top`, `_Links`, `_Cost`, `_Dear`, `_Leaf`, `_Test`, `_Caps`, `_Form`, `_Check`, `_Good`, `_Fill`; `FanAboveInsideHighUnits`, `_Coef` | the cheaper test and what its numbers mean | DEFINED |
| `fanAboveInsideHighWays`, `_Num`, `_Int`, `_List`, `_Many`, `_Cert`, `_Tree` | how a tree is read from a number | DEFINED |
| `fanAboveInsideHighBox`, `_All`; `FanAboveInsideHighDone`, `_Plan`, `_Ends`, `_Corner` | boxes, their trees, lower ends of the links, the corner | DEFINED |
| `fanAboveInsideHigh_dot_nil`, `_dot_nil_right`, `_dot_cons`, `_dot_shift`, `_dot_put`, `_dot_sum`, `_dot_unit`, `_unit_length`, `_shift_length`, `_flat` | sums of products, small lemmas on lists | PROVED (hypotheses: equal lengths for `_dot_shift`, `_dot_put`; a place in the list for `_dot_unit`; equal values for `_flat`; none for the others) |
| `fanAboveInsideHigh_fill_shift`, `_more`, `_put`, `_fold`, `_rows`, `_one` | **the blocks made once give the blocks for any forms** | PROVED (hypotheses: equal lengths for `_fill_shift`; tables of units for `_more`; blocks of the right length for `_more`, `_put`, `_fold`; coefficients for `_rows`, `_one`; at most `N` gaps for `_rows`) |
| `fanAboveInsideHigh_top`, `_links`, `_coef` | the entries are those of the old test | PROVED (no hypotheses) |
| `fanAboveInsideHigh_leaf`, `_test`, `_good` | **a tree that passes the new test passes the old one** | PROVED (hypotheses: the new test passed; at most four gaps, not the first ones) |
| `fanAboveInsideHigh_caps_get`, `_form_get`, `_links_congr`, `_test_forms`, `_check` | leaving out sums with multiplier `0` changes nothing | PROVED (hypothesis: equal entries for `_links_congr`; none for the others) |
| `FanAboveInsideHighDone.half`, `.plan` | boxes cut in two, and boxes with packed trees | PROVED (hypotheses: both halves are done; for `.plan` all trees pass, at most four gaps, not the first ones) |
| `fanAboveInsideHigh_low_same`, `_low_top`, `_low_other`, `_two_same`, `_two_other`, `_three_same`, `_three_other`, and their numbered parts | **the runs of the test** | PROVED (by the kernel; no hypotheses; `_low_same` is for link `6` at most `14/16`, `_low_top` for link `6` at least `14/16` and link `3` at most `12/16`) |
| `fanAboveInsideHigh_box` | **the links lie in the bounds of a box** | PROVED (hypotheses: eight side links, weights, ends `L`, the window in the ladder, the lower ends in the box) |
| `fanAboveInsideHigh_plan` | **`M ≥ x + 3`, `M ≥ 4`** | PROVED (hypotheses: ladder, side links in `(0, 2 ^ j]`, a heavy one in gap `M - 1`, weights, ends `L`, `M ≤ y`, ends in range, goal; if `M ≥ x + 4`, not both links of the corner above `7/8` and `3/4`) |
| `fanAboveInsideHigh_ratio` | **`1 ≤ ϑ ≤ 71/20`, any `s`, `t` not in the corner** | PROVED (hypotheses: sizes, `1 ≤ ϑ ≤ 71/20`, two different nodes of the ladder, not in the corner) |
| `fanAboveInsideHigh_two_ratio` | **the same as `min(ϑ, 2) - 1/1000`** | PROVED (hypotheses: the same, with `2 < ϑ ≤ 71/20`) |
| `fanAboveInsideHigh_back`, `_side`, `_other` | three classes that are not in the corner | PROVED (hypotheses: `y ≤ x + 3`; the links on the side of `t` at most `7/8 * 2 ^ j` for `j ≥ 3`, `x + 3 ≤ j < y`; those on the other side at most `3/4 * 2 ^ j` for `x + 1 ≤ j < y - 2`) |
| `fanAboveInsideHigh_heavy` | all side links `7/8 * 2 ^ j`: all gaps heavy, not in the corner | PROVED (no hypotheses) |
| `fanAboveInsideHigh_open` | all side links `2 ^ j`: in the corner | PROVED (hypothesis: `y ≥ x + 4`) |
| none | the corner, for `7/2 < ϑ ≤ 71/20` | OPEN |
| none | a heavy gap `j ≥ 3` with `x + 1 < j < y`, for `71/20 < ϑ < 941/251` | OPEN |
| none | a family of ladders that forces the ratio `2` for some `ϑ < 941/251` | OPEN (not with these ladders for `2 < ϑ ≤ 7/2`, nor for `ϑ ≤ 71/20` outside the corner) |
| none | [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. The corner, for `7/2 < ϑ ≤ 71/20`.  (For `ϑ ≤ 7/2` see `fanAboveInside_ratio`, which has no corner.)
2. `71/20 < ϑ < 941/251`, if some gap `j ≥ 3` with `x + 1 < j < y` has a side link above `9/16 * 2 ^ j`.  (Without such a gap see `fanAboveBetween_next_ratio`, for `ϑ ≤ 15/4`; for `ϑ ≥ 941/251` row E2 itself holds, by other instances: `ratio_ge_upperI`.)
3. Rungs that are not exactly `2 ^ i`, and side links of gap `j` above `2 ^ j`.
4. The bound `ϑ` of row E2 for `ϑ ≤ 1999/1000`: there `1999/1000` is not below `min(ϑ, 2)`, so the ratio proved here says nothing against that bound.
5. Item (2) of the task: no family that forces the ratio `2` is given.
6. Growing links with a factor other than `2`; ladders with rungs `2 ^ min(j, n - j)`; graphs that are not ladders; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInsideHigh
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveBothFar
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveBetween
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInterior
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInside

/-! ## The packed test, for all forms at once -/

/-- The row with a `1` at place `k`. -/
def fanAboveInsideHighUnit (n k : ℕ) : List ℕ := (List.range n).map fun i => if Nat.beq i k then 1 else 0

/-- `fanAboveInsideRows` before the forms are known. -/
def fanAboveInsideHighRows (N s t : ℕ) : ℕ → List FanAboveInsideBlock
  | 0 => [(0, false, 0), (0, true, 1), (1, false, 2), (1, true, 3)].map fun i => ⟨i.1, i.1, i.2.1, 1, 1, fanAboveInsideHighUnit (9 * N + 8) (9 * N + i.2.2)⟩
  | k + 1 =>
    ((fanAboveInsideHighRows N s t k).flatMap (fanAboveInsideMore ([0, 1, 2].map fun p => fanAboveInsideHighUnit (9 * N + 8) (3 * (2 * N + (N - 1 - k)) + p)) ([0, 1, 2].map fun p => fanAboveInsideHighUnit (9 * N + 8) (3 * (2 * (N - 1 - k)) + p)) ([0, 1, 2].map fun p => fanAboveInsideHighUnit (9 * N + 8) (3 * (2 * (N - 1 - k) + 1) + p))
      (fanAboveFourEnds s t (2 * (N - 1 - k) + 2)) (fanAboveFourEnds s t (2 * (N - 1 - k) + 3)))).foldr fanAboveInsidePut []

/-- All states in one block. -/
def fanAboveInsideHighOne (N s t : ℕ) : List FanAboveInsideBlock :=
  ((fanAboveInsideHighRows N s t N).map fun X => ⟨0, 0, false, X.n, X.o, fanAboveInsideShift X.o X.v (fanAboveInsideHighUnit (9 * N + 8) (9 * N + 4 + (2 * (X.a % 2) + X.z.toNat)))⟩).foldr fanAboveInsidePut []

/-- The sum of the products. -/
noncomputable def fanAboveInsideHighDot (c : List ℕ) : List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0) (fun a _ ih v => List.rec (motive := fun _ => ℕ) 0 (fun b w _ => Nat.add (Nat.mul a b) (ih w)) v) c

/-- `fanAboveFourTop` for `1000 f - m`, with the shift. -/
def fanAboveInsideHighTop (b : ℕ × ℕ) (m : ℕ) : ℤ → ℕ
  | .ofNat n => bif Nat.ble m (Nat.mul 1000 n) then Nat.add fanAboveFourShift (Nat.mul (Nat.sub (Nat.mul 1000 n) m) b.2) else Nat.sub fanAboveFourShift (Nat.mul (Nat.sub m (Nat.mul 1000 n)) b.1)
  | .negSucc n => Nat.sub fanAboveFourShift (Nat.mul (Nat.add (Nat.mul 1000 (Nat.succ n)) m) b.1)

/-- The entries of one form for all links. -/
noncomputable def fanAboveInsideHighLinks (u n : ℕ) : List (ℕ × ℕ) → List ℤ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ) → List ℤ → List ℕ → List ℕ) (fun _ _ r => r) (fun _ ih bx f r => fanAboveInsideHighTop (bx.headD (0, 0)) 0 (f.headD 0) :: fanAboveInsideHighTop (bx.headD (0, 0)) (Nat.mul 1999 u) (f.headD 0) :: fanAboveInsideHighTop (bx.headD (0, 0)) (Nat.mul 3998 u) (f.headD 0) :: ih bx.tail f.tail r) n

/-- The entries of one form for all links and numbers of passages, for the states of the tail, and for those before the window. -/
noncomputable def fanAboveInsideHighCost (Δ : FanAboveBetweenData) (J : FanAboveBothJob) (r q : ℕ) (bx : List (ℕ × ℕ)) (f : List ℤ × ℕ) : List ℕ :=
  fanAboveInsideHighLinks f.2 (3 * J.N) bx f.1 (([(0, false), (0, true), (1, false), (1, true)].map fun i => (1000 * f.1.getD (3 * J.N + 1) 0 + f.2 * 2 ^ J.N * Δ.tail false i.1 i.2 + (fanAboveFourShift : ℤ)).toNat) ++
    [(0, false), (0, true), (1, false), (1, true)].map fun i => (f.2 * Δ.front (if !J.low && Nat.beq q 1 then 1 else 0) ((i.1 + fanAboveBothKey J r q) % 2) i.2 + (fanAboveFourShift : ℤ)).toNat)

/-- Bit `47` of each digit of `(2 ^ 47 + T) o - V`. -/
noncomputable def fanAboveInsideHighDear (T : ℕ) (X : FanAboveInsideBlock) (cs : List (List ℕ)) : Bool :=
  Nat.beq (Nat.land ((cs.map fun c => Nat.sub (Nat.mul (2 ^ 47 + T) X.o) (fanAboveInsideHighDot c X.v)).foldr Nat.lor 0) (Nat.mul (2 ^ 47) X.o)) (Nat.mul (2 ^ 47) X.o)

/-- **The test of a leaf**, for windows that are not the first gaps. -/
noncomputable def fanAboveInsideHighLeaf (Δ : FanAboveBetweenData) (J : FanAboveBothJob) (r q : ℕ) (bx : List (ℕ × ℕ)) (fs : List (List ℤ × ℕ)) : Bool :=
  fs.all (fun f => Nat.ble 1 f.2 && decide (f.1.getD (3 * J.N) 0 = q * f.2)) &&
  ((fs.map (fanAboveInsideHighCost Δ J r q bx)).all fanAboveInsideSmall && (fanAboveInsideHighOne J.N J.s J.t).all fun X => fanAboveInsideHighDear ((3 * J.N + 2) * fanAboveFourShift) X (fs.map (fanAboveInsideHighCost Δ J r q bx)))

/-- The test at a leaf, for one way around column `0` or two. -/
noncomputable def fanAboveInsideHighTest (Δ : FanAboveBetweenData) (J : FanAboveBothJob) (r : ℕ) (bx : List (ℕ × ℕ)) (fs : List (List ℤ × ℕ)) : Bool :=
  J.goal r && (fanAboveInsideHighLeaf Δ J r 1 bx fs || (!J.low && fanAboveInsideHighLeaf Δ J r 2 bx fs))

/-! ## Fewer sums at a leaf -/

/-- The linear forms of the constraints with the multipliers `c`; those with multiplier `0` are left out. -/
noncomputable def fanAboveInsideHighCaps (c : List ℕ) : List (List ℤ) → List ℤ :=
  List.rec (motive := fun _ => List (List ℤ) → List ℤ) (fun _ => []) (fun z _ ih Cs => List.rec (motive := fun _ => List ℤ) [] (fun f Cs _ => bif Nat.beq z 0 then ih Cs else fanAboveFourAdd (bif Nat.beq z 1 then f else fanAboveFourMul z f) (ih Cs)) Cs) c

/-- The form of a certificate, as `fanAboveFourForm`, up to zeros at the end. -/
noncomputable def fanAboveInsideHighForm (W Cs : List (List ℤ)) (c : List (ℕ × ℕ) × List ℕ) : List ℤ × ℕ :=
  (fanAboveFourAdd ((c.1.map fun m => bif Nat.beq m.2 1 then W.getD m.1 (W.headD []) else fanAboveFourMul m.2 (W.getD m.1 (W.headD []))).foldr fanAboveFourAdd []) (fanAboveInsideHighCaps c.2 Cs), (c.1.map fun m => m.2).sum)

/-- The test `fanAboveBothCheck`, but with these forms. -/
noncomputable def fanAboveInsideHighCheck (N : ℕ) (whole : Bool) (F : ℕ → List (ℕ × ℕ) → List (List ℤ × ℕ) → Bool) : FanAboveFourTree → ℕ → List ℕ → Bool → List (ℕ × ℕ) → List (List ℤ) → List (List ℤ) → Bool
  | .cut l z L R, v, vis, low, bx, W, Cs => fanAboveFourSeen N whole vis l &&
      (fanAboveInsideHighCheck N whole F L v vis low (bx.set l ((bx.getD l (0, 0)).1, z)) W Cs && fanAboveInsideHighCheck N whole F R v vis low (bx.set l (z, (bx.getD l (0, 0)).2)) W Cs)
  | .split f z L R, v, vis, low, bx, W, Cs => fanAboveFourKnown N whole vis f [] &&
      (fanAboveInsideHighCheck N whole F L v vis low bx W (Cs ++ [(fanAboveFourMul (-1) (fanAboveFourAdd f (List.replicate (3 * N + 1) 0 ++ [-z])))]) && fanAboveInsideHighCheck N whole F R v vis low bx W (Cs ++ [fanAboveFourAdd f (List.replicate (3 * N + 1) 0 ++ [-z])]))
  | .go ps T, v, vis, low, bx, W, Cs =>
      let qs := ps.map (fanAboveFourDigits 20)
      let q := qs.headD []
      let g := fanAboveFourWalk N v q
      let r := fanAboveFourWalkEnd v q
      !qs.isEmpty && qs.all (fun p => fanAboveFourWalkOk N v p && Nat.beq (fanAboveFourWalkEnd v p) r && fanAboveFourKnown N whole vis (fanAboveFourWalk N v p) g) &&
        fanAboveInsideHighCheck N whole F T r ((if qs.length = 1 then q else [r]) ++ vis) (low || decide (0 < g.getD (3 * N) 0)) bx (W.flatMap fun f => qs.map fun p => fanAboveFourAdd f (fanAboveFourWalk N v p)) Cs
  | .done ps cs, v, vis, low, bx, W, Cs =>
      let qs := ps.map (fanAboveFourDigits 20)
      let g := fanAboveFourWalk N v (qs.headD [])
      let r := fanAboveFourWalkEnd v (qs.headD [])
      !qs.isEmpty && qs.all (fun p => fanAboveFourWalkOk N v p && Nat.beq (fanAboveFourWalkEnd v p) r && fanAboveFourKnown N whole vis (fanAboveFourWalk N v p) g && (List.range (2 * N + 2)).all fun u => vis.contains u || p.contains u) &&
        (whole || low || decide (0 < g.getD (3 * N) 0)) &&
        F r bx (cs.map (fanAboveInsideHighForm (W.flatMap fun f => qs.map fun p => fanAboveFourAdd f (fanAboveFourWalk N v p)) Cs))

/-- A tree passes the test, with the bounds `bx` at the start. -/
noncomputable def fanAboveInsideHighGood (Δ : FanAboveBetweenData) (J : FanAboveBothJob) (bx : List (ℕ × ℕ)) (T : FanAboveFourTree) : Bool :=
  fanAboveInsideHighCheck J.N J.whole (fanAboveInsideHighTest Δ J) T J.start [J.start] false bx [[]] []

/-! ## The new test implies the old one -/

section Sound

variable {N s t L m : ℕ} {o : ℕ} {c v w e : List ℕ} {S : List FanAboveInsideBlock} {x r : FanAboveInsideBlock} {fs : List (List ℤ × ℕ)} {C : List ℤ × ℕ → List ℕ} {Δ : FanAboveBetweenData} {bx : List (ℕ × ℕ)} {J : FanAboveBothJob}

theorem fanAboveInsideHigh_dot_nil : fanAboveInsideHighDot [] v = 0 := rfl

theorem fanAboveInsideHigh_dot_nil_right : ∀ {c : List ℕ}, fanAboveInsideHighDot c [] = 0
  | [] => rfl
  | _ :: _ => rfl

theorem fanAboveInsideHigh_dot_cons {a b : ℕ} : fanAboveInsideHighDot (a :: c) (b :: v) = a * b + fanAboveInsideHighDot c v := rfl

theorem fanAboveInsideHigh_dot_shift : ∀ (c : List ℕ) {v e : List ℕ}, v.length = e.length → fanAboveInsideHighDot c (fanAboveInsideShift o v e) = fanAboveInsideHighDot c v + fanAboveInsideHighDot c e * o
  | [], v, e, _ => by simp [fanAboveInsideHigh_dot_nil]
  | a :: c, [], [], _ => by simp [fanAboveInsideHigh_dot_nil_right, fanAboveInsideShift]
  | a :: c, x :: v, y :: e, h => by
    have ih := fanAboveInsideHigh_dot_shift c (v := v) (e := e) (by simpa using h)
    unfold fanAboveInsideShift at ih ⊢
    simp only [List.zipWith_cons_cons, fanAboveInsideHigh_dot_cons]
    rw [ih]; ring

theorem fanAboveInsideHigh_dot_put : ∀ (c : List ℕ) {v w : List ℕ}, v.length = w.length → fanAboveInsideHighDot c (List.zipWith (fun s t => s + m * t) v w) = fanAboveInsideHighDot c v + m * fanAboveInsideHighDot c w
  | [], v, e, _ => by simp [fanAboveInsideHigh_dot_nil]
  | a :: c, [], [], _ => by simp [fanAboveInsideHigh_dot_nil_right]
  | a :: c, x :: v, y :: e, h => by
    have ih := fanAboveInsideHigh_dot_put c (v := v) (w := e) (by simpa using h)
    simp only [List.zipWith_cons_cons, fanAboveInsideHigh_dot_cons]
    rw [ih]; ring

theorem fanAboveInsideHigh_dot_sum : ∀ (c : List ℕ) (g : ℕ → ℕ), fanAboveInsideHighDot c ((List.range c.length).map g) = ∑ i ∈ Finset.range c.length, c.getD i 0 * g i
  | [], g => by simp [fanAboveInsideHigh_dot_nil]
  | a :: c, g => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Finset.sum_range_succ']
    rw [fanAboveInsideHigh_dot_cons]
    rw [fanAboveInsideHigh_dot_sum c (g ∘ Nat.succ)]
    simp [Nat.add_comm]

theorem fanAboveInsideHigh_dot_unit {k : ℕ} (hk : k < c.length) : fanAboveInsideHighDot c (fanAboveInsideHighUnit c.length k) = c.getD k 0 := by
  unfold fanAboveInsideHighUnit
  have zero : ∀ i ∈ Finset.range c.length, i ≠ k → c.getD i 0 * (if Nat.beq i k then 1 else 0) = 0 := fun i _ h => by
    have g : Nat.beq i k = false := Bool.eq_false_iff.2 fun g => h (Nat.eq_of_beq_eq_true g)
    rw [g]; simp
  rw [fanAboveInsideHigh_dot_sum, Finset.sum_eq_single k zero fun h => absurd (Finset.mem_range.2 hk) h]
  simp

theorem fanAboveInsideHigh_unit_length {n k : ℕ} : (fanAboveInsideHighUnit n k).length = n := by simp [fanAboveInsideHighUnit]

/-- The block for the forms `fs`, with the coefficients `C`. -/
noncomputable def fanAboveInsideHighFill (C : List ℤ × ℕ → List ℕ) (fs : List (List ℤ × ℕ)) (X : FanAboveInsideBlock) : FanAboveInsideBlock := ⟨X.a, X.b, X.z, X.n, X.o, fs.map fun f => fanAboveInsideHighDot (C f) X.v⟩

theorem fanAboveInsideHigh_fill_shift (h : v.length = e.length) : fanAboveInsideShift o (fs.map fun f => fanAboveInsideHighDot (C f) v) (fs.map fun f => fanAboveInsideHighDot (C f) e) = fs.map fun f => fanAboveInsideHighDot (C f) (fanAboveInsideShift o v e) := by
  conv_lhs => unfold fanAboveInsideShift
  rw [List.zipWith_map, List.zipWith_self]
  exact List.map_congr_left fun f _ => (fanAboveInsideHigh_dot_shift (C f) h).symm

theorem fanAboveInsideHigh_shift_length : (fanAboveInsideShift o v e).length = min v.length e.length := by simp [fanAboveInsideShift]

theorem fanAboveInsideHigh_flat {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

/-- The tables `R` are those of the units `R'`. -/
def FanAboveInsideHighUnits (L : ℕ) (C : List ℤ × ℕ → List ℕ) (fs : List (List ℤ × ℕ)) (R R' : List (List ℕ)) : Prop := ∀ p ∈ [0, 1, 2], (R'.getD p []).length = L ∧ R.getD p [] = fs.map fun f => fanAboveInsideHighDot (C f) (R'.getD p [])

theorem fanAboveInsideHigh_more {R R' P P' Q Q' : List (List ℕ)} {s₀ s₁ : ℕ} (hR : FanAboveInsideHighUnits L C fs R R') (hP : FanAboveInsideHighUnits L C fs P P') (hQ : FanAboveInsideHighUnits L C fs Q Q') (hr : r.v.length = L) :
    fanAboveInsideMore R P Q s₀ s₁ (fanAboveInsideHighFill C fs r) = (fanAboveInsideMore R' P' Q' s₀ s₁ r).map (fanAboveInsideHighFill C fs) ∧ ∀ X ∈ fanAboveInsideMore R' P' Q' s₀ s₁ r, X.v.length = L := by
  have two : ∀ {b : Bool} {p : ℕ}, p ∈ (if b = true then [0, 2] else [1]) → p ∈ [0, 1, 2] := fun {b p} h => by cases b <;> simp at h ⊢ <;> omega
  unfold fanAboveInsideMore
  constructor
  · rw [List.map_flatMap]
    refine fanAboveInsideHigh_flat fun n hn => ?_
    rw [List.map_flatMap]
    refine fanAboveInsideHigh_flat fun p hp => ?_
    rw [List.map_flatMap]
    refine fanAboveInsideHigh_flat fun q hq => ?_
    obtain ⟨a1, a2⟩ := hR n hn
    obtain ⟨b1, b2⟩ := hP p (two hp)
    obtain ⟨c1, c2⟩ := hQ q (two hq)
    have e1 : (fanAboveInsideShift r.o r.v (R'.getD n [])).length = L := by rw [fanAboveInsideHigh_shift_length, hr, a1, min_self]
    have e2 : (fanAboveInsideShift r.o (fanAboveInsideShift r.o r.v (R'.getD n [])) (P'.getD p [])).length = L := by rw [fanAboveInsideHigh_shift_length, e1, b1, min_self]
    have key : fanAboveInsideShift r.o (fanAboveInsideShift r.o (fanAboveInsideShift r.o (fanAboveInsideHighFill C fs r).v (R.getD n [])) (P.getD p [])) (Q.getD q []) = fs.map fun f => fanAboveInsideHighDot (C f) (fanAboveInsideShift r.o (fanAboveInsideShift r.o (fanAboveInsideShift r.o r.v (R'.getD n [])) (P'.getD p [])) (Q'.getD q [])) := by
      rw [a2, b2, c2]
      unfold fanAboveInsideHighFill
      rw [fanAboveInsideHigh_fill_shift (hr.trans a1.symm), fanAboveInsideHigh_fill_shift (e1.trans b1.symm), fanAboveInsideHigh_fill_shift (e2.trans c1.symm)]
    change (if _ then [(⟨_, _, _, r.n, r.o, fanAboveInsideShift r.o (fanAboveInsideShift r.o (fanAboveInsideShift r.o (fanAboveInsideHighFill C fs r).v (R.getD n [])) (P.getD p [])) (Q.getD q [])⟩ : FanAboveInsideBlock)] else []) = _
    rw [key, apply_ite (List.map (fanAboveInsideHighFill C fs))]
    rfl
  · intro X hX
    obtain ⟨n, hn, hX⟩ := List.mem_flatMap.1 hX
    obtain ⟨p, hp, hX⟩ := List.mem_flatMap.1 hX
    obtain ⟨q, hq, hX⟩ := List.mem_flatMap.1 hX
    split_ifs at hX with g
    · rw [List.mem_singleton.1 hX]
      simp only [fanAboveInsideHigh_shift_length, hr, (hR n hn).1, (hP p (two hp)).1, (hQ q (two hq)).1, min_self]
    · simp at hX

theorem fanAboveInsideHigh_put (hx : x.v.length = L) : ∀ {S : List FanAboveInsideBlock}, (∀ X ∈ S, X.v.length = L) →
    fanAboveInsidePut (fanAboveInsideHighFill C fs x) (S.map (fanAboveInsideHighFill C fs)) = (fanAboveInsidePut x S).map (fanAboveInsideHighFill C fs) ∧ ∀ X ∈ fanAboveInsidePut x S, X.v.length = L
  | [], _ => ⟨rfl, fun X hX => by rw [List.mem_singleton.1 hX, hx]⟩
  | y :: S, h => by
    have hy := h y (by simp)
    obtain ⟨i1, i2⟩ := fanAboveInsideHigh_put hx (S := S) fun X hX => h X (by simp [hX])
    have e : ∀ (x y : FanAboveInsideBlock) S, fanAboveInsidePut x (y :: S) = bif Nat.beq x.a y.a && (Nat.beq x.b y.b && (x.z == y.z)) then ⟨y.a, y.b, y.z, y.n + x.n, y.o + 2 ^ (48 * y.n) * x.o, List.zipWith (fun s t => s + 2 ^ (48 * y.n) * t) y.v x.v⟩ :: S else y :: fanAboveInsidePut x S := fun _ _ _ => rfl
    rw [List.map_cons, e, e, i1]
    change (bif Nat.beq x.a y.a && (Nat.beq x.b y.b && (x.z == y.z)) then _ else _) = _ ∧ _
    cases Nat.beq x.a y.a && (Nat.beq x.b y.b && (x.z == y.z))
    · refine ⟨rfl, fun X hX => ?_⟩
      rcases List.mem_cons.1 hX with rfl | hX
      exacts [hy, i2 X hX]
    · refine ⟨?_, fun X hX => ?_⟩
      · simp only [Bool.cond_true, List.map_cons]
        congr 1
        unfold fanAboveInsideHighFill
        simp only [List.zipWith_map, List.zipWith_self, FanAboveInsideBlock.mk.injEq, true_and]
        exact List.map_congr_left fun f _ => (fanAboveInsideHigh_dot_put (C f) (hy.trans hx.symm)).symm
      · rcases List.mem_cons.1 hX with rfl | hX
        exacts [by simp [hx, hy], h X (by simp [hX])]

theorem fanAboveInsideHigh_fold : ∀ {S : List FanAboveInsideBlock}, (∀ X ∈ S, X.v.length = L) →
    (S.map (fanAboveInsideHighFill C fs)).foldr fanAboveInsidePut [] = (S.foldr fanAboveInsidePut []).map (fanAboveInsideHighFill C fs) ∧ ∀ X ∈ S.foldr fanAboveInsidePut [], X.v.length = L
  | [], _ => ⟨rfl, fun X hX => by simp at hX⟩
  | y :: S, h => by
    obtain ⟨i1, i2⟩ := fanAboveInsideHigh_fold (S := S) fun X hX => h X (by simp [hX])
    rw [List.map_cons, List.foldr_cons, List.foldr_cons, i1]
    exact fanAboveInsideHigh_put (h y (by simp)) i2

/-- The coefficients are those of the old test. -/
structure FanAboveInsideHighCoef (Δ : FanAboveBetweenData) (J : FanAboveBothJob) (r q : ℕ) (bx : List (ℕ × ℕ)) (f : List ℤ × ℕ) (c : List ℕ) : Prop where
  len : c.length = 9 * J.N + 8
  link : ∀ l < 3 * J.N, ∀ p ∈ [0, 1, 2], c.getD (3 * l + p) 0 = (fanAboveFourTop (bx.getD l (0, 0)) (1000 * f.1.getD l 0 - 1999 * f.2 * p) + fanAboveFourShift).toNat
  tail : ∀ a < 2, ∀ z : Bool, c.getD (9 * J.N + (2 * a + z.toNat)) 0 = (1000 * f.1.getD (3 * J.N + 1) 0 + f.2 * 2 ^ J.N * Δ.tail false a z + (fanAboveFourShift : ℤ)).toNat
  front : ∀ a < 2, ∀ z : Bool, c.getD (9 * J.N + 4 + (2 * a + z.toNat)) 0 = (f.2 * Δ.front (if !J.low && Nat.beq q 1 then 1 else 0) ((a + fanAboveBothKey J r q) % 2) z + (fanAboveFourShift : ℤ)).toNat

theorem fanAboveInsideHigh_rows {r q : ℕ} (hC : ∀ f ∈ fs, FanAboveInsideHighCoef Δ J r q bx f (C f)) : ∀ k ≤ J.N,
    fanAboveInsideRows Δ J.N s t bx fs k = (fanAboveInsideHighRows J.N s t k).map (fanAboveInsideHighFill C fs) ∧ ∀ X ∈ fanAboveInsideHighRows J.N s t k, X.v.length = 9 * J.N + 8 := by
  have unit : ∀ k < 9 * J.N + 8, ∀ f ∈ fs, fanAboveInsideHighDot (C f) (fanAboveInsideHighUnit (9 * J.N + 8) k) = (C f).getD k 0 := fun k hk f hf => by
    have := (hC f hf).len
    rw [← this] at hk ⊢
    exact fanAboveInsideHigh_dot_unit hk
  intro k
  induction k with
  | zero =>
    refine fun _ => ⟨?_, fun X hX => ?_⟩
    · have one : ∀ a < 2, ∀ z : Bool, (fs.map fun f => (1000 * f.1.getD (3 * J.N + 1) 0 + f.2 * 2 ^ J.N * Δ.tail false a z + (fanAboveFourShift : ℤ)).toNat) = fs.map fun f => fanAboveInsideHighDot (C f) (fanAboveInsideHighUnit (9 * J.N + 8) (9 * J.N + (2 * a + z.toNat))) := fun a ha z =>
        List.map_congr_left fun f hf => by
          rw [unit _ (by cases z <;> simp <;> omega) f hf, (hC f hf).tail a ha z]
      have a1 := one 0 (by norm_num) false
      have a2 := one 0 (by norm_num) true
      have a3 := one 1 (by norm_num) false
      have a4 := one 1 (by norm_num) true
      simp only [Bool.toNat_false, Bool.toNat_true] at a1 a2 a3 a4
      simp only [fanAboveInsideRows, fanAboveInsideHighRows, List.map_cons, List.map_nil, fanAboveInsideHighFill, a1, a2, a3, a4]
    · simp only [fanAboveInsideHighRows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl | rfl <;> exact fanAboveInsideHigh_unit_length
  | succ k ih =>
    intro hk
    obtain ⟨i1, i2⟩ := ih (by omega)
    have tab : ∀ l < 3 * J.N, FanAboveInsideHighUnits (9 * J.N + 8) C fs ([0, 1, 2].map (fanAboveFourTab bx fs l)) ([0, 1, 2].map fun p => fanAboveInsideHighUnit (9 * J.N + 8) (3 * l + p)) := fun l hl p hp => by
      have e : ∀ g : ℕ → List ℕ, ([0, 1, 2].map g).getD p [] = g p := fun g => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> rfl
      rw [e, e]
      refine ⟨fanAboveInsideHigh_unit_length, List.map_congr_left fun f hf => ?_⟩
      have p2 : p ≤ 2 := by simp at hp; omega
      rw [unit _ (by omega) f hf, (hC f hf).link l hl p hp]
    have step : ∀ X ∈ fanAboveInsideHighRows J.N s t k, _ := fun X hX => fanAboveInsideHigh_more (s₀ := fanAboveFourEnds s t (2 * (J.N - 1 - k) + 2)) (s₁ := fanAboveFourEnds s t (2 * (J.N - 1 - k) + 3)) (tab (2 * J.N + (J.N - 1 - k)) (by omega)) (tab (2 * (J.N - 1 - k)) (by omega)) (tab (2 * (J.N - 1 - k) + 1) (by omega)) (i2 X hX)
    have key := fanAboveInsideHigh_fold (C := C) (fs := fs) (L := 9 * J.N + 8) (S := (fanAboveInsideHighRows J.N s t k).flatMap (fanAboveInsideMore ([0, 1, 2].map fun p => fanAboveInsideHighUnit (9 * J.N + 8) (3 * (2 * J.N + (J.N - 1 - k)) + p)) ([0, 1, 2].map fun p => fanAboveInsideHighUnit (9 * J.N + 8) (3 * (2 * (J.N - 1 - k)) + p)) ([0, 1, 2].map fun p => fanAboveInsideHighUnit (9 * J.N + 8) (3 * (2 * (J.N - 1 - k) + 1) + p))
      (fanAboveFourEnds s t (2 * (J.N - 1 - k) + 2)) (fanAboveFourEnds s t (2 * (J.N - 1 - k) + 3)))) fun X hX => by
        obtain ⟨Y, h1, h2⟩ := List.mem_flatMap.1 hX
        exact (step Y h1).2 X h2
    refine ⟨?_, key.2⟩
    rw [fanAboveInsideRows, i1, fanAboveInsideHighRows, ← key.1, List.map_flatMap, List.flatMap_map]
    exact congrArg _ (fanAboveInsideHigh_flat fun X hX => (step X hX).1)

theorem fanAboveInsideHigh_top {b : ℕ × ℕ} {m : ℕ} : ∀ f : ℤ, fanAboveInsideHighTop b m f = (fanAboveFourTop b (1000 * f - m) + fanAboveFourShift).toNat
  | .ofNat n => by
    unfold fanAboveInsideHighTop fanAboveFourTop
    generalize fanAboveFourShift = S
    simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Int.ofNat_eq_natCast]
    cases g : Nat.ble m (1000 * n)
    · have g : ¬ m ≤ 1000 * n := fun h => by rw [Nat.ble_eq_true_of_le h] at g; simp at g
      rw [Bool.cond_false, ite_eq_right (by omega), show (1000 * (n : ℤ) - m) = -((m - 1000 * n : ℕ) : ℤ) by omega, Int.neg_mul, ← Nat.cast_mul]
      omega
    · have g := Nat.le_of_ble_eq_true g
      rw [Bool.cond_true, ite_eq_left (by omega), show (1000 * (n : ℤ) - m) = ((1000 * n - m : ℕ) : ℤ) by omega, ← Nat.cast_mul]
      omega
  | .negSucc n => by
    unfold fanAboveInsideHighTop fanAboveFourTop
    generalize fanAboveFourShift = S
    simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Nat.succ_eq_add_one]
    rw [ite_eq_right (by omega), show (1000 * (Int.negSucc n) - m) = -((1000 * (n + 1) + m : ℕ) : ℤ) by omega, Int.neg_mul, ← Nat.cast_mul]
    omega

theorem fanAboveInsideHigh_links {u : ℕ} : ∀ (n : ℕ) (bx : List (ℕ × ℕ)) (f : List ℤ) (r : List ℕ), (fanAboveInsideHighLinks u n bx f r).length = 3 * n + r.length ∧
    (∀ l < n, ∀ p ∈ [0, 1, 2], (fanAboveInsideHighLinks u n bx f r).getD (3 * l + p) 0 = fanAboveInsideHighTop (bx.getD l (0, 0)) (1999 * u * p) (f.getD l 0)) ∧ ∀ i, (fanAboveInsideHighLinks u n bx f r).getD (3 * n + i) 0 = r.getD i 0
  | 0, bx, f, r => ⟨by simp [fanAboveInsideHighLinks], by simp, fun i => by simp [fanAboveInsideHighLinks]⟩
  | n + 1, bx, f, r => by
    obtain ⟨i1, i2, i3⟩ := fanAboveInsideHigh_links (u := u) n bx.tail f.tail r
    have g : ∀ i, (fanAboveInsideHighLinks u (n + 1) bx f r).getD (i + 3) 0 = (fanAboveInsideHighLinks u n bx.tail f.tail r).getD i 0 := fun i => rfl
    have t : ∀ {α : Type} (l : List α) (d : α) i, l.tail.getD i d = l.getD (i + 1) d := fun l d i => by cases l <;> simp
    have t' : ∀ {α : Type} (l : List α) (d : α), l.headD d = l.getD 0 d := fun l d => by cases l <;> simp
    refine ⟨by
      have : (fanAboveInsideHighLinks u (n + 1) bx f r).length = (fanAboveInsideHighLinks u n bx.tail f.tail r).length + 3 := rfl
      omega, fun l hl p hp => ?_, fun i => by rw [show 3 * (n + 1) + i = 3 * n + i + 3 by ring, g, i3]⟩
    rcases l with _ | l
    · rw [← t', ← t']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rfl
      · rw [Nat.mul_one]; rfl
      · rw [show 1999 * u * 2 = Nat.mul 3998 u by simp only [Nat.mul_eq]; ring]; rfl
    · rw [show 3 * (l + 1) + p = 3 * l + p + 3 by ring, g, i2 l (by omega) p hp, t, t]

theorem fanAboveInsideHigh_coef {r q : ℕ} (f : List ℤ × ℕ) : FanAboveInsideHighCoef Δ J r q bx f (fanAboveInsideHighCost Δ J r q bx f) := by
  unfold fanAboveInsideHighCost
  obtain ⟨i1, i2, i3⟩ := fanAboveInsideHigh_links (u := f.2) (3 * J.N) bx f.1 (([(0, false), (0, true), (1, false), (1, true)].map fun i => (1000 * f.1.getD (3 * J.N + 1) 0 + f.2 * 2 ^ J.N * Δ.tail false i.1 i.2 + (fanAboveFourShift : ℤ)).toNat) ++
    [(0, false), (0, true), (1, false), (1, true)].map fun i => (f.2 * Δ.front (if !J.low && Nat.beq q 1 then 1 else 0) ((i.1 + fanAboveBothKey J r q) % 2) i.2 + (fanAboveFourShift : ℤ)).toNat)
  refine ⟨by rw [i1]; simp; omega, fun l hl p hp => ?_, fun a ha z => ?_, fun a ha z => ?_⟩
  · rw [i2 l hl p hp, fanAboveInsideHigh_top]; push_cast; rfl
  · rw [show 9 * J.N + (2 * a + z.toNat) = 3 * (3 * J.N) + (2 * a + z.toNat) by ring, i3]
    interval_cases a <;> cases z <;> rfl
  · rw [show 9 * J.N + 4 + (2 * a + z.toNat) = 3 * (3 * J.N) + (4 + (2 * a + z.toNat)) by ring, i3]
    interval_cases a <;> cases z <;> rfl

theorem fanAboveInsideHigh_one {r q : ℕ} (hC : ∀ f ∈ fs, FanAboveInsideHighCoef Δ J r q bx f (C f)) :
    ((fanAboveInsideRows Δ J.N s t bx fs J.N).map fun X => (⟨0, 0, false, X.n, X.o, fanAboveInsideShift X.o X.v (fanAboveInsideEnd Δ J r q fs X.a X.z)⟩ : FanAboveInsideBlock)).foldr fanAboveInsidePut [] = (fanAboveInsideHighOne J.N s t).map (fanAboveInsideHighFill C fs) := by
  obtain ⟨a1, a2⟩ := fanAboveInsideHigh_rows (s := s) (t := t) hC J.N le_rfl
  unfold fanAboveInsideHighOne
  rw [← (fanAboveInsideHigh_fold (C := C) (fs := fs) (L := 9 * J.N + 8) fun X hX => ?_).1, a1, List.map_map, List.map_map]
  · refine congrArg _ (List.map_congr_left fun X hX => ?_)
    have e : fanAboveInsideEnd Δ J r q fs X.a X.z = fs.map fun f => fanAboveInsideHighDot (C f) (fanAboveInsideHighUnit (9 * J.N + 8) (9 * J.N + 4 + (2 * (X.a % 2) + X.z.toNat))) :=
      List.map_congr_left fun f hf => by
        have H := hC f hf
        have hk : 9 * J.N + 4 + (2 * (X.a % 2) + X.z.toNat) < (C f).length := by rw [H.len]; cases X.z <;> simp <;> omega
        rw [← H.len, fanAboveInsideHigh_dot_unit hk, H.front _ (by omega), Nat.mod_add_mod]
    simp only [Function.comp, fanAboveInsideHighFill]
    rw [e, fanAboveInsideHigh_fill_shift (by rw [a2 X hX, fanAboveInsideHigh_unit_length])]
  · obtain ⟨Y, h1, rfl⟩ := List.mem_map.1 hX
    simp only [fanAboveInsideHigh_shift_length, a2 Y h1, fanAboveInsideHigh_unit_length, min_self]

/-- **The new test of a leaf implies the old one**, for at most four gaps that are not the first ones. -/
theorem fanAboveInsideHigh_leaf {r q : ℕ} (hw : J.whole = false) (hN : J.N ≤ 4) (ok : fanAboveInsideHighLeaf Δ J r q bx fs = true) : fanAboveBetweenLeaf Δ J r q bx fs = true := by
  unfold fanAboveInsideHighLeaf at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨o1, o2, o4⟩ := ok
  have hC : ∀ f ∈ fs, FanAboveInsideHighCoef Δ J r q bx f (fanAboveInsideHighCost Δ J r q bx f) := fun f _ => fanAboveInsideHigh_coef f
  have small : ∀ f ∈ fs, ∀ k < 9 * J.N + 8, (fanAboveInsideHighCost Δ J r q bx f).getD k 0 ≤ 2 ^ 41 := fun f hf k hk =>
    Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 o2 _ (List.mem_map.2 ⟨f, hf, rfl⟩)) _ (fanAboveInside_get (by rw [(hC f hf).len]; exact hk)))
  have table : ∀ {g : List ℤ × ℕ → ℕ}, (∀ f ∈ fs, g f ≤ 2 ^ 41) → fanAboveInsideSmall (fs.map g) = true := fun h => List.all_eq_true.2 fun a ha => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
    exact Nat.ble_eq_true_of_le (h f hf)
  have t1 : ∀ l < 3 * J.N, ∀ p ∈ [0, 1, 2], fanAboveInsideSmall (fanAboveFourTab bx fs l p) = true := fun l hl p hp => table fun f hf => by
    have p2 : p ≤ 2 := by simp at hp; omega
    rw [← (hC f hf).link l hl p hp]; exact small f hf _ (by omega)
  have t2 : ∀ i ∈ [(0, false), (0, true), (1, false), (1, true)], fanAboveInsideSmall (fs.map fun f => (1000 * f.1.getD (3 * J.N + 1) 0 + f.2 * 2 ^ J.N * Δ.tail false i.1 i.2 + (fanAboveFourShift : ℤ)).toNat) = true := fun i hi => table fun f hf => by
    have i2 : i.1 < 2 := by simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp
    rw [← (hC f hf).tail i.1 i2 i.2]; exact small f hf _ (by cases i.2 <;> simp <;> omega)
  have t3 : ∀ a z, FanAboveInsideTable fs.length (2 ^ 41) (fanAboveInsideEnd Δ J r q fs a z) := fun a z => fanAboveInside_small (table fun f hf => by
    have := (hC f hf).front (a % 2) (by omega) z
    rw [Nat.mod_add_mod] at this
    rw [← this]; exact small f hf _ (by cases z <;> simp <;> omega))
  unfold fanAboveBetweenLeaf
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.2 fun f hf => ?_, List.all_eq_true.2 fun y hy => ?_⟩
  · have := List.all_eq_true.1 o1 f hf
    rw [Bool.and_eq_true] at this ⊢
    exact ⟨this.1, by rw [this.2, Bool.or_true]⟩
  · rw [hw, ite_eq_right (by simp)]
    obtain ⟨p1, p2⟩ := fanAboveInside_rows t1 t2 J.N le_rfl
    obtain ⟨X, h1, h2, -, h4, ys, H, h5⟩ := p2 y hy
    obtain ⟨Y, k1, -, -, -, zs, K, k2⟩ := (fanAboveInside_fold (m := fs.length) (M := (3 * J.N + 1) * 2 ^ 41 + 2 ^ 41) (S := (fanAboveInsideRows Δ J.N J.s J.t bx fs J.N).map fun X => (⟨0, 0, false, X.n, X.o, fanAboveInsideShift X.o X.v (fanAboveInsideEnd Δ J r q fs X.a X.z)⟩ : FanAboveInsideBlock)) (fun X hX => by
      obtain ⟨X₁, g1, rfl⟩ := List.mem_map.1 hX
      obtain ⟨ys, g2⟩ := p1 X₁ g1
      exact ⟨_, g2.shift (t3 _ _)⟩)).2 ⟨0, 0, false, fanAboveFourPlus y.v (fanAboveInsideEnd Δ J r q fs X.a X.z)⟩ ⟨_, List.mem_map.2 ⟨X, h1, rfl⟩, rfl, rfl, rfl, _, H.shift (t3 _ _), List.mem_map.2 ⟨_, h5, rfl⟩⟩
    rw [fanAboveInsideHigh_one hC] at k1
    obtain ⟨Z, k3, rfl⟩ := List.mem_map.1 k1
    have key := List.all_eq_true.1 o4 Z k3
    have zero : FanAboveInsideTable fs.length 0 (fs.map fun _ => 0) := ⟨by simp, fun a ha => by simp at ha; omega⟩
    have dear : fanAboveInsideDear ((3 * J.N + 2) * fanAboveFourShift) (fanAboveInsideHighFill (fanAboveInsideHighCost Δ J r q bx) fs Z) (fs.map fun _ => 0) = true := by
      unfold fanAboveInsideHighDear at key
      unfold fanAboveInsideDear fanAboveInsideHighFill
      rw [List.map_map] at key
      rw [List.zipWith_map, List.zipWith_self]
      simp only [Nat.zero_mul, Nat.add_zero]
      exact key
    have fin := fanAboveInside_dear K zero (by unfold fanAboveFourShift; omega) (by omega) dear k2
    obtain ⟨a, b1, b2⟩ := List.any_eq_true.1 fin
    refine List.any_eq_true.2 ⟨a, ?_, b2⟩
    have len : (fanAboveFourPlus y.v (fanAboveInsideEnd Δ J r q fs X.a X.z)).length = fs.length := (K.row _ k2).1
    have plus : fanAboveFourPlus (fanAboveFourPlus y.v (fanAboveInsideEnd Δ J r q fs X.a X.z)) (fs.map fun _ => 0) = fanAboveFourPlus y.v (fanAboveInsideEnd Δ J r q fs X.a X.z) := by
      rw [fanAboveInside_plus _ (fs.map fun _ => 0)]
      refine List.ext_getElem (by simp [len]) fun i h1 h2 => by simp
    rw [plus, h2, h4] at b1
    exact b1

theorem fanAboveInsideHigh_test {r : ℕ} (hw : J.whole = false) (hN : J.N ≤ 4) (ok : fanAboveInsideHighTest Δ J r bx fs = true) : fanAboveBetweenTest Δ J r bx fs = true := by
  unfold fanAboveInsideHighTest at ok
  unfold fanAboveBetweenTest
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true] at ok
  rw [Bool.and_eq_true, hw, ite_eq_right (by simp), Bool.or_eq_true, Bool.and_eq_true]
  exact ⟨ok.1, ok.2.imp (fanAboveInsideHigh_leaf hw hN) (And.imp_right (fanAboveInsideHigh_leaf hw hN))⟩

end Sound

section Forms

variable {Δ : FanAboveBetweenData} {J : FanAboveBothJob} {bx : List (ℕ × ℕ)}

theorem fanAboveInsideHigh_caps_get (l : ℕ) : ∀ (c : List ℕ) (Cs : List (List ℤ)), (fanAboveInsideHighCaps c Cs).getD l 0 = ((List.zipWith (fun (z : ℕ) f => fanAboveFourMul z f) c Cs).foldr fanAboveFourAdd []).getD l 0
  | [], _ => rfl
  | _ :: _, [] => rfl
  | z :: c, f :: Cs => by
    have ih := fanAboveInsideHigh_caps_get l c Cs
    have e : fanAboveInsideHighCaps (z :: c) (f :: Cs) = bif Nat.beq z 0 then fanAboveInsideHighCaps c Cs else fanAboveFourAdd (bif Nat.beq z 1 then f else fanAboveFourMul z f) (fanAboveInsideHighCaps c Cs) := rfl
    rw [e, List.zipWith_cons_cons, List.foldr_cons, fanAboveFour_add, fanAboveFour_mul, ← ih]
    cases g : Nat.beq z 0
    · rw [Bool.cond_false, fanAboveFour_add]
      cases g' : Nat.beq z 1
      · rw [Bool.cond_false, fanAboveFour_mul]
      · rw [Bool.cond_true, Nat.eq_of_beq_eq_true g']; simp
    · rw [Bool.cond_true, Nat.eq_of_beq_eq_true g]; simp

theorem fanAboveInsideHigh_form_get (W Cs : List (List ℤ)) (c : List (ℕ × ℕ) × List ℕ) (l : ℕ) : (fanAboveInsideHighForm W Cs c).1.getD l 0 = (fanAboveFourForm W Cs c).1.getD l 0 := by
  have walks : ∀ k : List (ℕ × ℕ), ((k.map fun m => bif Nat.beq m.2 1 then W.getD m.1 (W.headD []) else fanAboveFourMul m.2 (W.getD m.1 (W.headD []))).foldr fanAboveFourAdd []).getD l 0 = ((k.map fun m => fanAboveFourMul m.2 (W.getD m.1 (W.headD []))).foldr fanAboveFourAdd []).getD l 0 := fun k => by
    induction k with
    | nil => rfl
    | cons m k ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [fanAboveFour_add, fanAboveFour_add, ih]
      cases g : Nat.beq m.2 1
      · rfl
      · rw [Bool.cond_true, fanAboveFour_mul, Nat.eq_of_beq_eq_true g]; simp
  unfold fanAboveInsideHighForm fanAboveFourForm
  simp only
  rw [fanAboveFour_add, fanAboveFour_add, fanAboveInsideHigh_caps_get, walks]

theorem fanAboveInsideHigh_links_congr {u : ℕ} : ∀ (n : ℕ) (bx : List (ℕ × ℕ)) {f f' : List ℤ} (r : List ℕ), (∀ l, f.getD l 0 = f'.getD l 0) → fanAboveInsideHighLinks u n bx f r = fanAboveInsideHighLinks u n bx f' r
  | 0, _, _, _, _, _ => rfl
  | n + 1, bx, f, f', r, h => by
    have t : ∀ (l : List ℤ) i, l.tail.getD i 0 = l.getD (i + 1) 0 := fun l i => by cases l <;> simp
    have e : f.headD 0 = f'.headD 0 := by
      have := h 0
      cases f <;> cases f' <;> first | rfl | simpa using this
    have ih := fanAboveInsideHigh_links_congr (u := u) n bx.tail (f := f.tail) (f' := f'.tail) r fun l => by rw [t, t, h]
    change _ :: _ :: _ :: fanAboveInsideHighLinks u n bx.tail f.tail r = _ :: _ :: _ :: fanAboveInsideHighLinks u n bx.tail f'.tail r
    rw [ih, e]

/-- The new test of a leaf looks at the entries of the forms only. -/
theorem fanAboveInsideHigh_test_forms {r : ℕ} (W Cs : List (List ℤ)) (cs : List (List (ℕ × ℕ) × List ℕ)) : fanAboveInsideHighTest Δ J r bx (cs.map (fanAboveInsideHighForm W Cs)) = fanAboveInsideHighTest Δ J r bx (cs.map (fanAboveFourForm W Cs)) := by
  have cost : ∀ q, (cs.map (fanAboveInsideHighForm W Cs)).map (fanAboveInsideHighCost Δ J r q bx) = (cs.map (fanAboveFourForm W Cs)).map (fanAboveInsideHighCost Δ J r q bx) := fun q => by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    have two : (fanAboveInsideHighForm W Cs c).2 = (fanAboveFourForm W Cs c).2 := rfl
    simp only [Function.comp, fanAboveInsideHighCost]
    rw [two, fanAboveInsideHigh_form_get, fanAboveInsideHigh_links_congr _ _ _ (fanAboveInsideHigh_form_get W Cs c)]
  have first : ∀ q : ℕ, ((cs.map (fanAboveInsideHighForm W Cs)).all fun f => Nat.ble 1 f.2 && decide (f.1.getD (3 * J.N) 0 = q * f.2)) = (cs.map (fanAboveFourForm W Cs)).all fun f => Nat.ble 1 f.2 && decide (f.1.getD (3 * J.N) 0 = q * f.2) := fun q => by
    rw [List.all_map, List.all_map]
    refine congrArg (List.all cs) (funext fun c => ?_)
    have two : (fanAboveInsideHighForm W Cs c).2 = (fanAboveFourForm W Cs c).2 := rfl
    simp only [Function.comp]
    rw [two, fanAboveInsideHigh_form_get]
  have leaf : ∀ q, fanAboveInsideHighLeaf Δ J r q bx (cs.map (fanAboveInsideHighForm W Cs)) = fanAboveInsideHighLeaf Δ J r q bx (cs.map (fanAboveFourForm W Cs)) := fun q => by
    unfold fanAboveInsideHighLeaf
    rw [cost, first]
  unfold fanAboveInsideHighTest
  rw [leaf, leaf]

/-- **The test with fewer sums is the old one.** -/
theorem fanAboveInsideHigh_check {N : ℕ} {whole : Bool} (A : FanAboveFourTree) : ∀ (v : ℕ) (vis : List ℕ) (low : Bool) (bx : List (ℕ × ℕ)) (W Cs : List (List ℤ)),
    fanAboveInsideHighCheck N whole (fanAboveInsideHighTest Δ J) A v vis low bx W Cs = fanAboveBothCheck N whole (fanAboveInsideHighTest Δ J) A v vis low bx W Cs := by
  induction A with
  | cut l z L R iL iR => intro v vis low bx W Cs; simp only [fanAboveInsideHighCheck, fanAboveBothCheck, iL, iR]
  | split f₀ z L R iL iR => intro v vis low bx W Cs; simp only [fanAboveInsideHighCheck, fanAboveBothCheck, iL, iR]
  | go ps T iT => intro v vis low bx W Cs; simp only [fanAboveInsideHighCheck, fanAboveBothCheck, iT]
  | done ps cs => intro v vis low bx W Cs; simp only [fanAboveInsideHighCheck, fanAboveBothCheck, fanAboveInsideHigh_test_forms]

/-- **A tree that passes the new test passes the test of `EstimatesFanAboveInterior`.** -/
theorem fanAboveInsideHigh_good (hw : J.whole = false) (hN : J.N ≤ 4) {T : FanAboveFourTree} (ok : fanAboveInsideHighGood Δ J bx T = true) : fanAboveInteriorGood Δ J bx [] T = true := by
  unfold fanAboveInsideHighGood at ok
  rw [fanAboveInsideHigh_check] at ok
  exact fanAboveInside_check (fun _ _ _ => fanAboveInsideHigh_test hw hN) T _ _ _ _ _ _ ok

end Forms

/-! ## Packed trees -/

/-- The lists of walks that occur in the trees. -/
def fanAboveInsideHighWays : List (List ℕ) := [[1], [19], [18, 18975324, 189754, 1897], [16, 167532, 1675], [18642357, 186457, 1867, 18], [12], [17], [14, 1453], [1642357, 16457, 167], [16], [142357, 1457], [101357], [175324, 1754, 17], [17, 176423, 1764], [1975324, 19754, 197], [14, 142357, 1457], [1013], [14201357], [15], [186, 18976, 1897532, 1867532, 18975, 18675], [13], [167], [153102], [1532, 15], [15324, 154], [14], [10], [164235, 1645, 16], [1531024], [10135], [17532, 175], [101], [11], [18], [1976, 197532, 1975], [15310], [16, 16423579, 164579, 1679], [1420135], [11357], [17531024], [15, 1542], [12, 1235], [1423, 14], [14235, 145], [113], [1753102], [16423, 164], [153], [164201357], [1457], [142013], [17531, 1754231], [1024], [1531, 154231], [16753, 16453, 16423, 1675423], [17531, 1764531, 1764231, 1754231], [102], [1324], [167531, 164531, 164231, 16754231], [132], [16, 1679], [19753102], [124, 12354], [13, 1324], [197531024], [1864201357], [14235798, 145798, 14, 142357, 1457], [14, 1457], [123576, 12, 1235], [1897531, 1867531, 1864531, 189764531, 1864231, 189764231, 189754231, 186754231], [16420, 1675420, 1675320, 1645320], [164531, 164231], [1024, 102354], [102, 10235], [154], [175, 17645, 17642, 17542], [175, 17542], [123], [197531, 19764531, 19764231, 19754231], [145798, 14, 1457], [12357986, 123576, 12, 1235], [186, 1867532, 18675], [19753246, 197546, 1976, 19]]


/-- Read a number: hexadecimal digits, the lowest first; three bits each, and `8` says that one more digit follows. -/
noncomputable def fanAboveInsideHighNum (k : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun n => (0, n)) (fun _ ih n => bif Nat.ble (Nat.mod n 16) 7 then (Nat.mod n 16, Nat.div n 16) else (Nat.add (Nat.sub (Nat.mod n 16) 8) (Nat.mul 8 (ih (Nat.div n 16)).1), (ih (Nat.div n 16)).2)) k

/-- Read a whole number: `0, -1, 1, -2, …` are `0, 1, 2, 3, …`. -/
noncomputable def fanAboveInsideHighInt (n : ℕ) : ℤ × ℕ := (bif Nat.beq (Nat.mod (fanAboveInsideHighNum 6 n).1 2) 0 then Int.ofNat (Nat.div (fanAboveInsideHighNum 6 n).1 2) else Int.negSucc (Nat.div (fanAboveInsideHighNum 6 n).1 2), (fanAboveInsideHighNum 6 n).2)

/-- Read `k` things. -/
noncomputable def fanAboveInsideHighList {α : Type} (g : ℕ → α × ℕ) (k : ℕ) : ℕ → List α × ℕ :=
  Nat.rec (motive := fun _ => ℕ → List α × ℕ) (fun n => ([], n)) (fun _ ih n => ((g n).1 :: (ih (g n).2).1, (ih (g n).2).2)) k

/-- Read their number, and then them. -/
noncomputable def fanAboveInsideHighMany {α : Type} (g : ℕ → α × ℕ) (n : ℕ) : List α × ℕ := fanAboveInsideHighList g (fanAboveInsideHighNum 6 n).1 (fanAboveInsideHighNum 6 n).2

/-- Read a certificate. -/
noncomputable def fanAboveInsideHighCert (n : ℕ) : (List (ℕ × ℕ) × List ℕ) × ℕ :=
  let x := fanAboveInsideHighMany (fun n => (((fanAboveInsideHighNum 6 n).1, (fanAboveInsideHighNum 6 (fanAboveInsideHighNum 6 n).2).1), (fanAboveInsideHighNum 6 (fanAboveInsideHighNum 6 n).2).2)) n
  let y := fanAboveInsideHighMany (fanAboveInsideHighNum 6) x.2
  ((x.1, y.1), y.2)

/-- Read a tree: `0` is a split, `1` the end of a branch, and `i + 2` the walks number `i`. -/
noncomputable def fanAboveInsideHighTree : ℕ → ℕ → FanAboveFourTree × ℕ
  | 0, n => (.done [] [], n)
  | k + 1, n => match (fanAboveInsideHighNum 6 n).1 with
    | 0 =>
      let f := fanAboveInsideHighMany fanAboveInsideHighInt (fanAboveInsideHighNum 6 n).2
      let z := fanAboveInsideHighInt f.2
      let A := fanAboveInsideHighTree k z.2
      let B := fanAboveInsideHighTree k A.2
      (.split f.1 z.1 A.1 B.1, B.2)
    | 1 =>
      let w := fanAboveInsideHighNum 6 (fanAboveInsideHighNum 6 n).2
      let c := fanAboveInsideHighMany fanAboveInsideHighCert w.2
      (.done (fanAboveInsideHighWays.getD w.1 []) c.1, c.2)
    | i + 2 =>
      let A := fanAboveInsideHighTree k (fanAboveInsideHighNum 6 n).2
      (.go (fanAboveInsideHighWays.getD i []) A.1, A.2)

/-! ## Boxes -/

/-- The bounds of the links of a window of four gaps, as `fanAboveInsideBox`, but for `ϑ ≤ 71/20`. -/
def fanAboveInsideHighBox (cl : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range 8).map (fun l => ((cl.getD l (0, 0)).1 * 2 ^ (l / 2) / 4, (71 * (cl.getD l (0, 0)).2 * 2 ^ (l / 2) + 79) / 80)) ++ [(8, 29), (16, 57), (32, 114), (64, 228)]

/-- **For all lower ends in the box there is a tree that passes.** -/
def FanAboveInsideHighDone (J : FanAboveBothJob) (cl : List (ℕ × ℕ)) : Prop :=
  ∀ a, FanAboveInsideIn cl a → ∃ cl' T, cl'.length = cl.length ∧ FanAboveInsideIn cl' a ∧ fanAboveInteriorGood fanAboveBetweenWide J (fanAboveInsideHighBox cl') [] T = true

/-- How a box is cut, and the packed tree of each part. -/
inductive FanAboveInsideHighPlan where
  | cut (l m : ℕ) (A B : FanAboveInsideHighPlan)
  | tree (n : ℕ)

/-- All trees pass. -/
noncomputable def fanAboveInsideHighAll (J : FanAboveBothJob) : FanAboveInsideHighPlan → List (ℕ × ℕ) → Bool
  | .cut l m A B, cl => fanAboveInsideHighAll J A (cl.set l ((cl.getD l (0, 0)).1, m)) && fanAboveInsideHighAll J B (cl.set l (m, (cl.getD l (0, 0)).2))
  | .tree n, cl => fanAboveInsideHighGood fanAboveBetweenWide J (fanAboveInsideHighBox cl) (fanAboveInsideHighTree 40 n).1

section Boxes

variable {J : FanAboveBothJob} {cl : List (ℕ × ℕ)}

/-- **Cut the box**: the lower end of link `l` is below or above `m`. -/
theorem FanAboveInsideHighDone.half (l m : ℕ) (h₁ : FanAboveInsideHighDone J (cl.set l ((cl.getD l (0, 0)).1, m))) (h₂ : FanAboveInsideHighDone J (cl.set l (m, (cl.getD l (0, 0)).2))) : FanAboveInsideHighDone J cl := by
  intro a ha
  have get : ∀ (p : ℕ × ℕ) k, k < cl.length → (cl.set l p).getD k (0, 0) = if l = k then p else cl.getD k (0, 0) := fun p k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
    split_ifs <;> simp_all
  have go : ∀ p : ℕ × ℕ, FanAboveInsideHighDone J (cl.set l p) → (p.1 : ℝ) ≤ a l ∧ a l ≤ p.2 ∨ ¬ l < cl.length → ∃ cl' T, cl'.length = cl.length ∧ FanAboveInsideIn cl' a ∧ fanAboveInteriorGood fanAboveBetweenWide J (fanAboveInsideHighBox cl') [] T = true := fun p h g => by
    obtain ⟨cl', T, e, h⟩ := h a fun k hk => by
      rw [List.length_set] at hk
      rw [get _ k hk]
      split_ifs with i
      · subst i; exact g.resolve_right (not_not.2 hk)
      · exact ha k hk
    exact ⟨cl', T, by rw [e, List.length_set], h⟩
  by_cases hl : l < cl.length
  · rcases le_total (a l) m with g | g
    exacts [go _ h₁ (Or.inl ⟨(ha l hl).1, g⟩), go _ h₂ (Or.inl ⟨g, (ha l hl).2⟩)]
  · exact go _ h₁ (Or.inr hl)

/-- **Trees for all parts of a box.** -/
theorem FanAboveInsideHighDone.plan (hw : J.whole = false) (hN : J.N ≤ 4) : ∀ (P : FanAboveInsideHighPlan) {cl : List (ℕ × ℕ)}, fanAboveInsideHighAll J P cl = true → FanAboveInsideHighDone J cl
  | .tree n, cl, h => fun _ ha => ⟨cl, _, rfl, ha, fanAboveInsideHigh_good hw hN h⟩
  | .cut l m A B, cl, h => by
    simp only [fanAboveInsideHighAll, Bool.and_eq_true] at h
    exact .half l m (FanAboveInsideHighDone.plan hw hN A h.1) (FanAboveInsideHighDone.plan hw hN B h.2)

end Boxes

/-! ## The trees -/

section Trees

-- one theorem after the other, so that their runs do not need memory at the same time
set_option Elab.async false

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_low_same_1 : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (9, 12), (0, 16)] := .plan rfl (by decide) (.cut 4 8
  (.tree 0x10214110217110215110211a1401631e1b1972a180100512c118210100512812000051181100322c1300005128120010512c160141a3481010051411000411a12000051311010051512000417110100511a1601631e1b68200005011004141100317132011a1110041511100411a1501631e1b5e20000501972a2100410110010061010101301451971d110000611c1200001621c1110001611c1204100621c1100321c1100001621c160118f3c18e18d2f1ad12000000001a032000051011110120004101301451971d35100002000001b02000051012001006101402005101301451971d111000611c110100511c111000511c1171200611c140118f3c18e18d2f1bc200000000001b020000510110031010101301451971d19a100200000190318102040181aa10004000001a029a10004000001a0111010101201451971d3184e10004000001a02c2e)
  (.cut 5 8
    (.cut 2 8
      (.cut 4 12
        (.tree 0x10110004101201451971d318111011000051010101202101401451971d31823002525110004151200311b1200311a1401631e1b1972a39840002000001a029f30002060201310122031010101301451971d3181ee200200000190200010614110001061712000006151200000611a1401631e1b1972a200001610101012200006101301451971d3181aa200000601202000118141300200001814130000000181412001000118118112000000181411010000711812000000018118170141a36d3c5b12020001181110121210000001812112000000181112101000018121100100011811a10131210000001811e1180163793c1881b2e20000503b200000071010101201451971d3185a2000006042200061010101201451971d3183c14002000001a05a20000000001a020224101010120014101301451971d31818c14002020001a020031010101201451971d3181c2000006019a22000000001a010020007101310000171011002000712813100011712812000000712c1101011612c160141a34830204118110020007101011a11002000715110101161711102011711a1601631e1b6c20000503020411811020006101120115151100000611a1210015131102000615111011517112011511a11801631e1b38200301202051011200051511011413110000511b12011411a1501631e1b18200301972a200310120004101112101301451971d3181982000006001012003101201451971d3182a200000601000016131300000611812000206151011b1200001611a1501631e1b1972a01012000006101201451971d3181c8200000600101200205101201451971d3184c20000060010120204101201451971d318382000006001012203101201451971d3181c200000603820206e4020402c2e)
        (.tree 0x10130211c12021281102118140141a318393b749100310130004128110204101100322c10118110031281012c170141a348300321811003151100311b111004151100311a1501631e1b4e200301972a01011003101202101301451971d31829e1004000001902c5e200040302118120211b1312119122211a1401631e1b1972a010120210121101301451971d3181be200000602c1a93000020201902e))
      (.tree 0x2112c101013111c121128140141a318393b749010121101201451971d3182c5e2000402e))
    (.cut 3 12
      (.cut 4 12
        (.tree 0x10110004101201451971d318111011000051010101202101401451971d31823002525110004151200311b1200311a1401631e1b1972a39840002000001a029f30002060201310122031010101301451971d3181ee200200000190200010614110001061712000006151200000611a1401631e1b1972a200001610101012200006101301451971d3181aa200000601202000118141300200001814130000000181412001000118118112000000181411010000711812000000018118170141a36d3c5b12020001181110121210000001812112000000181112101000018121100100011811a10131210000001811e1180163793c1881b2e20000503b200000071010101201451971d3185a2000006042200061010101201451971d3183c14002000001a05a20000000001a020224101010120014101301451971d31818c14002020001a020031010101201451971d3181c2000006019a22000000001a010020007101310000171011002000712813100011712812000000712c1101011612c160141a34830204118110020007101011a11002000715110101161711102011711a1601631e1b6c20000503020411811020006101120115151100000611a1210015131102000615111011517112011511a11801631e1b38200301202051011200051511011413110000511b12011411a1501631e1b18200301972a200310120004101112101301451971d3181982000006001012003101201451971d3182a200000601000016131300000611812000206151011b1200001611a1501631e1b1972a01012000006101201451971d3181c8200000600101200205101201451971d3184c20000060010120204101201451971d318382000006001012203101201451971d3181c200000603820206e4020402c2e)
        (.tree 0x10130211c12021281102118140141a318393b749100310130004128110204101100322c10118110031281012c170141a348300321811003151100311b111004151100311a1501631e1b4e200301972a01011003101202101301451971d31829e1004000001902c5e200040302118120211b1312119122211a1401631e1b1972a010120210121101301451971d3181be200000602c1a93000020201902e))
      (.cut 6 10
        (.tree 0x30211c12021281102118130141a318393b749100310130004128101181100322c110031281012c160141a348300321811003151100311b111004151100311a1501631e1b4e200301972a01011003101202101301451971d31829e1004000001902c5e200040010121101201451971d3182c1a93000020201902e)
        (.cut 4 12
          (.tree 0x10110004101201451971d318111011000051010101202101401451971d31823002525110004151200311b1200311a1401631e1b1972a39840002000001a029f30002060201310122031010101301451971d3181ee200200000190200010614110001061712000006151200000611a1401631e1b1972a200001610101012200006101301451971d3181aa200000601202000118141300200001814130000000181412001000118118112000000181411010000711812000000018118170141a36d3c5b12020001181110121210000001812112000000181112101000018121100100011811a10131210000001811e1180163793c1881b2e20000503b200000071010101201451971d3185a2000006042200061010101201451971d3183c14002000001a05a20000000001a020224101010120014101301451971d31818c14002020001a020031010101201451971d3181c2000006019a22000000001a010020007101310000171011002000712813100011712812000000712c1101011612c160141a34830204118110020007101011a11002000715110101161711102011711a1601631e1b6c20000503020411811020006101120115151100000611a1210015131102000615111011517112011511a11801631e1b38200301202051011200051511011413110000511b12011411a1501631e1b18200301972a200310120004101112101301451971d3181982000006001012003101201451971d3182a200000601000016131300000611812000206151011b1200001611a1501631e1b1972a01012000006101201451971d3181c8200000600101200205101201451971d3184c20000060010120204101201451971d318382000006001012203101201451971d3181c200000603820206e4020402c2e)
          (.tree 0x10130211c12021281102118140141a318393b749100310130004128110204101100322c10118110031281012c170141a348300321811003151100311b111004151100311a1501631e1b4e200301972a01011003101202101301451971d31829e1004000001902c5e200040302118120211b1312119122211a1401631e1b1972a010120210121101301451971d3181be200000602c1a93000020201902e)))))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_low_same_2 : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (12, 14), (0, 16)] := .plan rfl (by decide) (.cut 4 8
  (.cut 2 8
    (.cut 3 8
      (.cut 5 8
        (.tree 0x101101451971d3182c2e)
        (.tree 0x102141013112211a1301631e1b1972a4000412c11100410120014118130024128140141a348100100610120000511812100006101200010612c1210002612811113118160141a348100100610110000511a1100005101201025171210102611a1501631e1b58200005010100510101310151102311a1401631e1b18820200501aa20200501972a20000510110001513120002515120002511a12111b1501631e1b1972a0101200005101200025101301451971d3181ae20000060010111004201201451971d3185e10004000001a049820004000001a029810004000001a02c1223101302310120131181120312811021181200312c160141a3481223101011a112031511021710151120311a1601631e1b3e20000501972a2021010101201451971d3184e200000602c2c2000000001902e))
      (.cut 5 8
        (.tree 0x110311c1011813003101201311813023128150141a31839110311c1111310110211e122111311d101314103221311311d1701631f3a1b3c20000503b7491022010101201451971d3182c1da10000600019030231013003101120310110211811203128150141a318391203101102121120311d1300310120211f1501631f3a1b620000503b7492221010101201451971d3182c2c1000020001902c2000000001902e)
        (.cut 7 8
          (.cut 1 8
            (.cut 4 4
              (.cut 2 4
                (.cut 5 12
                  (.tree 0x3111c12111d111121011f1401631f3a1b3b749010121101201451971d3182c5e2000402e)
                  (.tree 0x17120215112211a1301631e1b1972a1003101013101511023171102311a1501631e1b1972a100041411000415101711000411a1401631e1b1972a01510171011a1200005151211512111a1601631e1b1972a01012000051011100430111064301401451971d3181b10000020001a02ea10006000001a049820004000001a029810004000001a02c2221012021511021710151011b120211a1601631e1b1972a1112911010052291102005129110131291101312e1100312b11112e1701631e1993c321005141310005141220105118130141a36d3c281200050311005141202105118132000514130141a36d10300512911302422911010151291100312b1101005129110100512e111000512e1701631e1992820000503c5a2000405b3b2110101011003151011a101710151100311a1701631e1b1972a2f30000020001a04e200000602c2c2000000001902e))
                (.tree 0x3111c12111d111121011f1401631f3a1b3b749202101202151122171011b122211a1501631e1b1972a010120210121101301451971d3181b8200000602c682000402e))
              (.tree 0x102141017112215112211a1401631e1b1972a110041014000412c130024128130141a3481010051013000051281200005118120010512c1300025128110102512c160141a348101005101013101011010151411023171102311a1601631e1b18c20200501aa20200501972a300041183421000415101711000411a1401631e1b1972a01011100430110004201301451971d3182ea10006000001a049820004000001a029810004000001a02c222101300442011000411811000412811000412c110212c160141a34810444201100311a1104042511040421a12103171501631e1b1ce4020050122310112031511021710151011b1120311a1601631e1b3e20000501972a2021010101201451971d3184e200000602c2c2000000001902e))
            (.tree 0x10214101711221512117112211a1501631e1b1972a110041014000412c130024128130141a3481010051013000051281300005101200005118120010512c110102512c160141a348101005101017110101514101011023171102311a1601631e1b18a20200501aa20200501972a100041411000415101711000411a121171501631e1b1972a010142100061011000410120100061012000006101501451971d10000511811000006118131002511813200053181320065318111118160147c3c5b6b3c20000000019001011100430111064301200005101401451971d1d11000020001a03182ea10006000001a049820004000001a029810004000001a02c1422011022011112110221d1102121011f1601631f3a1b010112210101281102118110212c1012c160141a318393932000503b7492c2000000001902e))
          (.tree 0x10217120215112211a1301631e1b1972a1003101013101011023171102311a1501631e1b1972a100141411000415110004171211711002411a1501631e1b1972a01012000051011100430111064301110005101110025101601451971d318100005171011a120000515121151401631e1b1972a5a20000000001a02ea10006000001a049820004000001a029810004000001a02c21101010101710151011a1501631e1b1972a2c2c2000000001902e))))
    (.tree 0x30211915210215110211a11221710171501631e1b1972a10300514302100315130004171102311a1101045251501631e1b1800100622c13000006128125202512821c2100310110000521811023128110000522c11102412c1180141a3481001006101100311a1210041715122006141311100611b1501631e1b18a202005028d11004721341a03000006128111020061181012c110210061012241006418115501512c118212100512c1102312c1180141a348011a1100100611b1100100610110200511a131030061181510303621a11102006131701631e1b18a202005022300524402017110101521a11102411a110105521b12304421911023171211511801631e1b18b2005612341906c200301972a41000512c1111181200015118120010512c1012c150141a348101000612811f0460065281300000610130000061281400100612c1182111181400010622c1012c1180141a348101000614110100061512111a10171101000611a1200000617121171211511801631e1b5a20000501aa20000501972a220045012201a45011000420101012006430121101601451971d3182ea10006000001a049820004000001a029810004000001a02c3002414c1102241012003411814010414812001411812030415c12001415c121131181210315c1190141a34810244101102241511022410122211a11422411a121131311043101210312b1012f11320412e11a01631e1b1be20200505c4213411813004410113211812003411811120414c120314118111211813000412812000415c1190141a34811244101102241281112131120311a120114131411011120412811020411a12111a110212b11020412e11b01631e1b18c20000505c2e200301111c12221012110120210121211c10101601451c31818e20000060697492c2000000001902e))
  (.tree 0x3022191017110211a112211b1401631e1b1972a2000051012230006128113000512c11000412812000051281101000612c110222c170141a34811000061011000411b111000261511010026171201002611a1501631e1b2d910001200001a0100311c13000412813002412811100412c1100005118130100512c111102512c170141a3481a8200000603000006118110200511a1200000611a1100311b1401631e1b12100512811210051013000051281100322c11220006118121102512c1323102612c170141a3481ac2000006060030062281100312c1200100622811100410110100061181220100612c160141a3482001006201011a110031191017110102511b110102515110102511a1701631e1b682001202121901aa20200506c200301972a41000512c11000412c1200015118120010512c1012c150141a348201000611913200053512111a1017111000511a12000051712115111002511a11801631e1b4001000712c11000006118132000007101100100071281012c12000001711813200002712814000014722c1180141a34850041007541100100071512111a110004171100100271511001000711a1220000271712111b11801631e1b6a20000503a2000401aa20000501972a110043011106430110004201010121101501451971d3182ea10006000001a049820004000001a029810004000001a02c12231013003411c1023000411c102201311811021181120312811030412c1110041281200312c110212c11a0141a34811224101100311a11120410110404251101041711040421a121031711300411b11801631e1b1ce4020050201025101201005151110005171011b121200511a1501631e1b22210130004128110212c1202128110000511811030412c110000512c11110412c1180141a34818a20000060102241011020410112031511000411a12103131102041511021710151120311a11901631e1b19a20200503e20000501972a1000151181200141181102311811003118130020511812021410118170147c3c5b6b0101202101200005101301451971d410000020001a031820260510120004101220205101200005101401451971d122311811001051012120411811111811023118114231181100311812020414101181190147c3c5b6b5c20000000001a031862020202101100321810101301451971d3187e12004020001a04e200000602c2c2000000001902e)) (by decide +kernel)

/-- `s` before the window, the heavy link on the side of `t` and at most `14/16`: `20` boxes. -/
theorem fanAboveInsideHigh_low_same : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (9, 14), (0, 16)] := .half 6 12 fanAboveInsideHigh_low_same_1 fanAboveInsideHigh_low_same_2

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_low_top_1 : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 16), (0, 8), (0, 8), (0, 16), (14, 16), (0, 16)] := .plan rfl (by decide) (.cut 2 8
  (.cut 5 8
    (.cut 1 8
      (.cut 7 8
        (.cut 4 4
          (.cut 2 4
            (.cut 5 4
              (.tree 0x2023101200311a120031012003151110317110215160162851973f01011103111201451971d3582000000018018200311a1200310120031511003131010150162851973f1003111020101201451971d319320000000190181300020602c11213120210120215120211a1010150162851973f112111020101201451971d32e120000000190182c191000020001902e)
              (.cut 3 4
                (.cut 0 8
                  (.cut 7 4
                    (.tree 0x322101212118120141a3186f7a12210111211111131301631f6f6e1b2a20000503b711217120210122211a1301631e1b1972a200310110131312003151202311a1401631e1b1972a1013111020101201451971d3181d3002000001901a1002000001902c191000020001902e)
                    (.tree 0x211010131201631f6f6e1b3b711217120210122211a1301631e1b1972a20231011013131202311a1301631e1b1972a2000410120004151100041312000411a1010150162851973f11014111020101201451971d37a20000000180181d3002000001901a1002000001902c191000020001902e))
                  (.tree 0x101101451971d3182c2e))
                (.cut 0 8
                  (.tree 0x612201202118120141a31839212201102101011f1301631f3a1b2c20000503b749113010101201451971d3182c1a919000020001902e)
                  (.tree 0x101101451971d3182c2e))))
            (.tree 0x101101451971d3182c2e))
          (.tree 0x101101451971d3182c2e))
        (.tree 0x312101102101202118130141a3183930131011003101200311813003128140141a318391013101100311d1011f1301631f3a1b4820000505c20000503b749010111101201451971d3182c493000020001902e))
      (.cut 4 4
        (.cut 7 8
          (.cut 2 4
            (.cut 5 4
              (.cut 3 4
                (.tree 0x411013422012114130141a3185a7d118220114221121131301631f5a7b1b6e40200503b73c20031011023131202311a1014140162851973f10231110101201451971d31e12000000019018200310110031312023151202311a12110150162851973f11231110101201451971d37a20000000180181b1002000001902c2e3a2020)
                (.cut 0 8
                  (.tree 0x411013422012114130141a3185a7d118220112210114221121131401631f5a7b1b6e40200503b73c211010101201451971d3182c2e382020)
                  (.tree 0x411012113121111301631f5a7b1b3b73c211010101201451971d3182c2e3a2020)))
              (.tree 0x10111231011103101101314110131181100314160141a3186f7a1023211112310110032010131401631f6f6e1b4c4000250102101102310130032011013141121311810118160141a3186f7a120320114232111023101202131401631f6f6e1b5840002501c200303b7211010101201451971d3182c181000000201902e))
            (.tree 0x101101451971d3182c2e))
          (.tree 0x2110111131010130162851973f0101202101201451971d310213120210101010151011a150162851973f382000000001901ec20000000180182c2e))
        (.cut 7 8
          (.tree 0x101101451971d3182c2e)
          (.tree 0x101101451971d3182c2e))))
    (.cut 7 8
      (.cut 1 8
        (.cut 4 4
          (.cut 2 4
            (.tree 0x120310120004101110041710151100311b12000411a1601631e1b3003201232041011100411813003228140141a3484e200000602021011003201011a101710151501631e1b19c40002501972a200311a113031310220031012003151230311911103131130317170162851973f1103111020101202101301451971d333200000001901801002000001902003101200311a11003131301631e1b1972a20004101011a121024131301631e1b1972a200005101200025101202101102131011a121101601631e1b1972a2002051010101200005101301451971d318210020000019019e200000604a100200000190200310111031312023101200311a12021013021181132313170162851973f11031110101202101301451971d361200000001901838200000607b10000020001a02c2e)
            (.tree 0x2221512021512021011021710151011b120211a1701631e1b1972a2021010101201451971d3187a200020602003101200311a110031312023101401631e1b1972a011a1200041014200415121024131401631e1b1972a12000521a110020521a116000521a112000551b1011a11100411b160162851973f01011440055312003101301451971d32ba190181a04000001b01819e200000604a1002000001900101202101201451971d31838200000607b10000020001a02c2e))
          (.tree 0x200141412000415110004171011b12000411a1501631e1b1972a200041010101201451971d31818a2000006020031010101201451971d3187e200000602021010101201451971d3187a20002060200310110031312023101200311a1401631e1b1972a20200061012000411a14200415112200511b1221025131501631e1b120005101204100071181103000071281201005118120101512c150141a348100200071012000411a11204200715112200511b1221025131501631e1b382003022020011a1120005101010114200515121024131501631e1b6820000501972a10020521a116000521a112000531a112000551b11100411b1200311a160162851973f01011440055312003101301451971d32ba190181a04000001b01819e200000604a100200000190202101101451971d31838200000607b10000020001a02c2e))
        (.cut 4 4
          (.cut 2 4
            (.cut 5 12
              (.cut 3 4
                (.tree 0x20210120215110213120211a1401631e1b1972a2003101202101200311a11103131120311b150162851973f110311101011203131301451971d31e120000000190187a200020602003101200311a1011b11023131401631e1b1972a20004101011b1210241314202411a1401631e1b1972a20000061011000016131210001611a1301631e1b1972a01011000051012000006101301451971d318188200000602000006101200002610120210110213120211a1501631e1b1972a010120002061012000006101301451971d31831002000001902bc24000000001a019e200000604a10020000019022000510111104131200241012200411a120210150162851973f01012020051012203101301451971d31a202020000510120000511a110110513120002510120210110132513160162851973f0101101105111202101301451971d37e200000201806c200000001801820200510110010513120002510120000511a120210150162851973f10010511110130511120004101301451971d33a20000000180010110304111201451971d31820000000180182c20000000019038200000607b10000020001a02c2e)
                (.cut 0 8
                  (.tree 0x202101102171015120211a1401631e1b1972a0101200310120004101301451971d31822004101010101310151011a1501631e1b1972a4820000000019020031012021010101301451971d3183820207a200020602003101200311a11023131301631e1b1972a20004101011b1210241314202411a1401631e1b1972a010120000510120004101301451971d318220020610120022510120210110213120211a121101601631e1b1972a01012000006101202005101301451971d3181a20204a20000000019019e200000604a100200000190010120031012203101301451971d318220041012202410120004101101041312000411a12021011032413170162851973f10104111010110304111301451971d32a20000000180182e20000000019038200000607b10000020001a02c2e)
                  (.tree 0x2021011021710151011b120211a1501631e1b1972a01012021012003101301451971d3182200410120004101111041312203101200041512000411a160162851973f10104111010110204131301451971d32c20000000180182c2000000001907a200020602003101200311a11023131301631e1b1972a20004101011b1210241314202411a1401631e1b1972a0101200005101200041012003101401451971d31820020510120210110213120211a121101501631e1b1972a3a20000000019019e200000604a100200000190010120031012203101301451971d318220041012000410110104131200241012000411a12021011032413170162851973f10104111010110304111301451971d32c20000000180182c20000000019038200000607b10000020001a02c2e)))
              (.tree 0x11a12021011021710151401631e1b1972a01012021012003101301451971d3182003101010101710151011a1501631e1b1972a382000000001907a2000206020210112213120211a12111b1401631e1b1972a2003101011a12123131301631e1b1972a1000410101010131011a121101501631e1b1972a010110004101211005101301451971d3220000611a1321000611a110000511b1011a1111000611b120000511a1101000611a11100411b11100411a1190162851973f0101100041012000006101301451971d3198200000601c8200000000001b0182930020000019019e200000604a1002000001907b10000020001a02c2e))
            (.tree 0x222151011a12021012021511021710151601631e1b1972a2021010101201451971d3187a20002060200310110231312023101200311a12111b1501631e1b1972a011a1200041014200415121024131401631e1b1972a0101200041012003101301451971d31819e200000604a1002000001900101202101201451971d31838200000607b10000020001a02c2e))
          (.tree 0x200141412000415110004171011b12000411a1501631e1b1972a200041010101201451971d3187e2000006020031010101201451971d3184e200000602021010101201451971d3187a20002060200310110031312023101200311a12111b1501631e1b1972a200041012000411a1420041512200411b121024131501631e1b1972a0101200041012003101301451971d31819e200000604a1002000001900101202101201451971d31838200000607b10000020001a02c2e)))
      (.tree 0x2021011021710151011b120211a1501631e1b1972a2003101010101710151011a1501631e1b1972a01012003101201451971d31871002000001907a20002060011a120031011003131301631e1b1972a20004101011b142004151210241314202411a1501631e1b1972a20000510120002510110213120211a12111b1501631e1b1972a0101200205101200005101301451971d318010020000019019e200000604a100200000190010120031012203101301451971d3182003101202310101011023131011a1501631e1b1972a3820000000019038200000607b10000020001a02c2e)))
  (.cut 5 8
    (.tree 0x101101451971d3182c2e)
    (.tree 0x20024151200141412000415110004171011b12000411a1601631e1b1972a200041010101201451971d3187e2000006020031010101201451971d3184e200000602021010101201451971d3187a20002060113005201300005201200041281100005118110001511c110001512c160141a3481040052011110051512000411a110031312111b1501631e1b6a10004000019010200510132200510140100511811020051281210005118130001511c121001512c170141a348102005101100313110200515110200511a12111b110202511a1601631e1b5c20000507e200000601972a140000621810210610061181022000411a10101420041512200411b121024131701631e1b210000611813000006101300000612812001006118110420061281201201612c160141a3484b12000501972a010112200061311220026131301451971d324000510120220007101201451971d32202000711a11100000711b1224000611a1110000611b12024000711a124000511b110000511a170162851973f1b8200000000001b03910004000180181ce10040000019020004101118000531a110020521a12212000551b110024521a111100531a11100411b1120018541b1200311a1190162851973f010114400553120031012023101401451971d32ba190181a04000001b01819e200000604a1002000001900101202101201451971d31838200000607b10000020001a02c2e))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_low_top_2 : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 8), (8, 12), (0, 4), (0, 8), (14, 16), (0, 16)] := .plan rfl (by decide) (.cut 1 8
  (.cut 7 8
    (.cut 2 4
      (.cut 0 8
        (.cut 5 4
          (.cut 1 4
            (.cut 4 2
              (.cut 7 4
                (.cut 2 2
                  (.cut 5 2
                    (.tree 0x22231512021011121710151011a150162851973f2000410101012003101301451971d32200026151200000610120000061511003006131200311a150162851973f2002051011010016121201451971d34a200000001802000026151130000613120162851973f2021011010016121201451971d348200000001801a2000402202028200040112121202101201451971d31a2000000018018010121101202101301451971d32203101200311a110031311013171015150162851973f010110031111013121301451971d31e200000001802c200000000190184f10000000201a02c2e)
                    (.tree 0x2223151202101112171211510151011a160162851973f2000410101012003101301451971d32200026151200000611a120000061511003006131300314150162851973f100100611101011003006111301451971d34a200000001802000026151130000613120162851973f010111200061111200006121301451971d348200000001801a2000402202028200040112121202101201451971d31a2000000018018010121101202101301451971d322031011103131202101200311a1015150162851973f01012000051011013121301451971d32200051011100051312000051012000411a1015150162851973f2a20000000019001011001412110004111301451971d318200000001801e200000001802c200000000190184f10000000201a02c2e))
                  (.tree 0x2223151202151121314111217121151011a160162851973f01012003101201451971d328200040112121202101201451971d31a2000000018018010121101201451971d3184f10000000201a02c2e))
                (.tree 0x2221511117121151011a140162851973f20031010101202101301451971d32002415111014141015130213120211a150162851973f2000251511300051313000414130162851973f0101112005111220005101301451971d34e200000001801a200040220202820004018010121101202101301451971d3102131202101011a1015140162851973f2c200000000190184f10000000201a02c2e))
              (.cut 7 4
                (.tree 0x101101451971d3182c2e)
                (.tree 0x101101451971d3182c2e)))
            (.cut 7 4
              (.tree 0x1114111151111711111a140162851973f010111221201451971d35810400000001a0182c2e)
              (.tree 0x11141111713201010151011a150162851973f010111221201451971d35810400000001a0182c2e)))
          (.cut 7 4
            (.cut 1 4
              (.cut 4 2
                (.tree 0x101211012003101301451971d3110315101511003171011a111231512117160162851973f4e20000000001a018102101010121101301451971d3181e10000040001a02c2110101010131011d1401631f3a1b3b7491c2000010201902e)
                (.tree 0x101101451971d3182c2e))
              (.tree 0x2021010101201451971d301012003101201451971d31003171111411115122031511111a1017160162851973f5a20000000001a062020102122020101201451971d3431042512003151102251200311a110217150162851973f200041010101201451971d33a20004021031212003101201451971d318200000001803aa1a0102000001a05810400000001a0182c2e))
            (.tree 0x111011111d10121011f1401631f3a1b3b749111010101112101301451971d3182c20031011121010101301451971d3182003101015120131313013101401631e1b1972a2a2000000001902c4c2000000001902a1000040001902e)))
        (.cut 5 4
          (.tree 0x1012003101201451971d321131512021012021511103171200315120211a160162851973f5e20000000001a00101102121201451971d32c2000000018020214120215122215120211a121217150162851973f0101102121201451971d31d10200000001a04e20000040180182c2e)
          (.cut 7 4
            (.cut 1 4
              (.cut 4 2
                (.tree 0x211010131011d1301631f3a1b3b7492021511121710151301631e1b1972a0101202101201451971d3181910000020001a02c1c1000020001902e)
                (.tree 0x211012111d1011f1301631f3a1b3b749010121101201451971d3182c1c1000020001902e))
              (.tree 0x211012111d1011f1301631f3a1b3b749010121101201451971d3182c1c1000020001902e))
            (.tree 0x211012111d10101011f1401631f3a1b3b749010121101201451971d3182c4c2000402e))))
      (.cut 5 4
        (.tree 0x112121200315110211b10101200311a10151100317170162851973f01011003121201451971d32e200000001801013151010120031412003151200311a10151100317170162851973f0101100312102201451971d35f30200000001a048102202020001b020215122215120211a121217140162851973f0101102121201451971d31b10200000001a04e20000040180182c2e)
        (.cut 0 8
          (.cut 7 4
            (.cut 1 4
              (.tree 0x21151111712111a1301631e1b1972a102118110211b120211a1112119140162851973f200314140231511013171202315140162851973f0101101312102201451971d31810200000001a06100400000001b0181b10002000001a02c2e)
              (.tree 0x101101451971d3182c2e))
            (.tree 0x2115101710151011a1401631e1b1972a010121101201451971d3183b10000020001a02c2e))
          (.tree 0x211012111d1011f1301631f3a1b3b749010121101201451971d3182c2c1000020001902e))))
    (.tree 0x11212101012003101301451971d31013118101011111b1011a10131015160162851973f3c2000000001902021191181431111b101312111a10151011a160162851973f6e222301030201b001012021012003101301451971d3100313101312003101011a1015150162851973f2c2000000001901021712021511111812115140162851973f5a20000000001a01a9100000020001b0182c2e))
  (.cut 7 8
    (.cut 2 4
      (.cut 0 8
        (.cut 5 4
          (.cut 7 4
            (.cut 1 12
              (.tree 0x101101451971d3182c2e)
              (.cut 4 2
                (.tree 0x21101202101201451971d3182c22210101010131011d1401631f3a1b3b7492e20000000019001012003101201451971d32421012203101222101111313113213120031012421510151132171011a11a0162851973f4a2000000001900101112111201451971d34820000020180182c3a20202e)
                (.tree 0x101101451971d3182c2e)))
            (.tree 0x101202101201451971d322210110213101010151011a150162851973f2e20000000019018211010101201451971d3182c20202c2e))
          (.tree 0x2110111121011d10101011f1501631f3a1b3b749010121101201451971d3182c1f1000000201902e))
        (.cut 5 4
          (.cut 7 4
            (.cut 1 12
              (.tree 0x211012111d10131301631f3a1b3b749010121101201451971d3182c2a1000020001902e)
              (.tree 0x211012003101200311d110031210131501631f3a1b211012123101102101110311810128150141a31839382000401422011121211113114221d1401631f3a1b6840002503b7492103101200310110131312003151200311a1100317160162851973f01011013111201451971d33c20000000180182023101212317120162851973f111311202010121101301451971d328320000000190182b3002000001902c51000020001902e))
            (.tree 0x101310101010131011d1401631f3a1b111310110210110212811103118140141a318392820004012220110221d10101011f1401631f3a1b7840200503b749010111101201451971d3182c7b3000020001902e))
          (.cut 7 4
            (.cut 1 12
              (.tree 0x211012111d1011f1301631f3a1b3b749010121101201451971d3182c1c1000020001902e)
              (.tree 0x21101200310111121200311d110211f1501631f3a1b212310110210111031181102128140141a318393820004012210114221d101012111f1401631f3a1b6840002503b74913031011330410111304141332041181330314150141a36d19b110205101102205101102215141100215141101005118150141a36d19b1102051011203121100215111401205121101005131501637919a1b2820000501a2101113101112121112311111131401637919a1b382001212001901919f20031011113131200311a1320314140162851973f111311202010121101301451971d328320000000190182b3002000001902c51000020001902e))
            (.tree 0x101202101201451971d3182221011117101512111a1401631e1b1972a3e2000000001900101202101201451971d318202101010101710151011a1501631e1b1972a382000000001903a200000602c2e))))
      (.tree 0x211012111d1111212111f1401631f3a1b3b749010121101201451971d3182c1c1000020001902e))
    (.tree 0x21101111310151011a140162851973f0101202101201451971d3102131013120210101010151011a160162851973f3820000000019029820000000180182c2e))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_low_top_3 : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 8), (8, 12), (0, 4), (8, 16), (14, 16), (0, 16)] := .plan rfl (by decide) (.cut 7 8
  (.cut 1 8
    (.tree 0x20020510120000515110000513101012111b120002511a1601631e1b1972a01012021012000051012000006101401451971d318202020610120211a120004101200041511010006131501631e1b1972a4c200000000190188200000600101202101220005101200005101401451971d3182022051012003101011a12003151101005131200005101601631e1b1972a4c2000000001906e2000006001511000417120211a12000415121151501631e1b1972a010121101202041012203101401451971d3181b10000020001a05c2000006020000510120000515110000513110002517120002511a1501631e1b1972a202310101012000200710122020061012020000710120000027101601451971d3182202002715120004151100100071712200411a1401631e1b1972a4e20000000001a02023101010120020061012000051012000026101501451971d3184c2000401982000006001012003101200241012020006101401451971d320001514120000515111200517120200511a1202000615120002511a112022511b12000411a1180162851973f18e20000000001a00101200310111200512111002512120024101501451971d31d10200000001a0184e200000602000410120004151011b1100241712002411a1501631e1b1972a20000510120000515110000513110002517120002511a1501631e1b1972a2000006101200000615110000061311000026171200002611a1501631e1b1972a015110000007171011a12000000715121151501631e1b1972a010120000007101211012000006101401451971d3181910000020001a01982000006019e200000601ae20000060220201820202c12210110210111212110211d1011f1501631f3a1b1021281322101212118120212c140141a318391912000503b7492c2000000001902e)
    (.cut 2 4
      (.cut 5 12
        (.cut 0 8
          (.tree 0x20204101200041511000413101012002411a1501631e1b1972a202005101200315110031310101202311a1501631e1b1972a010120000510120004101301451971d3182820206e2000006020004101200005101201451971d31822000510101010151100005131011a1501631e1b1972a482000000001900101200241012003101301451971d3183c20205c200000602000410120004151100041312002411a1401631e1b1972a222101010120004101301451971d3181982000006022210101012003101301451971d3184e200000601820202c21101010101310151011a1501631e1b1972a2c2c2000000001902e)
          (.tree 0x2000410120004151100041312002411a1401631e1b1972a202005101200315110031310101202311a1501631e1b1972a200005101202101200041012000006101401451971d3182002206101200310120031511001006131202311a1501631e1b1972a382000000001901c20206e2000006001511000417120211a1200041512111a1501631e1b1972a211010101202310120024101401451971d3181910000020001a05c200000602000410120004151011b1100241712002411a1501631e1b1972a010120004101200005101301451971d3182020051012003151101005131202311a1401631e1b1972a3c20000000019019820000060015110004171011a120004151401631e1b1972a0101200041012223101301451971d318510000020001a04e200000601820202c2110111121011f1301631f3a1b3b7492c2000000001902e))
        (.tree 0x20204101200041511000413101012111b12002411a1601631e1b1972a0101220005101200005101301451971d3182022051012003101011a12003151101005131200005101601631e1b1972a4a2000000001906e2000006001012200410120004101301451971d318010101511000413120211a1200041012111a1601631e1b1972a382000000001905c200000602000410120004151100041312002411a1401631e1b1972a010120004101200005101301451971d318202005101011a12003151101005131200005101501631e1b1972a3e2000000001901982000006001012220410120004101301451971d3180101015110004131011a120004101501631e1b1972a3a2000000001904e200000601820202c2110101710151011a1401631e1b1972a2c2c2000000001902e))
      (.tree 0x2000051011000051312000251512111b120002511a1501631e1b1972a102020614120004101100041310101200241512111b12002411a1701631e1b1972a01012000051012000026101301451971d31848200040188200000600101220005101200005101301451971d31820220510120031512003101011a1101005131200005101601631e1b1972a582000000001906e20000060222205151110015111011a11000415111004171501631e1b1972a01012023101200025101301451971d3183820004020000515120020511a110100517111020511b1200310120002511a110014111100041191180162851973f0101210065221022023101301451971d3310200000001a0182810004000001a05c20000060200041010101202241511002417122211b12002411a1601631e1b1972a01012000410120000007101301451971d318200020071012003101011a120031511000100713120000007101601631e1b1972a3c2000000001900101200000610120004101301451971d3184c20004020210120000510120004101301451971d31848200040198200000600101202205101200005101301451971d3220005101200041511110051312020051012002411a11222411b1200311a170162851973f3820000000019020000515110100517120000511a122200515120022515110200511b1222311a170162851973f01011010051212023101301451971d31d10200000001a06c20000000180184e200000601820202c2023101200315110031710151011b1200311a1601631e1b1972a0101200310120004101301451971d31810214141102041412021511021710151011b120211a1701631e1b1972a6a20000000001a05e20000060202310111031312003151202101200311a1202151130317170162851973f010111031211303121301451971d34820000000180183a200000602c2c2000000001902e)))
  (.tree 0x2203101200315110031311023171202311a1501631e1b1972a01012021012200410120004101401451971d3202041010101015111004131220041012023151202311b1200311a12111a1190162851973f38200000000190185c20000060220041012000415110004131100241712002411a1501631e1b1972a01012221012020051012002410121101200025101601451971d32020051511000151410151110005171220225151200241512022411b12000411a1180162851973f5e20000000001a0184e2000006020004151010110024171202311b12002411a1501631e1b1972a2000051510101100025171202311b120002511a1501631e1b1972a200000615101011000026171202311b1200002611a1501631e1b1972a0101202310120000000181012000006101401451971d3220000000191510151101000001817110100202181711000006171011a1202000001815120200202181512000006151200202611b11a0162851973f01012023101200000000191012000006101401451971d33a2000406c20000000001a001012023101200000001810120000027101401451971d32000000018151100000011814101511100000018171011a122000202181513000202717170162851973f6820000000001a03e20000060181982000006019e200000601ae20000060220201820202c21101010101710151401631e1b1972a2c2c2000000001902e)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_low_top_4 : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (8, 16), (8, 12), (0, 4), (0, 16), (14, 16), (0, 16)] := .plan rfl (by decide) (.cut 5 8
  (.tree 0x3203101210311c11111c1301451c3186912031012013121102311d1102311f1401631f3a1b3b38200307490101222101201451971d3182c28100002000190010121101201451971d3182c4e2000402e)
  (.cut 7 8
    (.tree 0x2020000714120000510120000511a1100005131200025151200002611b1601631e1b1972a200000201814120000000181512000000018101200000001811a11000000018131200000611b1601631e1b1972a01012000002018101200000021810120200000181012000026101501451971d31818e200000601a20202200206151011a11200016141200000615120002515110002517120002511a1701631e1b1972a19a20000000001a0010120000510120002510121101401451971d3181882000006001012000410121101301451971d3186e200000600101200310121101301451971d3185c20000060202005141200005101010120022515110002517122211b120002511a1701631e1b1972a01012000200710120200510120002510120200007101501451971d31822002007151011a12000006151120000171411000026171200002611a1601631e1b1972a18a20000000001a020210120031012000006101200022610121101501451971d31818a200000601982000006001012000410121101301451971d3184e20000060200041012202415110024171202311b12002411a1501631e1b1972a2000051410101202025151100025171202311b120002511a1601631e1b1972a010120000007101202000271012000051012020000710120202027101601451971d3181200001714120020261511000026171202311b1200002611a1501631e1b1972a5820000000001a020000007151011a1100000271712000002711a1401631e1b1972a010120000061012000000710121101401451971d3181810002000001a01982000006019e200000601ae20000060220201820202c30100514140100511811002051414100153181300005141410005148218260141a36d3c5b10000512110020511111032210131110311150163793c1881b18a202005010131012100451110031210131012150163793c1881b1cd12007412001a03b200241012000411a120004151100041711100411b1501631e1b1972a010120004101110041011103101401451971d318188200000605b30002000001a010004141112131133041191102131100041512021011000411a12021512303171190162851973f2203101102042210101301451971d34e10400000001a02100411812030411911100411b1210041191200311a12000411a11030417170162851973f01011010412110304121301451971d34c2000000018019c200000000001b0183a200000602c2c2000000001902e)
    (.tree 0x22031412003151010110231712111b1202311a1601631e1b1972a0101200310121101301451971d3185c20000060200005151010110002517122211b120002511a1501631e1b1972a010120200510120002510122000061012000026101501451971d320020061511000016141011a101511100006171220000615122215120000511b120000511a1190162851973f5e20000000001a0181982000006001012000410121101301451971d3184e200000602000415110024171202311b12002411a1401631e1b1972a2000051510101100025171202311b120002511a1501631e1b1972a200000615101011000026171202311b1200002611a1501631e1b1972a0101200000001810120000061012020000018101401451971d3200000001815101511010000018171011a1202000001815120002007151200000611b1200000611a1180162851973f5c20000000001a00101200000001810120000061012020000018101401451971d3110000001814101511010000018171011a1202000001815120231512020020218151200000611b1200000611a1190162851973f6e20000000001a038200000000190181982000006019e200000601ae20000060220201820202c2110101710151011a1401631e1b1972a2c2c2000000001902e))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_low_top_5 : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 16), (8, 12), (4, 8), (0, 16), (14, 16), (0, 16)] := .plan rfl (by decide) (.cut 5 8
  (.tree 0x101101451971d3182c2e)
  (.tree 0x3000051011200051012000051181300005128120000512c150141a3482000410110031181021400052012000411a120004151100041710151011b11801631e1b1d820004501972a200041010101201451971d3186e200000604010052010101201451971d311000511b11000411b1120105119120000511a12000411a1011a160162851973f1da200000000001b0710100631a1200020611a120210062210210104171410100631b1200000611a1100000611b11303251011a1190162851973f300100633152020067310101301451971d34d100200000001b0400100621a120100521b1200000611a155300556120000511a1300100631b1130100621a110000511b1011a1190162851973f100005101420100623150020065313101006101401451971d31c200000001801e9221103020001b01ae20000000180183fe5001a020401902021010101201451971d31818c20002060111010101201451971d3181ea402000602c2e)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_low_top_6 : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 16), (0, 12), (8, 16), (0, 16), (14, 16), (0, 16)] := .plan rfl (by decide) (.tree 0x3122181332219111211a111211b1401631e1b1972a203311911013151101311a1103317110331510171601631e1b1972a200005128110000061012000300001911813000300001911c1021000400011912c11000000001912c11000100001912811100200011912c1180141a3483c8005a800000191183c843bf0310003000119251100200001811b1101000001811a10101100400041821a110002517121151011a11901631e1b1cc200141200190500100001811820210000511811000000018128120000512812000001018218110030001181181100000001812c1100000011812c1180141a3481b932000503000000710110000511811020000712812000000711812030001711813000001711c12021000712c170141a3485f12000501972a12000000181413210000018141100000071181220010001811812000000018118150141a36d3c5b302100002191411020000001914130210000019141100000071181300000000191412011000001911813000000021914170141a36d3c5b200100071212030410001920110002000019111201000000191211100000713110001511f1230002612170163793c1881b4a20000507c20000503b0101100002610120000007101202000071011000006101501451971d3183e10002000001a02be40002060200005101010121101301451971d3181882000006011000511c11c1000512c2182192033521c102300005128140010521811004412c118220000512c170141a34821001512915211002514111000514101312111a1200005131110341712111b111003511a11901631e1b6c20000501972a1db24005040001a02be11004020001a02ca1004000001901200412813000412812000412c1100312c140141a348300025101200005118110200512812030051181300005128120000512c1100312c170141a34810202510110200510110200515110031710151011b110200511a1701631e1b7a20000501ac20000501972a20000510120031010101301451971d20000061010101102005131301451971d102241181111181300441181100041181101202611b1101200611b160147c3c5b6b1a200000001806a20200000001a03180101200310120004101301451971d3184c12000020001a0782000006012014118111114118111118131304118110214118150147c3c5b6b010120210120004101301451971d6c200040202101010110031181301451971d1d10002000001a03184e200000602c2000000001902c2e) (by decide +kernel)

/-- `s` before the window, the heavy link on the side of `t` and at least `14/16`, link `3` at most `12/16`: `77` boxes. -/
theorem fanAboveInsideHigh_low_top : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 16), (0, 12), (0, 16), (0, 16), (14, 16), (0, 16)] := .half 4 8 (.half 3 8 fanAboveInsideHigh_low_top_1 (.half 4 4 (.half 2 8 (.half 5 8 fanAboveInsideHigh_low_top_2 fanAboveInsideHigh_low_top_3) fanAboveInsideHigh_low_top_4) fanAboveInsideHigh_low_top_5)) fanAboveInsideHigh_low_top_6

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_low_other_1 : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 8), (9, 16)] := .plan rfl (by decide) (.cut 7 12
  (.tree 0x101101451971d3182c2e)
  (.tree 0x10111101201451971d32021010101201451971d310316a101691100316c1100316a1110316a1518d13c1aa1a97e4b01012003101201451971d2ee2000000018049a2000000000001c0358b30000020180182c2e)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_low_other_2 : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 8), (0, 8), (8, 16), (9, 16)] := .plan rfl (by decide) (.cut 2 8
  (.cut 7 12
    (.cut 1 8
      (.cut 3 8
        (.cut 4 4
          (.cut 2 4
            (.tree 0x202101102171015120211a1401631e1b1972a01012003101201451971d32003101010111031310151011a150162851973f38200000000190184e2000006020210120215111213121211a1401631e1b1972a20031010101201451971d320031012013101102131011a140162851973f2c200000000190185e200000601ef30000020001a02c2e)
            (.tree 0x101101451971d3182c2e))
          (.tree 0x101101451971d3182c2e))
        (.cut 2 4
          (.cut 4 4
            (.tree 0x202101102171015120211a1401631e1b1972a200315101710151301631e1b1972a2000410101010131011a110031710151601631e1b1972a0151120005171200005151011a121004171501631e1b1972a010120000510120004101301451971d3181b10000020001a02f1002000001901a10000020001a04e2000006020210120215111213121211a1401631e1b1972a010120031012013101301451971d32003101110313122031010151011a111213160162851973f2c200000000190185e200000601ef30000020001a02c2e)
            (.cut 5 4
              (.tree 0x211012111d111121011f1401631f3a1b3b749010121101201451971d3182c682000402e)
              (.tree 0x21215120210120215110217120211a1501631e1b1972a302005128110141a34830020061281200100612c13000006128130141a3481002006151100000615120004171100000611a1401631e1b5a20000501982020050120041511000415101711000411a1401631e1b2e120000601972a01012003101201451971d3181a10000020001a04e20000060010111101201451971d3181ef30000020001a02c2e)))
          (.cut 4 4
            (.tree 0x212151102171015120211a1401631e1b1972a200315101710151301631e1b1972a20014151101141710131212151200041512000411a11110417170162851973f20002535110001531121227121215101511103171011a170162851973f0101100005101201451971d32a10000040001a018e20000000180181a10000020001a04e20000060010111101201451971d3181ef30000020001a02c2e)
            (.tree 0x21215120210120215110217120211a1501631e1b1972a302005128120100512c120141a34820031512000000715101511003171100005151011a12000000711a1701631e1b2300000712811200000712c120141a3485a20000000001a03300002001912811200001001912c1210000001812c13000000018128140141a34810000061511001002001915110010000019151100000001811b1100000611a1120000000191711001000001911a1701631e1b282101000020018151100000001815110000007171100000001811a1401631e1b4e2000050100000611a110020061512100000715110000061512001006171100200071712100000711a1701631e1b2912000000001a05a20000501982020050120041511000415101711000411a1401631e1b2e120000601972a01012003101201451971d3181a10000020001a04e20000060010111101201451971d3181ef30000020001a02c2e))))
      (.cut 3 8
        (.cut 4 4
          (.cut 2 4
            (.tree 0x202101102171015120211a1401631e1b1972a01012003101201451971d3200310101011021310151011a150162851973f3a200000000190184e2000006020210120215111213121211a1401631e1b1972a200041010101201451971d3220041011110413120204101200311a140162851973f58200000000190010120004101201451971d320004101010120014101102131011a150162851973f382000000001901ca20000000180185e200000601ef30000020001a02c2e)
            (.tree 0x101101451971d3182c2e))
          (.tree 0x101101451971d3182c2e))
        (.cut 2 4
          (.cut 4 4
            (.tree 0x202101102171015120211a1401631e1b1972a200315101710151301631e1b1972a010120031012000410122004101401451971d320004101010110104131202041010151011a1110317170162851973f38200000000190181a10000020001a04e2000006020210120215111213121211a1401631e1b1972a0101200005101200015101301451971d3200205101202141110105131200041512000411a1101041311011413170162851973f4a2000000001900101200005101200015101301451971d320000510101011001051311021312002051010151011a1202101112131190162851973f3a2000000001901ee200000001802100411810101100311b1011a1200311a1201311a160162851973f20004101010111101301451971d32e20201ae200000000001b0185e200000601ef30000020001a02c2e)
            (.cut 5 4
              (.cut 3 12
                (.tree 0x101101451971d3182c2e)
                (.tree 0x3111c12111d111121011f1401631f3a1b3b749010121101201451971d3182c5e2000402e))
              (.tree 0x21215120210120215110217120211a1501631e1b1972a302005128110141a34830020061281200100612c13000006128130141a348100200615120010061711000006151100000611a1401631e1b5a20000501982020050120041511000415101711000411a1401631e1b2e120000601972a01012003101201451971d3181a10000020001a04e20000060010111101201451971d3181ef30000020001a02c2e)))
          (.cut 4 4
            (.tree 0x202101102171015120211a1401631e1b1972a200315101710151301631e1b1972a20004151101041710151011a120204151110317160162851973f010120004101201451971d32910000020001a0181a10000020001a04e20000060010111101201451971d3181ef30000020001a02c2e)
            (.tree 0x21215120210120215110217120211a1501631e1b1972a302005128120100512c120141a34830000200181281100100612811000100712c1300000072281100000612c11010000018128160141a34852000200181517200000018151100000001815170200000181511000006171501631e1b48200005010002007151100000072511000000721a11000006171401631e1b1a8400205010000062511001006251100100621a112004151100000621a110004171601631e1b1fc12000422001a01982020050120041511000415101711000411a1401631e1b2e120000601972a01012003101201451971d3181a10000020001a04e20000060010111101201451971d3181ef30000020001a02c2e)))))
    (.tree 0x1221013021012121181102101302128150141a3183910231013003101200311813003128140141a318391023101100311d1100310111131210101011f1601631f3a1b5e200005018e20020503b749010121101201451971d3182c2b1000020201902e))
  (.cut 7 12
    (.tree 0x302101122101302128122212c140141a3183913211c11112112211d12111f1401631f3a1b4c20000503b749010121101201451971d3182c4e2000402e)
    (.tree 0x3111c12111d1111212111f1401631f3a1b3b7493003101120310112031281220312c140141a31839130311c1102121120311d120211f1401631f3a1b5a20000503b7490101202101201451971d3182c4a2000405a2000402e))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_low_other_3 : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 8), (8, 16), (8, 16), (9, 12)] := .plan rfl (by decide) (.cut 2 8
  (.tree 0x2423152421021710151011b120211a1501631e1b1972a010120031012203101301451971d31841002020001900101200041012203101200310122004101501451971d3183020006128130220061281201000612c130000061281221010612c1201200612c160141a3481220006151100000615110004171100000611a1401631e1b4c20000501972a200310101012000051012203101401451971d318282000406c20000000001a01100151510151201041711010411b11000411a1501631e1b1200410113031512813030412812030412c121000512c150141a3485c20004010201524110001524101710151011a1501631e1b10200510110000510130200510130000510130100511c1200105118160141a3482912000501cc220200601972a3a2000000001904e20000060100310110213120215120211a101411111b1601631e1b1972a0101240310122031012413101401451971d3187c100400000190010120031012021012013101401451971d3183012006101301000610120010061181301000612811000412c150141a348100200610110000061011000006151103000611a1210005171501631e1b68200005010200510113000511a11000417110004151401631e1b2c2000050191012006101100041011114120131011010006151100000611a11000151311111a11801631e1b3040052011300006201101105118121000061181530001621c150141a34828210101015141124005201013112000525110000521a10141601631e1b1de400025019181002006072a382000000001905e200000601ef30000020001a02c2e)
  (.tree 0x2121512121412021511021710151011b120211a1701631e1b1972a3013006128110000061281401300622c160110062281201010612c150141a348100200615130000511a1100000615121000517112000511b1102000611a1601631e1b3e2000050102005151011a110000515110004171401631e1b2a20000501920100512c1300005128120010512c130141a348200315110000515101710151011a1501631e1b1bc2020050192bc20000004001a072a01012021012003101301451971d3182910000020001a04e200000602003101100313120031511111b1201311a1501631e1b1972a01012003101201310111101401451971d31818e200000600101202101212101301451971d3185e200000601ef30000020001a02c2e)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_low_other_4 : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 16), (0, 8), (0, 8), (8, 16), (8, 16), (12, 16)] := .plan rfl (by decide) (.tree 0x2121411021710151011b120211a1501631e1b1972a01012021012003101301451971d31810131411114101710151011a1501631e1b1972a382000000001906c20000060010120210120004101301451971d32200411a11000411b12000411a1011b120211b12111b1011a120211a1180162851973f1ee200000000001b02020411a1011a11120411b1220311b12220411a1220311a1222311b170162851973f010120210120004101301451971d37100002000001b01ac20000060181020410131204101310041012010411811000412813001411c12001412c170141a3481020410110004101011a122004131100041512111b1601631e1b4a20000501912031013223101122131011a1401631e1b191e2003072a3c2000000001907d10000020001a02c2e) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_low_other_5 : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 16), (8, 12), (0, 8), (8, 16), (8, 16), (12, 16)] := .plan rfl (by decide) (.cut 4 4
  (.cut 5 12
    (.cut 6 12
      (.tree 0x101101451971d3182c2e)
      (.cut 2 8
        (.tree 0x11d10101011f1301631f3a1b3b7492e)
        (.tree 0x23240130211c102102128111212c110212c150141a3183921240110211d1011f1011e1401631f3a1b1be40200503b31201200311c11111c1201311c1401451c1100410111024101111011101410101015012d292f31201011c1400142012000411c11111c1501451c5a200000601fa200000020001b03120120210120211c11111c1401451c2e200000603186919d320307492e)))
    (.cut 2 8
      (.tree 0x11d10101011f1011e1401631f3a1b3b7492e)
      (.tree 0x211011117101512111a1401631e1b1972a211010101202101301451971d32021512111a111217101512221512111b1011a170162851973f5e20000000001a0186e200000602c2e)))
  (.cut 6 12
    (.cut 2 8
      (.tree 0x211011117101512111a1401631e1b1972a211010101201451971d3187a200000602c2e)
      (.cut 1 8
        (.tree 0x10121101201451971d3101311811013119120211b11111b12111a1011b1011a170162851973f20031010101201451971d36e200000601013128110131291012f1013b11112b12112a1012a170161a83c18e18d1b22031010101201451971d36a20000060620201fe200000020001b0182c2e)
        (.tree 0x1111c121118131128130141a3183901011100412c110031011000414110212c150141a311004128120100061014025006128302110041281024210051281021010412816214e4b4601006301100310130010061181201005128110101061181300011614112212c170141a58200302100051412001006128120141a110041281112042281121010612813214e4b4cc2000000000001c0282020368d3020000018018393100421d11c2330311c10212031311110411e1401631f3a1b30000511c121000511e16330411c10210211f12203121501631f3a1b2010306201101000610110122061013214e4b1000410121001061011001051010128101181211205118160141a61001201212001c031839382000406c200302bc20006220019010211c10201211111d1011f1401631f3a1b3ea22000422001a05c20000503b7492e)))
    (.cut 5 12
      (.tree 0x1012110120024101301451971d320004101202101200315120211a11010413122031511103131102171211311b1200311a11a0162851973f4a20000000019020031012021010101110313120215110213110217111211b1011a1190162851973f2c20000000019001012110120024101301451971d3110041711021312003151200041510151011a160162851973f5820000000001a021101010120004101301451971d3100041181100041191011a11000411b140162851973f1de202000000001b01a8200000001801ea200000001801111b12111a120162851973f19c200000000001b0182c2e)
      (.tree 0x110311c131031012003118130031281210312c150141a318391000010711c13000030710120000107118120000007128110200512c150141a318391000010711c1200030611e1301001071314010000711e1401631f3a1b4a2000050100010611c13100106131410000611e1301631f3a1b3c200005010020511c1021003101110311d110211f1200311e1501631f3a1b4ac22000422001a0100041011010411d110211f12000411e1401631f3a1b2e20000504e200005010200511c13000051012001051181300105128120000512c150141a3183910200511c110010510110000511d1011f120010511e1501631f3a1b4c20000501200411c1101041011000411d1011f12010411e1501631f3a1b4a20000501220251181101001612c110202512c1101241281100202612c150141a31100018624a12100026118e1210012614a111000186218e1202200614b12102026118e1102200614a112214b12010136118f12023118f11010106118e11b016283d1c8200000000001b0100041281300041281112101100125118110002512c110202512c11010412c170141a34e100004000001b01839101041011200411d1200312112211f1401631f3a1b19a20200501a20202210111011111d1011f12111e1401631f3a1b2820000503b7492e)))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_low_other_6 : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 16), (12, 16), (0, 8), (8, 16), (8, 16), (12, 16)] := .plan rfl (by decide) (.cut 4 4
  (.cut 2 8
    (.tree 0x3111d1111011111f1011e1401631f3a1b2003101011d1102101011f1401631f3a1b20104101100141012001411812011412812200412c150141a31839100041011200411d1200311f13011411e1401631f3a1b3c20000506202010210110211d1011f1301631f3a1b6e202005022103b7492e)
    (.cut 1 8
      (.cut 2 12
        (.cut 5 12
          (.cut 0 8
            (.cut 6 12
              (.tree 0x101101451971d3182c2e)
              (.tree 0x101011d1011f1301631f3a1b3b7492e))
            (.cut 6 12
              (.tree 0x101101451971d3182c2e)
              (.tree 0x101011d1011f1301631f3a1b3b7492e)))
          (.tree 0x101011d1011f1011e1401631f3a1b3b7492e))
        (.tree 0x10224101710151011a1401631e1b1972a0101102101201451971d3181c931004020201a0010121101201451971d3187f10002000001a02c2e))
      (.cut 2 12
        (.cut 5 12
          (.cut 0 8
            (.cut 6 12
              (.tree 0x4101800672013040026228141018002720121018000722814214e4b1001001710113003510110200061181130005128140141a4e20030313001510110200061181400141181130005128140141a318cc200400000001b0183910000510110001511d12000411f1301631f3a1b48200301001410120131211001411d11111f1401631f3a1b38200005010031012121211111f1300311d1401631f3a1b182000050102101111211111f130211d1401631f3a1b220000501003201011d111211f111211e1401631f3a1b310100612811022006101112200610110120161281120200612815214e4b12004101200001610111014128110200512c140141a29a20000000180122005118111014128120141a2f1200000000001c031839300105101110015101220041181300115128140141a3183911000510122200512151200511d141200511f1401631f3a1b3c20000504e200304f300205011210110211d11111f1301631f3a1b3e2003022103b7492e)
              (.tree 0x101011d1011f1301631f3a1b3b7492e))
            (.tree 0x3100051011000051012000051181310005128120000512c150141a3183910000062011300410120031181130041281200312c150141a3183910000062012003121200300611d1200400611f1401631f3a1b31000400001903c2000050100041011000411d11000411f1301631f3a1b48200301003101202121100311d1011f1401631f3a1b38200005010210121121011f130211d1401631f3a1b182000050111010121011f13111d1401631f3a1b220000503b7492e))
          (.tree 0x101011d1011f1011e1401631f3a1b3b7492e))
        (.cut 5 12
          (.cut 0 8
            (.cut 6 12
              (.tree 0x11840002720111820000722812010000712813214e4b31300002712c102310003610131000061281200001612c140141a31d8a200600000001b0183910240037101100200071011002001712813214e4b1300151012001000710113000512812001412c140141a5a1000200000001c0318393a200005010000510110001511d12000411f1301631f3a1b48200301001411c120131211001411d11111f1401631f3a1b38200005010031012121211111f1300311d1401631f3a1b182000050102101111211111f130211d1401631f3a1b22000050100321c10121011d1011f1401631f3a1b12200510110101510110200512813214e4b20000511c11200410120200511811101412811001412c150141a781000200000001c03183911000510130010510130011512811200412c140141a3183911001510122200512151200511d141200511f1401631f3a1b3a20000504e200304f300205011210110211d11111f1301631f3a1b3e2003022103b7492e)
              (.tree 0x11c1011d1011f1011e1401631f3a1b3b7492e))
            (.tree 0x10000511c13100051012000051181310005128120000512c150141a31839100000621c11300410120031181130041281200312c150141a31839100000621c12006006121200300611d1200400611f1401631f3a1b7a40020503c2000050100041011000411d11000411f1301631f3a1b4820030100311c1202121100311d1011f1401631f3a1b38200005010210121121011f130211d1401631f3a1b182000050111010121011f13111d1401631f3a1b220000503b7492e))
          (.tree 0x11c1011d1011f1011e1401631f3a1b3b7492e)))))
  (.cut 5 12
    (.cut 2 8
      (.tree 0x312101102101312128120212c140141a3183930131011003101200311813013128140141a3183920100510120100511d120000511f1200311e1401631f3a1b501000620110000061012000006118120000061281012c150141a318391000006101100000611d1011f1200000611e1401631f3a1b3a20000502a200040110042011100411d1011f1201311e1401631f3a1b1ac204005048200005058200005031031011013101200311813103128140141a318391013101101311d11111f1210311e1401631f3a1b4e200005030031011103101200311813003128140141a318391303101202131200311e1301631f3a1b4c20000502200301c200303b7492e)
      (.cut 0 8
        (.cut 1 8
          (.cut 2 12
            (.cut 6 12
              (.cut 7 14
                (.tree 0x102101102128110212c130141a318391103101301312811112c130141a3183930014101101041013001412811112c140141a31839300205101100205101300205128111000512c140141a31839100000610110000061281100000612c130141a3183930000017101110000071013000001712811112c140141a31839110000071011100000711d11111f12000001711e1401631f3a1b2a20000503c200307e20200504820000505820000504e200301121013021281012c130141a3183911210111211d1011f120211e1401631f3a1b4e20000501c200303b7492e)
                (.tree 0x3103101201005128110010512c130141a1420410111200510111200512811010412814214e4b782000006010031013103101210041013103128110212c150141a281000200000001c0318391003101100311d110211f1210311e1401631f3a1b2e20000501103101301312811112c130141a3183930014101201010610120004118130014128140141a140025101140015128130001512811120006101112010612815214e4b6c2000006010104101300141012101051013001412812010412c120001512c160141a3aa2000000018031839101041011010411d110211f12001411e1401631f3a1b4820000505820000504e20030111011111d1011f1011e1401631f3a1b1c200303b7492e))
              (.tree 0x301041011000410120004118130104128110212c150141a3183930010510110000510120000512c12000051181300105128150141a3183910000510110000511d1011f120010511e1401631f3a1b3820000504820000501003101100311d1011f1210311e1401631f3a1b2e2000050110310130131012003118130131281210312c150141a3183930014101101041012000411813001412812010412c150141a31839101041011010411d110211f12001411e1401631f3a1b4820000505820000504e20030111011111d1011f1011e1401631f3a1b1c200303b7492e))
            (.cut 6 12
              (.tree 0x10211c131210121031012103128120212c150141a3142310130131281120312813214e4b32ff1020000018018391110110031181021112811112c140141a10024101101322811000412813214e4b1110120004101111281012c140141a38a200000001807bd41417022110181c0318392e20000501121013021281012c130141a3183921014101300310130031281012c140141a318391013101300310110101510130031281012c150141a33240251012124006101110200612811300006128112201512815214e4b3003101100100610130031281012c140141a4c2003031ef104000001801839220202100151011001411d1011f1200311e1401631f3a1b14000007201100000072011040002722813214e4b10000061011000002711811000001710110000061281100000612c150141a4ba1000400000001c0318391010006101121000611d1011f1200311e1401631f3a1b4a200304202010014128112004530130004101210141011100412c150141a11d000530111000512812214e4b4fb2001501a21a2341c0318392d10002504820000505820000504e200303b7492e)
              (.tree 0x1200411c1300141012200411813001412812000412c150141a318391200411c11000411d1011f12001411e1401631f3a1b3c20000501000411c1300141012000411813001412812200412c150141a318391000411c1200311f12001411e1301631f3a1b3a20000502202010211c1011f121211e1301631f3a1b2e200005011210130210120211813021281012c150141a3183930031011013101201312c1200311813003128150141a318391013101101311d11111f1200311e1401631f3a1b4820000505820000504e200303b7492e)))
          (.cut 2 12
            (.tree 0x11201111011114111118140141a3185a7d11111020121102111202131401631f5a7b1021010121011110212101315016319d18919c7820000000001a01b4ae22000402001a03b73c)
            (.tree 0x1114131101112141211181222118150141a3185a7d23214111210112211812111813114150141a319e1892c19a20000000021a010224130214102100314110211812003118150141a3185a7d2333141310314102102141102118140141a319e1892c19e20000000001a0110331120104211012120004131401631f5a7b2100411101312016319d18919c6820000000001a01021110211031112003121110313121121501631f5a7b3a10200501b1d840200504a20000503b73c)))
        (.cut 1 8
          (.cut 2 12
            (.cut 6 12
              (.tree 0x10031012100410131031281200312c140141a3142041013010412811200412813214e4b338910200000180183910020510110000510110000512811010412814214e4b1021012000051011021281012c140141a38c2000000018010210110004101102128110212c140141a2981000400000001c0318392e20000501103101301312811112c130141a3183930014101101041013001412811112c140141a3183930200307128110400207101104003071281211000612814214e4b210020610130020510120100207101300205128122100207128150141a2ca2000000018010020510130020510112002061181300205128111000512c150141a58c200200000001b03183910000510110000511d110211f12001411e1401631f3a1b7e20200504820000505820000504e200301121013021281012c130141a3183911210111211d1011f120211e1401631f3a1b4e20000501c200303b7492e)
              (.tree 0x31031011003101200311813103128110212c150141a318391003101100311d1011f1301631f3a1b2e200005030131011103101200311813013128140141a318391103101110311d110211f1201311e1401631f3a1b5820000504e20030111011111d1011f1011e1401631f3a1b1c200303b7492e))
            (.cut 6 12
              (.tree 0x102101210310121031281312128120212c150141a3142310130131281120312813214e4b32ff1020000018018392003128111101111281012c140141a200141012000411812013128120014128140141a130141011013101100312813214e4b2bc2000000000001c02bf10000200180318392e20000501121013021281012c130141a31839101310130031281012c130141a318393020036128110400261011040036128121100512814214e4b3002410121002510120100261013002412812210026128150141a2ca200000001801002412811002410112002511813002412811100412c150141a58c200200000001b031839100041011000411d1011f1200311e1401631f3a1b7e20200504820000505820000504e200303b7492e)
              (.tree 0x10211c13121012021181312128120212c150141a3183910211c1011f121211e1301631f3a1b2e200005030210111210120211813021281012c150141a3183911210111211d11111f120211e1401631f3a1b5820000504e200303b7492e)))
          (.cut 2 12
            (.tree 0x100042011010410120031181012811000412c150141a318391000006201100000610120100061281100000612c140141a318391000006201100000611d1011f11010411e1401631f3a1b1ca40200501000051013001051014100051181510105128120000512c150141a318391f120005018a40002501003101100311d1011f1210311e1401631f3a1b2e200005030131011103101200311813013128140141a3183930014101101041012000411813001412812010412c150141a31839101041011010411d110211f12001411e1401631f3a1b4820000505820000504e20030111011111d101211111f1401631f3a1b1c200303b7492e)
            (.tree 0x3121012001051012021181200105128131212811020412c160141a1018442011213128110120510111020512814214e4b3c200000603121011010411c12021181102128120212c150141a188c20400000001a010211c13121012021181220312c1312128120212c160141a2ae1200200000001c03183910211c10121011f1301631f3a1b2e20000503021011121012021181302128121212c150141a31839300310110131012003118130031281201312c150141a31839101310121121101311d11111f1401631f3a1b4820000505820000504e200303b7492e)))))
    (.tree 0x1000411c1301041012000411813000411c111118150141a3183910000511c1300105101200005118130000511c111118150141a31839100000611c113000007101200000611811300000712812000016118150141a3183910100007101220000071213010001710120000017131200015121501631f3a1b3820030100000611c120031211000016101111312000016121501631f3a1b3c20000504820000504a2000050100311c1011e1111312013121401631f3a1b2e2000050300310120031181311310111118140141a31839110310120212113131012121312013121501631f3a1b5c20000502a20030221321c133031012003118130031281210312c150141a31839221321c1102121110311d110211f1401631f3a1b4c20000502001421c1300041012010411813010412812000412c150141a318392001421c120031211000411d1011f12010411e1501631f3a1b4c2000050201321c10121100311d1011f1401631f3a1b3e200005042103ba40000000201a03b7492e))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_low_other_7 : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 16), (0, 16), (8, 16), (0, 16), (8, 16), (9, 16)] := .plan rfl (by decide) (.cut 7 12
  (.tree 0x10214151102041512010417121031711003151100311b11020411a1701631e1b100021611c160001542811020006101200000611811000206128120304118110200061281200000612c110212c1190141a3481000021711c11200006128111000511c110101061181200000071181100002071281103030611811002000712812000000712c1202010612c11a0141a3482000041724140100107171100002071511000020711a14002010717110020007101100311a1701631e1b6820000506e20000502001835441100311a11110413110011513120061535110020511a11000410110020511b11801631e1b4810000400001a0012000502413241120315121031710151011b1120311a1601631e1b5e20000501972a2021010101201451971d3184e20000060100321811100412813000411c12000412c140141a348300321811100411b1110041010131110041511100411a10141701631e1b1ac20000501972a01011003101201451971d318298400020602021010101201451971d3185e200000601ef30000020001a02c2e)
  (.tree 0x3111812111b1211512111a1401631e1b1972a211010101201451971d318188200000602c2e)) (by decide +kernel)

/-- `s` before the window, the heavy link on the other side: `67` boxes. -/
theorem fanAboveInsideHigh_low_other : FanAboveInsideHighDone (fanAboveBothLow 4) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (9, 16)] := .half 6 8 fanAboveInsideHigh_low_other_1 (.half 4 8 (.half 5 8 fanAboveInsideHigh_low_other_2 (.half 7 12 fanAboveInsideHigh_low_other_3 (.half 3 8 fanAboveInsideHigh_low_other_4 (.half 3 12 fanAboveInsideHigh_low_other_5 fanAboveInsideHigh_low_other_6)))) fanAboveInsideHigh_low_other_7)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_two_same_1 : FanAboveInsideHighDone (fanAboveBothOut 4 false 2) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (9, 12), (0, 16)] := .plan rfl (by decide) (.tree 0x104000071011020003710110200007101300000171014012d292f320100001810120100007101300200001811c11003000018101102000001811c11000000018101120000001811c1701451c100005101200000271012200000018101010120000007101501452b182101be2000006020003511c1210001610130001510121211c111101200001611c1601451c1a82000006010400061011020036101102000610130000161014012d292f100241011000410120100061011000051012100006101501452b1da200000602a200301100006101210180062011202006101100203610121040262011004006101100200610131000161011110119012d292f20123510120200511c1203311c1200101610110014101200001611c1601451c18e200000603013101200001611c12000001711c1301451c100400610110000061011002016101130000171014012d292f2ac200000000001b0320010071011000200711c112001007101100030071011000020711c1101100071011200000711c1701451c200102610120001007101102310110031012001006101102041012010006101701452b2c2101dc200000601cb300200000001b01c20030318121005101130000610113000061281341000612c11210051281101000612c120100512c170141a3481003002711811003000711812100051712000411a1102000615101512000411b1701631e1b112000610130002512812030000710110010007118111200061281120000612c160141a3484a2000402200301210251011000413112000511a11210051512115112000511b1100311a1701631e1b6c20000506c200005101200041011003101301452b10023511c101012001410110001511c1401451c6c20000000001a031819a20000060182003020031012021010101301452b103311c10101101311c121211c1401451c5c20000000001a03185c200000602c2e4a201000071011040000711c11000000711c1301451c320000610112000061011400006101112000071014012d292f3e200040210000610120000511c1201451c7820000060200100071011004000711c11000000711c1301451c3020006101102000610110000061011040006101110200071015012d292f382000401020410120100061012000411c1301451c7e200000605c200303000020018101300000001810110300200181011000020018101101000001810110100400181016012d292f300200611c110030061011010006101201000001811c1401451c6820000060300200611c1101000610110030061012100000711c1401451c4c2000006010302007101110020071011010400710130100007101101020071015012d292f2100100710130200511c11030051011100051012010000711c1501451c188200000601c2020200010071011000400711c11000000711c1301451c3002006101110200610110000061011004006101110020071015012d292f3e2000401203101200311c12001006101301451c188200000601820204e20030318110101610120000061181181000162181110101612811000152181200100612c160141a34814010062181021110016151110101610110100511a1100015231110001611a12100016131110101615101511100411a11a01631e1b7e20000506c100005101010110004101301452b31828a1004000221903121000714c1112000071381301000614c119602000715c2482301000615811200000711811011000714811200000715c1180141a348121000611c12301000712813010026128130000061281200000611811201006128110000512c130100061281200100612c1190141a35f1820201210006141012121200526121000061610131421000626112010061512100006171102317110031611a0163591b3e20000505c300020611c1320000611c1101000611c102011c1401451c01012000006101201005101301452b3e200040318198200000602ba42000000001a04c200303000411c1011c11020411c1301451c220041010101202101301452b2b10000020001a010212c1100310120211c1301451c482000000001903181c200000602c2e4a62103c) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_two_same_2 : FanAboveInsideHighDone (fanAboveBothOut 4 false 2) [(0, 16), (0, 16), (0, 8), (0, 16), (0, 8), (0, 8), (12, 16), (0, 16)] := .plan rfl (by decide) (.tree 0x11211912021211111b110213111212150164c291b011c1100311c1201451c31000051011012d292f200000610120031010101301452b100311c11000006101201451c3a2000000001901d100002000001b03200000610120031010101301452b100311c11000006101201451c3a2000000001904100051012100051012012d292f1c20004031aa242001052001b0410000022221a04a300204000001b02110101512111a1111311111b150162854f1bd10002000180182c2e4a3c) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_two_same_3 : FanAboveInsideHighDone (fanAboveBothOut 4 false 2) [(0, 16), (0, 16), (0, 8), (0, 8), (0, 8), (8, 16), (12, 16), (0, 8)] := .plan rfl (by decide) (.cut 1 8
  (.cut 2 4
    (.cut 4 4
      (.tree 0x1000051011000006101200100073013012d292f3102131110322110000107221100312130000307221013160164c291b5c2000000018011000061011000000720112000007101301451c31000000710101012000006101301452b35d3000000021901f100002022221b010000061012020011720111200007101301451c20000061012200000710101012200006101401452b1c2101000006101200005101201451c2e20000000019032102002022001b010004271421021311310442110031213022211000051610131100005221180164c291b200000610124201263010101100005101401452b21000061011000006101201451c2e20000002019034ad301000000221b058a600302022221b02000412110213130104221120312110004131110322160164c291b10004111101042012012d292f3182000000018029e402000001800101610311f11c2320323102100311c110211f11c2501451c3102112021000051012012d292f20000061010101200005101301452b100000071010101200005101301452b1020000710110000007201201451c5e4000000201903a2000000001901d100002000001b0330000510120100063012012d292f101000631c102210000611c1201451c6120002000001b01021120220100063012012d292f3010006101111000621c102201451c3d100002000001b01c20004031aa242001052001b0410000022221a04a300204000001b0200205101010120004101301452b30000061011102000710111100007101301451c200000610122000007101010120004101401452b1e21020000207101010120004101301452b1002030710110000107101201451c2e200000000190420204a20000000019032402051010101100005101301452b321101100021611b1100020611a1110002621b12111a1110000621a1101311b170162854f20000207101010111000007101301452b100010610110000107101201451c2e20000000019033c9302000000001b04be402000000001b028c200000000001b021101101311b12111a1200311a1011a150162854f1cc200000000001b020000061012200051012020006101102101401452b010113200061011200051011100006101401451c4a20000000019010004101100000071012012d292f20000061012200006101100100071010101401452b1ca100004000001b010004101100000071012012d292f210000071011000006101201451c19100002000001b02c2000000001903a21033012411a1011a11011411b130162854f1d8200000000001b00101310001611c10221000007101100000611c12010001721c102501451c20000061017110001730101013012d292f1da200000000001b0320000000181014203010318501380030103185012b00401041870101011031000118201601452b3010121300000019101201000000191011100000018101401451c1f00030103196012000000710101013012d292f1da200000000001b033e20000000019010000007101410000000192011000000018101301451c2e02b0401041919011000154011f01030103196013012d292f1ee200000000001b03100000001810140070207181b0171030103185010101401452b34d3000000021902c2101d10000022221a0100000472411000002727110004511b34221161100000071011113160164c291b2000000018101010110000007101301452b330401000019201100000000192011000000711c1301451c1000000001910101011100000018101301452b5d3000000201903382000000001904ab301000000221b0200000001810142182000618701010122000027101401452b65510004181011000000018101644010011811c1301451c2c200000000190320000000181014018200061870101012000026101401452b60510004181011000000018101201451c2c2000000001903182000401af101200000221b01bc81821106033161b001013c33201b61c1c1a02211004611c1301451c2000000710122000007101010130010047101401452b2100451011000000710111004511c1301451c2e2000000001901e210210000071011000006101201451c40010047201100442012012d292f1ec200000000001b010000061012b0021018771c70222010047101301451c20000061012200000710101013010046101401452b282102d1000002001901e20004035c34618030701a21b01ebc61820060191441b0220201bd10002000180182c2e4a3c)
      (.cut 5 12
        (.tree 0x1022311003121102121012140167f291b100321112033012012d292f329e40200000180102131020101201452b34a300204000001b001012003101201452b311231181111311b112211a130162855d1cc200000000001b020004101102101201452b36106431811001411b12111a13002411a140162855d1d8200000000001b021101111312111a1107331b3713340162854f1ebc61820060191441b0220201bd10002000180182c2e4a3c)
        (.tree 0x111013110121118130141a3185a2e4a7a11101013121121301631f5a2e4a6e1b2c20000503b)))
    (.tree 0x410000610131002520140001162011002354014012d292f42000531c1011c1210001621c1301451c7c20000000001a0310000062011001052011122013012d292f330010062311002006221301200612110101061312000006121013160164c291b2de400000002001b02ce200020001801300421a222203744211000427142110105331213005421100312130222112211b11000421b1192410005231220131100243211c0164c3192041861230242130064211812005321502000643202620255311181100543121300542120030522130021513130234534222001251313100253211c0167f218120063612181100647121200531a13192041861634222101063712213006461120030626110010511b1201000627142120012617113100263611b0164c4e4000000201902b100002122221b0291b58a600302022221b0100321112033012012d292f329e40200000180610311f11c2011c1100311c110211f11c2110311c1501451c3102112021000051012012d292f200000610120031010101200005101401452b1200006101100311c11000006101301451c382000000001901d100002000001b0320000061014103131026002052310220031010101101105101601452b210311f11c2360020623102100311c1100000610110010511c1501451c2c200000000190102112024100051012100051013012d292f1c20004031aa242001052001b0410000022221a04a300204000001b03000051591100105159120001515b110012515e1100125159111215b111011515f170162855d200041011000006101100000611c1301451c2000006101202101100005101010120004101501452b3a202035e10000040001a011002510122000512121121100241111021413110004131210015131200041211013131190167f21032514110124141100041712000410111011517110012516112010510111213110104121190164c2e200000000190291b28c200000000001b010231181101311b12111a10171200311a1011a160162854f1cc200000000001b060100511c1011c110000511c1301451c3020006101011c110200061011000006101401451c10004101100100071012012d292f2000051011000000710101011000106101401452b1eb300002000001b03a210410000020001a033000411a12000411b12111a118134421a11011411b11010411a160162854f1d8200000000001b0011c112000000181011000000018101301451c20020510120000000181012000026101010120000007101501452b3a210310300027118110001511b110002515e11110003715c11000001715f1110000614f110000511a12010000711a1180162855d1f8200000000001b01801005319120036191522110120000513101512111a12000151711050421b272011b11000006171100000611b1011a11c0162854f2c20102000001a02110101512000000001911a12111a1100000011811b101711000000011911b1011a1180162854f2021012000051011100000001910120000000019101401452b31df100000020001b0101000001821c1011c1200000001811c1301451c318d140000000001b0202101200005101200000001810126000201c18301401452b1b0400010181911c102011c11100000001911c1301451c202101200005101200000000191011e00140387701401452b3c2000407c20000000001a031d9310400022221b019702100718312000002710131000007121400100621d11c21860212d077311e600105731e12000002711d1501101651f1011f14f390270297381f1325200001711f11b01618a55d202101200005101200000071012000006101401452b31a200040299100000040001b0182104100453013201c41e1c1b02011c1301451c410045201100442012012d292f1fc200000000001b035c34618030701a21b01ebc61820060191441b0220201bd10002000180182c2e4a3c))
  (.tree 0x4106451d0110004213022012d292f3010112000061011000006101301451c20000061010101200005101301452b110000002219031db100000040001b031000522110004271421101053314010006321100030622141000523122100000613110014221180164c291b30222113004262221000010713118001520772123000307221100000071313101000722170164c291b2010000710111220110000061111000051014012d292f32a202028a2020000018010011510120000117201201000071013012d292f20000007101420011610101012200006101401452b18202020000061012001151010101200005101401452b6202035100002022221b058a600302022221b0100321112033012012d292f329e40200000180010132032310210211f11c2100311c1110311c1501451c3102112021000051012012d292f20000061010101200005101301452b01012000051011000006101301451c3a2000000001901d100002000001b032000006101600205231020101101105101401452b0101360020623102100000610110010511c1401451c3a200000000190111005101102112022100051013012d292f1c20004031aa242001052001b0410000022221a04a300204000001b02000410101012003101301452b20000510101012003101301452b2003101100005101201451c382000000001904a2000000001903200005101200041010101220005101401452b20000061012000410101012020006101401452b01011020006101101041011000006101401451c3a2000000001904a2000000001903211011001411b12111a12000411a111211b150162854f288200000000201b028c200000000001b012211811111b111211b12111a1011a120211a160162855d1cc200000000001b01bd10002000180182c2e4a3c)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_two_same_4 : FanAboveInsideHighDone (fanAboveBothOut 4 false 2) [(0, 16), (0, 16), (0, 8), (0, 8), (0, 8), (8, 16), (12, 16), (8, 16)] := .plan rfl (by decide) (.tree 0x10000510110010007301401024619013012d292f3016120000307221102131401000652101311000010722160164c291b1ac4000000218011001061011000006201100000071013012d292f20200007101010120000007101301452b2d100002022221b036f300202022221b0100000610101011200006101301452b1000006201200005101201451c5e40000020019031102002022001b00101101100001810110010000181011000006101200000001811c1501451c2001000018101100000071012012d292f1e8200000000001b0201000071011000051012012d292f1be200000000001b01800001172011000051012012d292f200000610110200007101122000071012000000018101010121200000181012100000018101701452b2101000018101101000071012012d292f1be200000000001b028200302b10000002219030121600010001823101311000001018121191020011183211010000018131100000001812170167f100005141102131400000101822130222110000007161013110000512170164c3e2000050291b20000000181012202001118201010110000007101401452b10000000181013202000018101201451c2c20000000019034ab301000000221b0120000071311100000712113000007121013140164c291b200220631a1011a1100000611b1200000611a12000000711b12000000711a160162854f1a82000006019a200000000001b03da200002022221b058a600302022221b0120330110031012012d292f329e402000001800101100311c1110311c1301451c31022011000051012012d292f20000061010101200005101301452b01011020000710110000007101301451c200000071010101200005101301452b2b1000000221903a2000000001901d100002000001b03200000610120010510122001061010101401452b20000000181012001051010101101105101401452b100000071013100200101910110102001019101110000000191011000100101911c1501451c20000007101202000000191012001051010101101105101501452b28222038200000000190102001071011000000710110010511c1301451c2e2000000001903a200000000190101010610112100061012012d292f1020406301100000610110211c1301451c2c2000000001901c20004031aa242001052001b0410000022221a04a300204000001b0200005101010120004101301452b20000007101010120004101301452b0101102000610111000007101301451c382000000001902200000710120000207101010120004101401452b1000006101100203071012010410110000107101401451c2e200000000190420204a20000000019031100351212000411a110100511b1110002615e1100000614f1100100615f110215e170162855d2000000018101010120000007101301452b01011200003018101200001071011000001018101401451c382000000001903101002371181222311a11000001711b110001061712000000711a1101311b1011a170162854f1f8200000000001b05f11201000221a0101002611812000411a121000061312111a1100005131110100611b160162854f1012411812000306131102010611a1100005131100012611a1110010613110110511b110215e1180162855d3e2000000001902a21020220019028c200000000001b022211a1101311b110231191200311a1011a150162854f1cc200000000001b020000061012200051012020006101102101401452b010113200061011200051011100006101401451c3820000000019010004101100000071012012d292f210000071011000006101201451c5100002000001b010004101100000071012012d292f100000610112000061011001000710110003061010101501452b1cc100004000001b04d3000002001903a21032111a1011a118134421a11011411b11010411a150162854f1d8200000000001b010000007101310001611c10231100017201100000611c1401451c3110000021811a11100000218101210000011811b1510001001815d25c2600000311811b1322104471b53103100000001811a11b290011061851b532180162855d1021011310001720160110001182012011000118201100000611c1501451c3382103a20000000019020000000181014203010318501380030103185014c001802018181d0101011031000118201601452b33010005721a111000002181012300000018131120000011811b1519400100183181300104631b131031000000711a171b4001041831b13103180162855d3c200000000190200000001810120000020181012200000018101500401041870122000000019101010151021000119401701452b71860100011930129190070207196017200100011930101014012d292f1da200000000001b03210000000191011000000018101201451c3ff803bca05eb01bd05ea191d8b011000154011f01030103196013012d292f1ee200000000001b032c2000000001902c2101d10000022221a0118010019518501701000674011000000018101100000000191014012d292f32111a11000000011911b11010000031911912000000001911a1011a150162854f1cc200000000001b020000000019101470100061840101012000000018101401452b1000000001910112000000019101201451c2e200000000190329100002022221b0220000001811a121000000181312110101311003319121000020181311900100041841b1710310000007131110000001811b1011a11a0162854f2000000711a11021181015d11000000218101600100001815c2182100000001811a1100000001811b111000000181311000000711b1190162855d2c2000000001903c2102022001902000000018101200000201810142182000618701010122000027101501452b655100041810110000000181013020000018101301451c2c2000000001903200000001810120000020181014018200061870101012000026101501452b60510004181011000000018101201451c2c2000000001903182000401af101200000221b01bc81821106033161b001013c33201b61c1c1a02211004611c1301451c2000020710122000007101010130010047101401452b2100451011000000710111004511c1301451c2e2000000001901e210210000071011000006101201451c40010047201100442012012d292f1ec200000000001b010000061012b0021018771c70222010047101301451c20002061012200000710101013010046101401452b282102d1000002001901e20004035c34618030701a21b01ebc61820060191441b0220201bd10002000180182c2e4a3c) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_two_same_5 : FanAboveInsideHighDone (fanAboveBothOut 4 false 2) [(0, 16), (0, 16), (0, 8), (8, 16), (0, 8), (8, 16), (12, 16), (0, 16)] := .plan rfl (by decide) (.tree 0x122121013111211130162013101012111111100313140161102412120014111100041313016301310111101102101101310130331012111410160118b18c200000601c2101ee20000007031f5a2e4a6e1b311011114121118130141a3185a2e4a7a1b10002503b) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_two_same_6 : FanAboveInsideHighDone (fanAboveBothOut 4 false 2) [(0, 16), (0, 16), (8, 16), (0, 16), (0, 8), (0, 16), (12, 16), (0, 16)] := .plan rfl (by decide) (.tree 0x31002520140001162011002354013012d292f011c1210001621c142000531c1301451c7c20000000001a0310004213021001052011122013012d292f32ce20002000180102131152047213022211000421b1192204741342201311002432170164c291b58a600302022221b0100311112033012012d292f329e40200000180410311f11c210213102011c1210313102100311c110211c1601451c3102112021000051012012d292f20031012000051010101301452b1d100002000001b036002052310220031014103131020101101105101501452b102112024100051012012d292f1c20004031aa242001052001b0410000022221a04a300204000001b01001051591300105159110012515e110012515911115b120011515b111011515f170162855d100005101010120004101301452b35e10000040001a010024101211211002411110004131100141312000412110131310121180167f291b28c200000000001b01123118131211b1111311b112211a130211a1011a1112315d110215b1210311a111215f11a0162855d1cc200000000001b0011c110000511c140100511c1301451c10000061012000051012000410111204201102101501452b100041012001006201210000072013012d292f32011207201010172051207201301452b18c200000603d8400000000021b0410000020001a031001411b14121411b12111a118134421a1011a12000411a1011b11122421b1180162854f1d8200000000001b0470001041815a14e2100315d2192300000071591110000021811811111b12104461b53103105325f25b14f31000002711a1110000021815d11000425f25b2110000001815b11000000711a131b0002051845f15b24e31d01628190001018721e11c103220000201810121101200000001811d11000000218121300000021811e12111d11000000118131100000001811f1300000011811f1300000001811e11b01618a1982000006055d1800100631911c00101a61192182432e02103661b43103400010073191211012001006319101511c010282631b33238002104761b531032111a121151200001617101711001050721b272501302a61b1b1b721111b1011a1290162854f2a210180100531911c0101a5119218243382104561b531034001006319121101201005319101511c10282531b3322a01103651b331032111a1211512000151710171101050621b27251302a51b1b1b721111b1011a1290162854f1c2102003619152101c31192183432104471b53103015110282431b3322a1103551b331032111a1211511117101711302a41b1b1b721111b1011a11d0162854f18210221075181c602011c111004511c1301451c201004611c1300000611c11004411c1301451c202101100441012000051011010046101401452b4a200301e20004035c34618030701a21b01ebc61820060191441b0220201bd10002000180182c2e4a3c) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_two_same_7 : FanAboveInsideHighDone (fanAboveBothOut 4 false 2) [(0, 16), (0, 16), (0, 16), (0, 16), (8, 16), (0, 16), (12, 16), (0, 16)] := .plan rfl (by decide) (.tree 0x10200361011020006101104001610110000161013000016101111016012d292f2003411c1201001610111101200001611c1401451c19c200000602100151012001411c120001511c1301451c7820000060200311c130203511c120101510110000511c1401451c1000200710110000017101100040171013000001710110102017101111016012d292f200000611c120001017101301310110201511c12000001711c1501451c1982000006010203511c1200101610121211c13013101200001611c1501451c6c200000604e2000405820030318211002611813000026128120000061181181000062181102100612811000412c1200100612c170141a3481401066218102102100610110004171102000611a11021006151102000611b10101701631e1b18e20000506c100025101211010101100005101101005101501452b3181de10040000019021101200041010101301452b31818c200000604e200302021013111c111101301451c3185c2000006030010000181281200000001811811816000001822c11000200018128111000512c1200000001812c160141a35f0121110000001811120101000181611000000726141600000182611000200018151017170163591b6e20000505c2014000710130000061012006000710120000000181012200200018101501452b14000007201122050001810122050007101104010001810112007000181014010006101200300071017012d292f1d8200000000001b03181dc10004000001a0211240001811a1110005171102000611a132000511b11020006151501631e1b32003000181181231200001812812110000711811402100018118110021000181181110200071281201210001812c12100000712c1180141a3484e200040110200071011100051711012000711a1110200071511122000711b1501631e1b7c20000506c1e200302010000218101101000001812c1201000001812812000000018118120003000181181103010001812c1100120001812811001000712c1200100001812c1190141a3481001200018101100000611b1403020001811a110012000181514010000018151302000611b1120000611a1701631e1b6c2000050230000271012300000712812200000711812203000711811401000712c12102000712811000412c13200000712c1180141a3482820030102000610110004171102000611a11020006151102000611b1501631e1b19a20200506c188200000200190200100611c1011c10101202000611c1401451c4200010720120200007101400001072011000106101010140000007101200000071017012d292f20000510120004101010110020007101401452b3a200301ec200000000001b03011c11120006131010110211c12000411c1501451c3301200071313100000711c110120007131100000071011002000711c1501451c200000610101011200051312112000713111200261311020006101601452b28202036a2200404e200000001801819c2000006001012003101201452b3185f10002000001a020031011021010101011c1401451c0101100311812003101301452b1a200000603181f820040000019062102c2e4a3c) (by decide +kernel)

/-- `s` in node `2`, the heavy link on its side: `11` boxes. -/
theorem fanAboveInsideHigh_two_same : FanAboveInsideHighDone (fanAboveBothOut 4 false 2) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (9, 16), (0, 16)] := .half 6 12 fanAboveInsideHigh_two_same_1 (.half 4 8 (.half 2 8 (.half 5 8 fanAboveInsideHigh_two_same_2 (.half 3 8 (.half 7 8 fanAboveInsideHigh_two_same_3 fanAboveInsideHigh_two_same_4) fanAboveInsideHigh_two_same_5)) fanAboveInsideHigh_two_same_6) fanAboveInsideHigh_two_same_7)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_two_other_1 : FanAboveInsideHighDone (fanAboveBothOut 4 false 2) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (9, 12)] := .plan rfl (by decide) (.cut 2 8
  (.cut 4 8
    (.cut 5 8
      (.tree 0x400311c130211c11000411c1301451c200310120404101222041010101401452b2c10000022221a00101110310110211c1301451c3a20000000019001011003101011c1301451c10000511c1100000611c1201451c20031012020410120000061010101401452b1810000020001a0011c1110000611c1201451c20031012020410120000061010101401452b282000404e20000000001a010004101011c1201451c2e2000000001902910000002019018210320210101012003101301452b011c11100411c1201451c202101200041010101301452b482000406e20000000001a0102101011c1201451c3820000000019031e930000200180182c2e4a3c)
      (.tree 0x1424361403010101310121401620031012000410110220122004101010150118b10004111501042111100412130165820000000001a0112231100312120161bc200000000001b03ab504443219661a0302101102101102111102131102121501630004101100041311000412111004111401620000061011000006131100000612130163000000711110000007131100000071211000100711140162000051012003101200020071010101100101610150118b3e20004018a20000060200310122004101220310120002061011011151012002006101010170118b1000006121013120161bc200000000001b03c2000000001902c21001311003111012130165820000000001a02820201ed1011222240221c031f5a2e4a6e1b3b))
    (.tree 0x202101010121101301452b200005101200241010101301452b10000511c12111c1201451c5c20000000001a0100041012111c1201451c4c20000000019010031012111c1201451c2c20000000019062103182000000711c13011010711c11000411c1301451c1100000018101010120104101100000610110000510110100061016012d292f200000001811c1300110101811c11000411c1301451c1ac200000601cc200000000001b0201020611f1200000611f11000411c1200010611c1401451c29a2020000018020010511c121040511c11000411c120030511c1401451c19c102002022001b011000510130210110010510110001061014012d292f200020610120200061010101200041012010106101501452b1ae20000060220005101200041012002051010101210105101501452b1e100002000001b0410000022221a0200005101222041010101301452b011c110010511c1210311c1301451c6820000000001a0011c110004101210311c1301451c4e2000000001902a200000603182010051181202128118102052181102042181110005128120000512c160141a3483000206128120010061181331020621811000051281300020610110100061281200000612c170141a348101000610141020523111000511b1101000615111000511a130020515111020511b12021011801631e1b1aa202005019a20000506c1020410112004101010120210110004101501452b3182de4002006012100520110300517111100511a12140052311110051512003101011a1701631e1b1000410110100512811000051181300311c130100520112004218110004128110000512c1180141a3481df32000506c200310110004101201452b3181ba1004000001901c200040382000407100200602c2e4a3c))
  (.tree 0x2002006101220000610120002510101012000026101501452b1000411c1120102611c1100100611c1301451c6820000000001a001011030051011000411c110231011010051011102411c1601451c6820000000019001011100411c1102311c1301451c5820000000001a0202005101200205101200005101200241010101200025101601452b100310110211c111010511c11012411c1401451c6a20000000001a012030510130010510110211c112211c1401451c200041010101300025101301452b4a20030182000401a21010000511c1322002611c1100000611c1120002611c1401451c2020006101200241010101200025101401452b2f10000020001a0011c110000511c12111c1301451c5c20000000001a0011c110000511c110002511c1301451c200000611c1100041012111c1301451c10000510101013000026101301452b4a200305d30000020001a04c200000000190011c110031012111c1301451c2c2000000001906210318200000001811c1200020101811c1011c1220010201811c11000411c1200000101811c1601451c20104101101000001810110000061011021014012d292f1ba200000000001b0200000001811c1200020101811c1011c1300110101811c11000411c1200000101811c1601451c20104101101000001810110000061011021014012d292f1be200000000001b05e200000000190200000611c1202010611c1011c11000411c1401451c1ae2000006021000511c123020511c1200405101011c11000411c120030511c1601451c19c102002022001b03021011001051011100051013012d292f220005101200041012002051010101210105101501452b1e100002000001b0410000022221a0400220610120000007101010120003017101401452b1000002711c110000511c11200230711c11000010711c110210511c1501451c18820000000001a04220410120000007101010120003017101401452b1000002711c110000511c11002230711c11000010711c110210511c1501451c18820000000001a058200000000190011c110010511c1210311c1301451c6820000000001a010024101011c110004101210311c1401451c4e2000000001902a20000060318200020610120200510101012200006101401452b120300611c110211c1100100611c120100511c1401451c6e20000000001a03003101110105101110041011110051011010410110031016012d292f1ec200000000001b032010511c110010511c112200510110000510112100511c1501451c2200410120204101010120210122000510120004101601452b191000000221901ba200200603183020051281200005118121200512c1200312813020051011100412c1182100015128120000512c1180141a35f101000611c11000051281300000612812000006118130020061011003118110200510110000161281200000612c1190141a35f101000614120100262511000426140110061612240110061713210004271300200615120031010161190163591b7a200005018e20000505c10000062011400006201202100610111000061014012d292f4120000720110000061011000100711c1100000071011001000711c1501451c120000620120031012120000720112004101200200171010101601452b191000000221901b8100004000001b0318520005118110000511811620006101410000611812320006118150141a35f14200061014001000721813018400071011062000710110000511813000200710120320007118170141a35f10200007101205200071214100052212010000713110620007101200310120100007121210005131320005121190163591b6a20000501ba20000505c6f102222607a10004000001a01c200040382000407100200602c2e4a3c)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_two_other_2 : FanAboveInsideHighDone (fanAboveBothOut 4 false 2) [(0, 16), (0, 16), (0, 8), (0, 16), (0, 16), (0, 16), (0, 16), (12, 16)] := .plan rfl (by decide) (.cut 4 8
  (.tree 0x102141291102171102129110212e11011412b130014129111212b1701631e1b5c20013511c1011c11020151013000151011200411c1501451c20000007101201000610120002007101010120112007101112005101601452b0101101000611c1100200610111000007101101200611c1501451c5820000000019021101200000610110004101200310122004101010111202510121120061011120051011901452b2e2101c200303184810000040001a020000510110024101410025101010120004101501452b0101110035101100141011000151011001411c1501451c3820000000019031811231412003101102317110231611000414102100312120031511003131180163591b5c3a820000040001a06d1020006020000510122031012002051010101401452b010110320510120210121204101101005101501451c4e20000000019020000510122031012002051010101401452b010112300510120004101110311c1101005101501451c5a20000000019018e200000601321011103101101141013012d292f211012003101200005101100041010101501452b1003101220120610111211c1110001611c1401451c21101200310120002061012002051010101501452b4820004018820000000001a019c100004000001b02c2103184910002000001a02c011c11000411c11100411c1301451c31003201100000071012012d292f210000071011000411c11000006101301451c7100002000001b01003201100000071012012d292f100000610120002007301200041010101401452b1da120002000001b0593000002001902000006101200041010101200005101401452b12000061011000006101011c1301451c382000000001903d100002000001b031810000020001a020004101110000610101013012d292f11101202000611c1011c120100061011000411c1200000611c1601451c18e200000603260000100192012000021041920122000010019201200002100192011100051015012d292f111012000200011911c12000230001911c12000220031910123002000019101100000001811c11000411c12000210001911c11801451c1dc2000006010000000181012000000001911c13000160001921c120000000019101011c11000411c1601451c101000000191011100051012012d292f1cc200000000001b02210111012020000711c12023000711c120200007101011c11000411c1601451c1ce2000006011101011c11000411c1221000611c1401451c1b82000006031b9100000004001b0111012000410110000510110000007101401451c20000007101100005101200041010101401452b2910000002219020000007101100005101200041010101401452b2000410110000510110000007101301451c382000000001906820000000001a03010130200000181012000006101300020001810110200000181011000000018101601451c3210000001810110000027101100200071011000000710110000061015012d292f37100000020190200000001810120004101010120000007101401452b2000410110000000181011200000018101301451c2e200000000190339100002022221b020211a1100020611810131202000611a1100010611b110102061191011a1200000611a1011b1190162854f1cc200000000001b049c400000000021b01f10000022221a04fe420000000001b0200005131420000613130000512110000512140164c29200005131101000071211030000712140200007131110000612150164c29100005121200200001813130000512120000513140164c100300001811a1100100001811f1100200001821a110000511f14411ac1ab6400020070291a2000000705c2000000701b1003201100041011000051013012d292f338100002000001b0100005101100041012012d292f200000610120000510130210061010101401452b1200006101210041011000006101301451c2e20000000019019100002000001b031e100002022221b020000007101222200071012000006101010118011006201501452b130100611c1100000611c110000007101310100611c1401451c382000000001902000411c130100511c1011c1110000611c111000511c1501451c6a20000000001a0200000610120200061012000051010101100100610111004201601452b200041011000006101011c1100311c1401451c382000000001904c2000403300001001815e1100010625e1100100615f15e2701003001825f1100100625e1311001001825f1220001001825e1260001001825e1100000001815f1190162855d2000200711a1220000001811a1240002001811a1241003001811b11a21000000711b12000000711a1011b1011a1180162854f3e200040100005101100000071012012d292f32e100002000001b010010067011000051012012d292f329d1902204034221b0011c1100000611c1120000611c1301451c2000000710120000061010101200005101401452b200000610120000510110000007101301451c2e2000000001902b10000020001a031f100002000001b05f211001000221b0188341004000221b01ea20000000180182c62102e4a3c)
  (.cut 5 8
    (.tree 0x10210110211c1201451c3180101200005101201452b11001511c11001411c1201451c6a20000000001a0200041010101201452b5c20004031820031010101201452b318322000610122000510110200061281300041181200000612c150141a35f12000261011020006101202002616121100061211020006151203000613160163591b7820000505c2200051010101201452b3181c1002000001906b102000605a2000402a2101000051011000411c1201451c1100151010101201452b1e20200101200005101201452b010120000007101201452b011c11000010711c1201451c6c20000000001a0011c11000006101201451c5c20000000019018a120002000001b01ea320004022221b020031010101201452b1dc200000001803182021010101201452b3181c20004062102c2e4a3c)
    (.cut 3 8
      (.tree 0x10101410118130141a3185a2e4a7a3b)
      (.cut 6 8
        (.tree 0x10210110211c1201451c31831001511c111001511c122b118c7e4b2000151011001411c1201451c38c20000000180200041010101201452b5c20004031801012003101201452b3182000010031915c1200001001191181111001614c12004010011911812001110011914c110014118160141a1002210031910110040100119101100141011202000011916814214e4b2be2000000000001c01020300118118110001001181181100010011815c11040100118118110010017118150141a38a200000000001b0120300171181200003611811001001711811401001711811001411811001415c160141a2fc200000000001b03481020006101201102617120110261612003101201000612120100061311020006151100041310161190163591b7820000505c220005101101452b3181c1002000001906b102000605a2000402a210310010611c1110000611c1100010611c132b118c7e4b200000611c1202101200000610110211c1401451c39a20000000180300000611c1100000611c122b118c7e4b200311c101012000006101301451c388200000001801bc200200604200051010101201452b101000611c1120020621c10101301451c100000001811c130000000181381300000101811c1100000101811c142b118c7e4b2000000711c101012000000018101301451c2ee2000000018010211c120000007101100010611c1301451c2b8200000001801de100004000001b018a120002000001b01ea320004022221b020031010101201452b1dc20000000180318202101101452b3181c20004062102c2e4a3c)
        (.tree 0x10000510110000061011002052011021014012d292f200030610120000061012100206201200010611c1401451c1de20020000019010030510111030511c110010510111000511c1102101501451c1ea100004000001b02030411c12000410130211c11021012010411c1501451c7e120002000001b032000206101010122000061012000006101401452b10101061012121051011021013012d292f1ba200000000001b021003061012000106101100105101301451c100041011010106101121041011021014012d292f1ce200000000001b03a20000000019020104101102101210311c1301451c18c2000006037e20000000180183111c12200151011110121001511c1401451c101010610111100161011000016101100141014012d292f2020016101111011111c1201001611c1401451c1bc200000601ae200000000001b02003101200005101201452b1003411c110303511c120131011001411c1110311c1101311c1601451c18a20000000001a05c2000403182001410111101101311c12101411c1401451c31821003511813001411813001412d111001511a12001411b12010016131601631e1b1020006101201000612120100061310171016150163591b7820000505c20003510111003511c11110120001511c1401451c3181c1002000001906b102000605a2000402a2101010420130210110010510110000061014012d292f200000611c13200000711c11110000711c1301451c10010510110100061011010000710110001061014012d292f4c20004028e20002000001a020020000181010101011c1100200001811c1401451c1010420110030510110100000181011000010720140101000183015012d292f5e2000401000030710110000007101010110200107201401452b38a40200060220000071010101011c11200000711c1401451c22000027101200020610121101200000071011100006101501452b4a2000401ae200040601bc20020060302101100000071013100051011001051014012d292f100004071012103101100105101100000201820111200000181015012d292f100000201810101013010106101301452b4ee2000004000001c01d820200060302101100002072013100051013012d292f42000510110000207101202000071011210106101401452b1ee100004000001b05a20000000001a01000020720130020007201100001071011001051014012d292f1000020710110004101010110104101401452b1ee100004000001b0100020610110004101010110104101401452b1de100004000001b018a120002000001b01ea320004022221b001013021011200051011001051011020051015012d292f011c1200205101010120010511c1401451c7100002000001b001012000006101201452b3021012110006201100205201200041014012d292f1e8200000000001b0011c10101210010611c1301451c10000520111000007101100200071013012d292f2000020710101012000411c12000010711c1401451c18a200000601fc200000000001b03be204000001807a200000001801dc2000000018031830031181200311a1300312d1220311b1401631e1b5c2021012003101201452b3181aa200000601c20004062102c2e4a3c))))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_two_other_3 : FanAboveInsideHighDone (fanAboveBothOut 4 false 2) [(0, 16), (0, 16), (8, 16), (0, 16), (0, 16), (0, 16), (0, 16), (12, 16)] := .plan rfl (by decide) (.cut 4 8
  (.tree 0x21002511c1011c11000411c120001511c1401451c10004101100105101111013012d292f1cc200000000001b03110101011100351011000051011100051015012d292f10034101100141010101200025101401452b1100002022221b03893032000044221c00101134331c1313342017243411c1401451c2000410101012423101301452b5a2000402ea104006066221b02002006101101000610120020510101012000206101501452b332020611c1102000611c1300311c1110100611c110120511c1501451c7820000000001a0202005101210005101102041010101202101501452b5e2000403003101320310112031011200411c102100311c11003101120311c1701451c29824000000001a010001511c11111c110021511c1301451c10000510122210122031010101202101501452b7d30000020001a020021511c110001511c11111c121211c1401451c2020051012000251012021010101100205101501452b3a12000022001a06ca2122204022001c01a2107e200000603182c011c11000411c11100411c1301451c32000051012000410101011003101401452b100320111000061012012d292f01014020051012202006101301452b19e200000601e8200000000001b031810000020001a0200041011100006101300100610101014012d292f101000071013000100710110000061013012d292f2002000711c1011c1200100071011000411c12000000711c1501451c19a200000601b820000060323000511c12000051011000411c1011c121000511c1501451c31b9100000004001b0200041011000151010101301452b3201200072012010000720110000061013012d292f22000007101010120004101301452b1b820000060320211a1100020611810131202000611a110102061191100010611b110004171011a1200000611a1011b11000411a11b0162854f1cc200000000001b049c400000000021b01f10000022221a04fe420000000001b020000513130000512110000512130164c291b1003101100041011000051013012d292f338100002000001b021004101200041010101301452b31e100002022221b02000006101441100620101014001016101401452b30100511c1011c1110000611c111000511c1401451c6a20000000001a0200041012000051010101101310122004301501452b4c200040310032011000051012012d292f3011c1100000611c1120000611c1301451c20000061010101200005101301452b2b10000020001a031f100002000001b05f211001000221b0188341004000221b01ea20000000180182c62102e4a3c)
  (.tree 0x1000052011002052011021013012d292f31000061011100006101100000610111000511c1100000611c1501451c1010030710130000107101111000611c110211c111010511c1501451c2100006101100205101100005101102202071011200051011222000710110000007101102200071011801452b4a200302c2101ea100004000001b02030411c12000410130211c11021012010411c1501451c7e120002000001b03120003071012000030711c1200010611c1301451c2000206101220000610101011220000710112000007101501452b4a2003010101061012121051011021013012d292f1ba200000000001b021003061012000106101100105101200010611c1401451c100041011010106101121041011021014012d292f1ce200000000001b03a20000000019020104101102101210311c1301451c18c2000006037e200000001801820004101200005101201452b3111c113003511c1200141011010411c11001411c1501451c1b820000000001a0100201610110101511c1201451c42002510120031011200006101301452b4a200301003411c110303511c12013101110311c1101311c1501451c18a20000000001a05c20004031820014101111011111c12101411c1401451c31810200061012000006118140100061181100041181401000612c1102000612811100412c1200000612c1180141a35f120002610110200061011020412120110261612010006131102000615120100061212011006171017101611a0163591b7820000505c220005101200005101201452b3181c1002000001906b102000605a2000402a21020000007101011c101012000000711c1401451c10104201100105101100000071011021014012d292f5d10200060200000611c13200000711c11110000711c1011c1401451c1001051013001000720110001061013012d292f2c20004028a20002000001a00101200005101201452b1bc200200601000410110304101010110104101401452b1ea320004022221b01000051011020051011021013012d292f200205101011c1010120010511c1401451c7100002000001b0011c120002061010101200010611c1401451c2110006201100005201200041011021014012d292f1e8200000000001b0200000001811c1100100201810110010511c1301451c1100006101100000610112010002181011001000018101401452b582003011100207101200000611c110010511c1301451c3e2000000001901000051011002051010101211000271011100006101501452b10100207101011c11002000710110010511c1401451c3c2000000001904c200303be204000001807a200000001801dc2000000018031820000511811103118140100512c11020051281120312c120000512c160141a35f1020051012011051312012051611020410120110512110200515101710161180163591b7e20000501200411c11200411a12110413112004129130204101200312f1601631e1b3820000505c300200610110020061011000006101100000611c1100200611c1501451c103020071013010000710110000511c110200511c1401451c2003101120020071012021011020202710110002007101501452b4c200302820201030006101103200610110120061011000411c11200411c1501451c20031012021011002006101301452b3a200301e202010200510101012002006101301452b120200611c1100000611c1200311c1301451c18a20000000001a0200310120002061012102026101100005101102005101501452b10100000181011010020018101200000101811c1200311c1401451c100020071011000000018101100002071011000020018101401452b4a20030200310120210110002007101301452b3a20030582000000001906a200301a20203181aa200000601c20004062102c2e4a3c)) (by decide +kernel)

/-- `s` in node `2`, the heavy link on the other side: `11` boxes. -/
theorem fanAboveInsideHigh_two_other : FanAboveInsideHighDone (fanAboveBothOut 4 false 2) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (9, 16)] := .half 7 12 fanAboveInsideHigh_two_other_1 (.half 2 8 fanAboveInsideHigh_two_other_2 fanAboveInsideHigh_two_other_3)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_three_same_1 : FanAboveInsideHighDone (fanAboveBothOut 4 false 3) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (9, 12), (0, 16)] := .plan rfl (by decide) (.tree 0x330000612811801001622c1200000612c1101000611c12000006118110000512c160141a348101000614111100161511100151712111b1111001611a1501631e1b2820000502111a111100061011010016151200000617101710151101001611a1701631e1b22000061181101001614120000061181100142181300000614150141a35f4b100205058200301973c5e1100006128130000061281200001612c1100312c140141a3482000006171011a11100006151100200615110031710151100200611a1701631e1b7c20000501973c5e5102006318120031414110006218110200531814014784a3c5b6b3180101100041012000006101301451973c58318610000020001a039a36004040201a01ce10040000019021100511811021411100414111118112000514110000514113004118110100510118014784a3c301104611811111812031006118132130661181100001611815014784a3c2110121000510111004101100000610135004101213015101010170141984a3c393000000021904a202305b6b320031011201053010101301451973c58311000061012000006101100105101110200610101015014198100005118120002514110101510111001061181102005118130201064181601478382000000001904a3c5b6b37e22000000001a05132002020001b0185c20000060113311813110411813200414130104118202100041181501478211012113201200310120024101233320101016014198382104a3c5b6b318010111210110031181301451973c583185810002020001a01da2004000001902c30002510140100512c110202510110200512812000151181300005128120000512c1100312c1180141a3483300000712814000100712c1100020071281100020271012000001711812100300712c12000000712c1100100612c1180141a348300030001812814100412c112004128112024101200141181100023001812c12000412c1100001001812c1180141a348100010001811a120210061311100020218101110020071513100000715110100061511100200711a1701631e1b58200302820000501000411a11102026101102005151201005171210041711000415110200511a1701631e1b4e200304820000501202410112004151300041511003171011b11200411a1601631e1b1a20000501973c5e0101200310120004101301451973c5810014118111004101202141200041411021411811201411811111817014784a3c5b6b5c20000000001a03184e20000060111311812203141120310120004141110141181111181131311817014784a3c5b6b20004101100041181201451973c581c20000060318010120210110031181301451973c583183910002000001a028200000602c2c200000000190) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_three_same_2 : FanAboveInsideHighDone (fanAboveBothOut 4 false 3) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (12, 14), (0, 16)] := .plan rfl (by decide) (.tree 0x311181311191111712111a1401631e1b1973c5e3021181202151011b110217120211a1501631e1b1973c5e2021010101201451973c583181aa200000601bc200000602c) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_three_same_3 : FanAboveInsideHighDone (fanAboveBothOut 4 false 3) [(0, 16), (0, 16), (0, 16), (0, 8), (0, 8), (0, 16), (14, 16), (0, 8)] := .plan rfl (by decide) (.cut 2 8
  (.tree 0x1021010101201451973c58318102101102221013130163591b1973c5e28f30200060211010101201451973c583184c200000602c)
  (.cut 5 8
    (.tree 0x101101451973c583182c)
    (.tree 0x3200412811220412812100412c12000412c140141a34810204151011a1122041511021710151501631e1b58200005030004101102141413100414122004118120004118150141a35f20211a11020415111022515110110517110000511a1100005151601631e11020510120104121200105121312205101102141110131012170163593c200301b5820000505b10000020001a01973c5e2021010101201451973c583184e200000600101222101202101301451973c58318300000610110002061012000006118130000161412000026118150141a35f1000216111200105121100020610101310121200012612160163591b4c2000050100215111201041211002051010131012120012512160163591b3a200005010214111210312110204101013101212012412160163591b2c200005012131111021211203101013140163591b420000501973c5e79102000607910000020001a02c))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_three_same_4 : FanAboveInsideHighDone (fanAboveBothOut 4 false 3) [(0, 16), (0, 16), (0, 16), (8, 16), (0, 8), (0, 8), (14, 16), (0, 8)] := .plan rfl (by decide) (.cut 3 12
  (.tree 0x101101451973c583182c)
  (.cut 4 4
    (.cut 2 8
      (.tree 0x1112131111111310111401631f3e1b3b73c111041011100410121101150042011000411c1501451c3184d300205101101005141111005101200015118130001514150141a3183811000511111100510110004131301631f3e1b1a20000503b1b14004073c2200410101012103101301451971d3186920304101010120104101112041181102128150141a318393b73c3a2000000001906a2020402323151200311a12303151210315111114171221041512123151232311a1212311a11901631e1b1972a20304101102101212310120104101401451971d318110000020001a01021011221012000126101301451971d3200325151121030614120030511a120030515120010515111011061712220106151200125151200210615120032511a120012511a11011251711c0162851973f7a20000000001a00101101315111101325121101125121401451971d31e2000000018020030510111130513120030511a12003051512001051012201051512210410112130517122010511a1221041511a0162851973f200230615120001061512202106151202010611a1102110617150162851973f102101121305121201041011021106121401451971d3410200000001a02a12000000019058200040182c20000060692820205c2000404a)
      (.tree 0x11031010101100321c11021011003101501451c3184d100311e13200411d1100311f1301631f3a0121310042111003101200041310111501631f3e4e200301b3b6d32004073c0101102101201451971d318694a10000402019022210121101201451971d318690101211011021011111c1401451c3184d73c4a200000000190382000404a))
    (.tree 0x302101132141212118130214140141a3183812211d12111e121212113211c12111f1501631f3a1b2c20000503b73c4a010121101201451973c583182c6a200040))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_three_same_5 : FanAboveInsideHighDone (fanAboveBothOut 4 false 3) [(0, 16), (0, 8), (0, 8), (8, 16), (0, 8), (8, 16), (14, 16), (0, 8)] := .plan rfl (by decide) (.cut 4 4
  (.tree 0x2110111171011b101512111a1501631e1b1973c5e20215101710151011a1401631e1b1973c5e010121101202101301451973c583181910000020001a0188200000602c)
  (.tree 0x322310110031012203118120031181300314150141a318381022410101011000411811000414140141a3183810022510101011002051181100005118110000514150141a3183830214a12100030714b1100010614a13100030714a1100010614b120000107118f11100010714a17016283d3021012000106101100006072181120002072181102128150141a31de100004000001b0183922214a1100020614a12000000714b1014b13000000714a11000000714a16016283d22214122210101011000206141110002071181100000071181014170141a348100002000001b01838610000000419019c2000400001901a820004000019028200005032004101201000610110020007118113000514140141a32000414a12104200714b11100000714a13302000714a12000414b12124000714b16016283d1bc200000000001b01832004101100041011020006118120004118113000514150141a318198200000603823300512813000410121100512812000411812000412c112100512c160141a318395c20000000001a01002006118121000514110000007118110220007118140141a32300200714a1100000614a1301000614a11200200714b12100000713d111000514b13100000713f12b27016283d1e200040014a12020000714b11000000714a122000514b13000000714a15016283d20031010101210005141100000072181220005118150141a31da100004000001b048a102402222001b018382001006101100310122000107101101000001811811003128150141a3014a1111000001814a1210001001814b1100000614a1331000001814a1100000614b16016283d1e8200000000001b01801012000106101100000071181110000071181100000611811000100712c111004128170141a3181da2000006039200000614a1014b12000000714b13000000714a11000000714a15016283d102005101100100610110000510120000061411000000711811000414160141a33e100002000001b018382f10000002219019a2000400001901c200005030024101100041012200411812000411813000414150141a3183830002514120002511813000251011000051013020051412020051181200005118110004141180141a3183810000061413000016201200310120000007101200314101411100000018118170141a3014a1330000001814a1210002001814b1210000001814b1014b1110000001814a16016283d1ea200000000001b01810000061413000016201010120031412003118110000007118110000514170141a3181ca2000006038211412110101012003141100020071181100000071181014170141a3014a1330000001814a1120000001814b1014b1110000001814a15016283d211411000002711812003101200314110000000181181014160141a3198200000601a8200000000001b018383c40002501a20000501e20000501c21022020014a1014b120000514b130000514a110000514a15016283d2020414112031010101200241411000051181014160141a31e100002000001b018382010410111010511811103128130141a31114a1120201614b1111030614a1111201614a11010414a1331010614a11010414b11201106118f11100106118e119016283d2010410110000161181101010611811103128140141a31ba200000601ca200000000001b018392e20000000019010200261181011813000006118110020061181100005118150141a312002514a110200514a122000514b1014a130000514a1014b1120000614b1110000614a118016283d4a200040202141102041011003101211411000051181014160141a329100002000001b018381000410110004111013120004121401631f3e1b3a20200503c202005022004118132004101100041012020411812000411813000414160141a31838014a1330000001814a1120000001814b1200000614b1110000001814a15016283d1000000711812000206141102000001811811000414140141a319820000060100200610101012000206141100000071181120000071181014160141a3199100000000201b0183810020510101211100006101013130004111501631f3e1b19c200000200190122140001814a12010000714a1220110001812e1122100001814b11212000714b11020000714b14a21010000712f17016283d1100006101201000071181100100001811811021200018118113000514150141a31ce20000060110200610101011020000711b118212120007118110000514150141a36b100200000001b0183810204101013101211000006101150005111501631f3e1b1bc200022200190732000501c2000050100041012000411813000414130141a318381020000710110000510120020200181181200005118130000514150141a3183812004101100010001810110004111013120004121501631f3e1b3e200000000190100000071011100000711120000513121000007121401631f3e1b382020050102000620110004111100000613120004121401631f3e1b188200000400190230000072011003101210030071411001006118121001007118110000514160141a31838102005101101000071011001006131300005111401631f3e1b18820000020019010000007101200000001810120002007141102000200191181014150141a3014a13300000001914a12100000001914b12000000714b11100000001914a15016283d1d8200000000001b0181000000710101012000200714110000000181181014150141a3181ba2000006038100100610101212100000720101311000006111501631f3e1b19a2000002001902e40002501c2000050382000050221042101a2103b73c4a)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_three_same_6 : FanAboveInsideHighDone (fanAboveBothOut 4 false 3) [(0, 16), (0, 8), (8, 16), (8, 16), (0, 4), (8, 16), (14, 16), (0, 8)] := .plan rfl (by decide) (.cut 2 12
  (.cut 5 12
    (.tree 0x311012111c12002411c1301451c311012020151012111c120002511c1401451c1000004711c1200000171011000000711c12111c1401451c1110002710110031012012d292f5a200040311012002016101200100611c12111c1401451c6e200000601cc200000000001b01f8200000000001b031101102311c12102411c1301451c31101102311c120102511c1301451c311012000016101102311c1200102611c1401451c100112610101012012d292f1da200000000001b0298200000000001b02aa200000000001b03a2000403110121210120211c12111c1401451c5c200000603184d32204101100141013000414120024118140141a31838330300610111010161011201006118113010061281100100612c150141a3183930220510110001510123020061412202006118130000514120002511810118170141a31838382102003121100001610121131300005111401631f3e1b300220610110000161012000006118120000261181120000614150141a31838212000501a2000050282000050320005101100015101200005118130000514140141a3183813100100181212101000118101212400011811f11030000711d1401631f3a1b21000007101200000271411110110210000181411000006118150141a318383c20004010103100181212001100118101202410011811f131000511d1401631f3a1b102000610120024141111011000006118110100000181412200026118160141a318384a2000401e210120025111100002620121131300005111401631f3e1b18c2000400001901c20000503002051011000151012200051181300005141200025118150141a3183830002061412000206118130002061011000016101302000614120200061181300000614120000261181180141a31838300002071413000020710110000017101300200071412000000711813000000714120000027118170141a31838100000171012113130000007111301631f3e1b620000501820000501e20000501c21022020320041413200410110014101302041412020411813000414120024118101181180141a3183810200027121200100171011000002713130004111401631f3e1b130200610110001510110300207141200005118120002511811001000714160141a318382e2000401010006101200000613130004111301631f3e1b2a2003010001510121131300005111301631f3e1b620000501820000503200051011000151012020051181300005141200025118150141a318381001200218111101001021812120010001181011000000218131300005111501631f3e1b14020007301101310110100300181411001006118110010261181100100001814160141a3183838200040100200071111010000720110001007131300005111401631f3e1b5a20400501010026201211311010006111301631f3e1b2840002501c200005043000362414300016201100035201212002614121200161181300035241100035118170141a31838200000171010111100000271310121401631f3e1b300015201100035201101200271411200151181100035118150141a318383c20004022020100000071214010001720110000511f1140000611d1401631f3a1b3000018640110100186401411181101004621812102006724150141a318384a200040100000640121131100005111301631f3e1b4bc600018018221904c4020050221042101a2103b2c2003073c4a)
    (.tree 0x30231012110110031011221014012d292f332212110212130212121121122313101311323121102311a1180164c291b2e200040311012121012111c1301451c32f100002000001b0184d33300510121110161011032301712c1101210071181131005128150141a3323015118e11104302714a112100514a13312100714a121043007118f112100514b1121015118f111101007118e118016283d19c200000000001b018333005101111015101132301612c111210061181131005128150141a3181c82000006039222041181322041011001410122200511812000411813000414120024118170141a318382c2101001410110004111013120004121401631f3e1b282000050302000610110000161012000006118130000061412000026118150141a3183810000161011000006111211312000006121401631f3e1b2e20000501000151011000051110131200005121401631f3e1b1c2000050200205118130020510110001510122000511812000051181300005141200025118170141a318381000151011000051110131200005121401631f3e1b1e20000501c210220203020051011000151012000051181300005141200025118150141a3183810001510110000511121131200005121401631f3e1b2e2000050012110014101013130004111401631f3e1b18200005020200061181302000610110000161012002006118130000061412000026118160141a31838100001610110000061112000051312000006121401631f3e1b2820000501000151011000051110131200005121401631f3e1b1c20000503200051012200051181300005141200025118140141a318382200000018118132000000181011000000118101220020001811812000000018118130000000181412000000218118170141a318381000000118101100000001811120000061312000000018121401631f3e1b28200005030000000019101100000001191012000020001911812000000001911813000000001914120000000219118160141a318381000000011910110000000019111200000001813120000000019121401631f3e1b2a20000501000000118101100000001811120000061312000000018121401631f3e1b282000050220201000016101100000611101312000006121401631f3e1b1c2000050382000050221042101a2103b2c2003073c4a))
  (.cut 5 12
    (.tree 0x221310131101220141012111c12002411c1501451c2213101311012020151012111c120002511c1501451c1000004711c1200000171011000000711c12111c1401451c31010061011110002710110031013012d292f5a200040311012002016101200100611c12111c1401451c6e200000601cc200000000001b01f8200000000001b031101212101102311c12102411c1401451c31101212101102311c120102511c1401451c31101212101200000611c12000016101102311c1501451c1000306101100112610101013012d292f1da200000000001b0298200000000001b02aa200000000001b03a2000403110121210120211c12111c1401451c5c200000603184d3220410112224141100141013000414120024118150141a3183830303007101101010171011020100711811030100712811000100712c150141a318392202006118123020061012102026141100015101203020071412020200711813000051412000251181180141a318383a21030220514120220511813022051011022251411000151012302006141220200611813000051412000251181190141a318382a21012001127121201011171012000111711f130110511d1401631f3a1b30022061011002226141100001610120020061181130000071412000026118160141a318383e2000401000026111100001610121131301631f3e1b620000501a200005028200005030300007101101000171011020000711811030000712811000000712c150141a318392300006101210002614110001510120300007141202000071181300005141200025118170141a318382e210320005101120025141100015101230000614122000061181300005141200025118170141a318382a21011010027121201100171012241001711f131000511d1401631f3a1b1020006101200241411110110000061181110000071412200026118160141a318383c200040100025111100002620121131301631f3e1b18e2000400001901c20000503002051011002251411000151012200051181300005141200025118160141a31838300020614120002061181300020610110002261411000016101302000614120200061181300000614120000261181190141a3183812000032181212010001118101200000111811f1300010611d1401631f3a1b30000207101100002271411000001710113002000181412002000711812000000711811300000018141200000271181180141a318384a200040100002271111000001710121131301631f3e1b420000501820000501e20000501c21022020320041412200411813200410112024141100141013020414120204118130004141200241181190141a3183822002007118164104007201120020271411000001710132100227141220002071181200000271181110025141180141a31838100000271111000001710121131301631f3e1b620000502000200711816010400720110002027141100000171013010022714120000207118120000027118170141a31838100000271111000001710121131301631f3e1b620000502202011000511112000520110000513130004111401631f3e1b3c1400401820000503200051011200251411000151013020051412020051181300005141200025118170141a318381000026111100001610121131300005111401631f3e1b3004001720120024141100000372011100201714110002017118110000037118160141a31838100000172012113121000007111301631f3e1b4a4020050212000501c2000050100015101300005141200025118130141a3183811000003181211010000118101200141111000000218131401631f3e1b3000001720110000037201100200171181110000021814110000037118150141a31838282000403000000418501311411003420131118110002004183181110020021814160141a318382112110000002185012113110000007111401631f3e1b2ac20001a16441904c4020050104000001820110000261411000016101200002611812000006118150141a3183810000000182011000000018111211311001000018121401631f3e1b28820004442219024000007121100000071012200000713141000007111401631f3e1b3a202005001200050382000050221042101a2103b2c2003073c4a)
    (.tree 0x3110140106531c15021454012111c140100531c1501451c111832120212014520101013012d292f7820000000180300265112023101c42140210012510101014012d292f01013110141018431f11c2201035132024100431f11c22111c1601451c1ac102000001801d8200000603100005101100241012012d292f3100041212100422130024121101041311112185431013101213302652312210002511a1190164c291b4a20004031101200141012000411c12111c1401451c339100002000001b0481a075070180001b012024101202310101013012d292f31101220141012111c1301451c4f100002000001b0162112020101100241013012d292f31101200141012111c12000411c1401451c1d100002000001b01e20203389300200000001b0184d3330410111114101121105118131104128112111512c150141a3110330614a123314118e13323316118e1114112614a12110414a1332110614a12110414b11241106118f121114118f112110514a11101106118e11b016283d14330511811211051181102331612c11021106118131104128150141a318e200000601b8200000000001b01839222312110014101100041110131401631f3e1b2820000503300000710111000017101200001612c112000007118113000007128150141a31839202000611813020006101100001610122000007118130000061412000026118160141a3183838210102002611122002512110000161011000006111200005131501631f3e1b2c20000501000151011000051110131200005121401631f3e1b1c2000050200205118130020510110001510122000511812000051181300005141200025118170141a318382221211000151011000051110131401631f3e1b1e20000501c2102202020020061181300200610110000161012000206118130000061412000026118160141a3183810020261112020251211000016101100000611121131501631f3e1b2e200005010001510110000511120004131200005121401631f3e1b1a2000050120241110121100141010131401631f3e1b18200005030200061011000016101200200611812000006118130000061412000026118160141a3183822002512110000161011000006111200005131401631f3e1b2a20000501000151011000051110131200005121401631f3e1b1c20000501200151012200051181300005141200025118140141a3183830000061012100001710130200061411020000218118140141a3200002614a11104000021914a13302000021914a1200000614a13302000001914a11204020001914b1200002614b11304000001914a11100000001914a119016283d300000610113200000181181302000614110020200019118110020000219118150141a31ce200000601fc200000000001b018300000610110000261411000016101302000614112000027118150141a31818a20000060381000016101100000611101312000006121401631f3e1b1c2000050382000050221042101a2103b2c2003073c4a))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_three_same_7 : FanAboveInsideHighDone (fanAboveBothOut 4 false 3) [(0, 16), (0, 8), (8, 16), (8, 16), (4, 8), (8, 16), (14, 16), (0, 8)] := .plan rfl (by decide) (.tree 0x31101220141012111c12002411c1401451c311012020151012111c120100511c120002511c1501451c21101110002610110031013012d292f311012002016101200100611c12111c1401451c6e200000601cc200000000001b01f8200000000001b03110120014101102311c1301451c31101200015101102311c120102511c1401451c310000610121101110102610101014012d292f31101220000171011200000711c1102311c1401451c1001051011010012710110000061013012d292f1e2000407e20000060298200000000001b02aa200000000001b03a2000403110121210120211c12111c1401451c5c200000603184d3220410112224141100141012200411812000411813000414120024118170141a318382302006101210202614110001510122020261181203020071412020200711812000051181300005141202000271181190141a3183821101017101203005118111201007118113010061281100100612c150141a318392e200000000190202205118130220510110222514110001510123020061412202006118120000511813000051412000251181190141a318382e2103000300710121000101181011010001001911811000100712811110001001912c150141a32130003001914b130003017118e133300030119118e11100003001914a11110001021914a11000100714a13310001001914a11000100714b121100010019118f110001017118f131100010019118e11b016283d1ca200000000001b0183000300710110001017101110001001811811000100712c110101007128150141a3181ac200000603910201001021a14a11201001001914a130201001001a14a1101001001814b110010003001a14a120101001001a118f11010010118118f130001001001a118e110001001001a118e119016283d3003006101201001011810110001001001a11811001006128110001001011a12c150141a319100002000001b033203003011a118e111201001021a14a1201001001814a133201001001a14a1101001001814b112101001001a118f11010010118118f11001001001914a113001001001a118e119016283d10030030019118112010010019118110001001001a118110001001011a12c11101006128150141a37a200000601a8200000000001b0300300610120001001011a101100100100191181100100612811001001011912c150141a20020061412002006101111012000200714122000000011a10122000000021a141014170146a782000006033003016118e133003003011a118e111010003001a14a111001001021a14a1100100614a133001001001a14a1100100614b112001001001a118f11001016118f113001001001a118e11a016283d1003003001911813003026118110010010019118110003007128110001001001a118150141a31aa200000601b8200000000001b03e20000000180183938210220314122031012000001710120020061410141100000021811811100000018118170141a3110000021814a12114a1014a1330000001814a1200200614b1210000001814b12114b1110000001814a118016283d1da200000000001b0182203141220310111101200200614120020061181100000071181100000271181100005141180141a3181ce20000060382c2101a200005028200005033000061013100016128111000161011120000711811100000712c150141a3113000001814a13200016118e1110400001814a1111400021814a1120000614a1331200001814a13312000018118e1120000614b11214000018118f11200016118f11110000018118e11b016283d1340000711813100016128111200007118110120000181181100000612c150141a319c200000601c8200000000001b0183922000511813200051011200251411000151012200006118120000511813000051412000251181180141a318382e21020004101200000171011000000018118110000061411020000218118150141a3014a1110000021814a1200002614a1210000001814b1330000001814a1014b1200002614b1312000001814a118016283d1ae200000000001b0182000410111101100000071181100000614112000027118150141a3181ac200000601110000712911100002712e11110002712911200000712b1331000071291100005129120000512d1701631e68200000031811a12001000318151101000001811f120310000181291110000001812b12112f1210100001812e1701631e6821141100000614110000000181181100000021811811010000714150141a31819a200000605a2000406e20000000001a0381c2000050202141202101200041012000151012000414101411000026118170141a3210020614b1332000614a1110002614a1330002614a12114a1014a1330000614a1212000614b12000414b1210000614b12114b1110000614a11c016283d1f8200000000001b01820214120210111101200041411200051181100005118101411000251181180141a3181cc20000060381c2102202020031411002006118110004101120000611812021411000206118110000261181014110000061181190141a33120020714a11020202714a13120002714a120000514a13120000714a11110000714b110002514b1100002614a11300000714a119016283d2003141100041012000051181202141014110000027118160141a34c20000060198200000000001b0200314110400511b11821200410111101202141100205118110000511b118210002511810141190141a35f100200000001b01838012110004101013130004111401631f3e1b3820200502200051181320005101120025141100015101202005118120000511813000051412000251181180141a31838200100031810120010000181291112020001812c1100000001812b12112f1200100001812e1601631e6820200061411020200018118112020007101111012002006141200200611811000000018118110000002181181100005141190141a3181da2000006038201000071110121101000071010131300005111501631f3e1b1c20030100200071011110110000200181181100000171411000000218118150141a31100000021914a13300000021914a12114a1014a1200314b11210000011914b12114b11310000011914a118016283d12002000181181100000001811811000002001911811000000021911811100001714150141a31aa200000601bc200000000001b018381100001711101211100000710101313000006111501631f3e1b181200401a20020501c20000501000251411000151012200051181300005141200025118150141a318383000006101100002614110000161012000026118122020007118120000061181300000614170141a318381000016128121000017101200001612c112000007118140141a318392e20000000019041000000182011000000118101200000001811814100100218241220200671181201001614160141a31838100100171012000000011910110000000001a11811001002724110220020061a118150141a311020020061a14a133220020061a14a1220020061814a1014a133000000001a14a1014b122210010021a24a121010010011a14b1220020061814b119016283d1cc200000000001b01810000007201111011000000001911811001002724112200200619118150141a3181ba20000060381a2000050100002611101211000000720101313000006111501631f3e1b1c82000434221901c2000050382000050221042101a2103b2c2003073c4a) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_three_same_8 : FanAboveInsideHighDone (fanAboveBothOut 4 false 3) [(0, 16), (8, 16), (0, 16), (8, 16), (0, 8), (8, 16), (14, 16), (0, 8)] := .plan rfl (by decide) (.cut 2 8
  (.cut 4 4
    (.tree 0x3120110221c120221c1021111c1401451c31810014101120141012012d292f31201200041011111c1301451c39100002000001b0621f360162193601111013012d292f1f8200000000001b03181fb12005026001a04d302101112101302141202118140141a3183830032011110110031181100314140141a3183810210110132011021110131202121501631f3e1b1ac2000400001902a20000503b1aa20000040019073c4a)
    (.cut 2 4
      (.cut 5 12
        (.tree 0x3221011021013021410118140141a31838330041011100410112004118113004128140141a318393023101100310123004141302314130031410118160141a318382a210100310101313003111301631f3e1b1a2000050282000050303041011210410123104118130104128110212c150141a318391200410110004111013120004121401631f3e1b382000050102041010101202118110031411003118150141a3183810004101100313121004121301631f3e1b2c20200502a200040320041011000410132004141300041410118150141a31838104005201010120020514101181014150141a3183810204101110005101013130004111401631f3e1b1982000004001901c200005010004101300041410118130141a31838330000610111000061011200006118113000061281100000612c150141a3183930000510110000510123000061413000051410118150141a318382c20201000000710101181110000614130141a31838101000071012000000713121300007111301631f3e1b1c2003011000061011000006131300005111301631f3e1b41400401c2000050382000050221042101a2103b73c4a)
        (.tree 0x302101210310110204118130214140141a320214a13320414a12140414b120214b11100414a15016283d1ae200000000001b018322101102101120311813021410118150141a31819c20000060381021010131202121301631f3e1b282000050320310110031012203118120031181300314150141a31838100310101312003121301631f3e1b2a2000050100041012200411812000411813000414140141a3183810004101013120004121301631f3e1b2c2000050100041012000411813000414130141a318381000410110004111013120004121401631f3e1b382000050221042101a2103b73c4a))
      (.cut 5 12
        (.tree 0x311012111c12002411c1301451c311012020151012111c120002511c1401451c302310111000261012012d292f31101200100611c120020161012111c1401451c6e200000601cc200000000001b01f8200000000001b031101102311c12102411c1301451c31101102311c120102511c1301451c11000461012110111010261013012d292f31101220000171011200000711c1102311c1401451c1001451011000026101101001271013012d292f1e2000407e20000060298200000000001b02aa200000000001b03a200040311012121012111c1301451c5c200000603184d3203101101310130031410118140141a318383300051011100151011200051181130005128140141a31839302041011001410123000514130204141300041410118160141a318382c2103000051011000151011000051181110005128140141a3183920210111101200005141202141011811000414160141a31838382101a2000050282000050330041011101410111004118111004128140141a318393030051011010151011010051181101005128140141a3183920031011110120214120200514101410118160141a318382e20203c20203200051011000151013200051413000051410118150141a3183812100061212110016101201001611f131000511d1401631f3a1b100200071011110101181110000614140141a3183810100007101200000071311300006111301631f3e1b1820030482000401c20000503000051011000151013000051410118140141a3183830300000181011010000118101102000001811811030000018128140141a330000071012011000011910112000007118113000007128140141a100001610120300000181412102001710120010000119101100000614150146a4a200000603a202031839300000610110000161012300000714130000061410118150141a318382c202021000017101100000271313000006111301631f3e1b100000001810111101011811100000714140141a318381010000018101200000001813113000007111301631f3e1b1e200302c2000401c2000050382000050221042101a2103b2c2003073c4a)
        (.tree 0x3110120131012111c1301451c310431011001410111432013012d292f31105412131161120541312112133054121211311221211123131180164c291b19d100200601fc200000000001b01421110210231012012d292f31043201100241012012d292f31101200141012014411f11c22111c1401451c0100002000001b0318d300002000001b03f8140204000001b0184d33031011113101121041181310312811010412c150141a333200514a111030514a111400514a1210314a1210314b1124105118f1110105118e17016283d14304118112104118110210511813103128140141a31aa200000601ac200000000001b01839101310101312003121301631f3e1b28200005032004101100141012200411812000411813000414150141a3183810014101013120004121301631f3e1b2a2000050300005101210001610132000514110220007118110200007118130000514160141a320000514a13320000714a120200514b12140000714b11100000714a15016283d19e200000000001b018320005101100015101320005141120000611813000051410118160141a3181ca20000060381000151010131200005121301631f3e1b1c2000050300005101100015101200005118130000514140141a3183830000007101100000171012000000711813000000714140141a3183810000017101100000071112113120000007121401631f3e1b2e2000050100001610101312000006121301631f3e1b1c2000050382000050221042101a2103b2c2003073c4a))))
  (.cut 4 4
    (.tree 0x311012100411c1220141012111c1401451c3110122000161012111c1120000611c120002511c1501451c110100271011010051012012d292f31101221310120202017101100002611c12020100711c1501451c1a8200000603e2000401001000218101100000071012012d292f31101230000021811c1210000001811c12111c1401451c18c2000006031010061013023101111000271011003101110000271015012d292f5a200040311012002016101200100611c12111c1401451c6e200000601cc200000000001b01f8200000000001b02121013110120014101102311c1401451c21210131101200015101102311c120102511c1501451c1001010218101110000071012012d292f20000217101311012220000118101102311c1212000001811c1501451c1ac200000601001000018101110100021810110000061013012d292f212101311011000002711c1202000001811c1401451c78200000601e200040100030610121101100112610101014012d292f1da200000000001b0298200000000001b02aa200000000001b03a2000403110121210120211c12111c1401451c5c200000603184d320310112231411013101220311812003118130031412023118170141a31838330005101110015101112000611811300051281112001612c150141a3320015118e133320017118e11114002714a112000514a13312000714a112000514b112140007118f1120015118f111100007118e119016283d13400061181112000611811032001712c1101200071181130005128150141a31ba200000601bc200000000001b01839302041011001410130204141202041181220005118120004118130004141200241181180141a318382c21010002511101211000252010131401631f3e1b100205101100005101200001610110100007118110000514110100027118160141a31120020714a11120002714a13310002714a110000514a13310000714a110000514b12120000714b110002514b11010002714a11112000714a11a016283d1ba200000000001b01810020510111101100205141110020611811100026118113000514160141a31819a2000006038332000501a20000502820000501000251112000151010111100025131401631f3e1b3000410112020007118110022007118110020007118110020027118113000514160141a3312022001814a1102040021814a1312020021814a1202000614a1312120001814a1102200614b1111140001814b1102002614b11002002714a1130140001814a1110100001814a11b016283d30004101202000611811300051411000200218118140141a36a2000006019c200000000001b0320041011202414110014101104400611b1182104000611b11821020026118113000514170141a37b100200000001b018383c20004012030261212011016101100311f13100411d1401631f3a1b200300031811a12000100318151101200001813110001511a12000100318101101200001812b110002512f1201010001812e11801631e681030200710110202514110001510110020000181181130000614110020002181181101000614170141a3185e1002000001903820012007111100100071011200006131301631f3e1b1a200304a20004010002511101211000151010131401631f3e1b62000050182000050320005101120025141100015101220025118122020061181200005118130000514122000261181180141a3183823300061012110016101201005118120101512c112100061181310005128160141a318393a200000000190230400072012000000118101100100000191181300000624110022000219118150141a311200020021a13d111202020021a14a111222020001a14a1201000001814a133201000001a14a1200100001812e11101000001913f1102200021814b11002200021914a12001000001914911a016283d102202000191181120100000191181300000624110002200021a118140141a33e2000006019c200000000001b0230400072012002414111101100100000191181300000624110022000219118160141a3102002614a133001020021a14a111002020021a14a133001000001a14a1100000614b111000000001a14a112002000001a14b1220002614b11001000001914a119016283d2002414110010000019118110101020021a11b1300000624110001000001a118150141a31882000006019e200000000001b04c200000001801838225000071110121101000071011000006131401631f3e1b1c20030100025111012110000262010131401631f3e1b1982000400001901c20000501000151012200051181300005141200025118140141a31838230000071012100002714110000161012200002711812020000018118120000061181300000614170141a31838211000011810120000061181200001612c11120000018118113000007128150141a318393c2000000001903000006101100002614110000161012200000711812020006118130000061412000026118170141a31838382020230000001820120000000011a10130000007241101010000021b118140141a3330010000021b14a1110020000021b14a11000000714a1330010000001b14a1210020000001b14b11010000021914b1101010000021b14a1110000000001b14a118016283d1de200000000001b0182300000018201211411110110010000001a11813000000724111010000021a118160141a3181be20000060385230000001920121000000011a10110100000019141100022000021b118140141a31010000021914a1112020000021b14a1330022000021b14a11010000001914a1331010000001b14a1212020000001b14b12200002714b1111012000001b14a118016283d1de200000000001b01100001710152300000019201211411033000001914111010000001a118110022000021a118160141a31be20000060183818a20000200019022500000181110121101000001810110000007131401631f3e1b1c200302001000011911d120100000119101102000001811f130000000019121401631f3a1b3000000118201100000031814120000000021a101100100000011b118111000000119141100100000031b118160141a31100200000001c14a11100200000041c14a13300100000031c14a1100000011814a13300100000011c14a13301100000011c14a1100020011814b11201200000021c14b1100000031814b1100100000031b14a11101000000001c14a11b016283d110200000001b1181130100000011b1181230000003192411000100000011c11811000100000031c118150141a31ba200000601dc200000000001b01830000001182012114110000003182011100000011914110100000031a118150141a3187a20000060384a2000401000000118111012110000001182010131401631f3e1b4a402005019a2000400001901c2000050382000050221042101a2103b2c2003073c4a)
    (.tree 0x31101220141012111c12002411c1401451c311012020151012111c120100511c120002511c1501451c21101110002610110031013012d292f311012002016101200100611c12111c1401451c6e200000601cc200000000001b01f8200000000001b03110120014101102311c1301451c31101200015101102311c120102511c1401451c310000610121101110102610101014012d292f31101220000171011200000711c1102311c1401451c1003051011010012710110000061013012d292f1e2000407e20000060298200000000001b02aa200000000001b03a20004021210120211c12111c1301451c5c200000603184d320310112231411013101220311812003118130031412023118170141a318382030006101201002614110014101202002611812000411813000414120020027118170141a318383010016128121010017101200041181110200071181100000612c150141a318394e2000000001902300051012100251411001410122002511812202000711812000411813000414170141a3183820110017101101200071181130005128110000512c140141a318392e2000000001903c21030204101102241411001410130204141202041181220005118120004118130004141200241181190141a318382c210300005101100015101110000611811000051281110001612c150141a3300015118e11110002714a110000514a13310000714a110000514b112100007118f1100015118f17016283d110000611811010000711811010001712c1110005128140141a319a2000006019c200000000001b01839010120000161012000051412021411000020711811000000711811000002711810141180141a31100002714a12114a1014a13300000714a120214b12100000714b12114b17016283d19c200000000001b018202101111012000051412021412021181100002611811000414170141a31819c20000060383a2101a200005028200005030300510110101510111010061181101005128110100512c150141a318303005101210101610110101007118110100512811110100712c150141a3303015118e133303017118e11100300714a11110102714a110100514a13310100714a110100514b11030010714a121101007118f1101015118f11a016283d1ca200000000001b0181ab10200060392200410111101202041412020051411202006118110000261181014110000061181180141a3303202001814a1303020201814a1101000021814a1303000021814a12114a1014a1303000001814a120200514b1102000001814b12114b1101000001814a11b016283d01013100000711812020414120200514101411000000218118160141a36c200000601000006118120204141202005141014110000027118150141a34c2000006019c200000000001b018383820202003101111012021412200414110002511810141100005118170141a3110002614a12114a1014a1330000614a12200414b1120000614b12114b1110000614a118016283d100005118120214122004141102200611811000206118101411000026118170141a31aa200000601b8200000000001b01838282020320005101120025141100015101220025118122020061181200005118130000514122000261181180141a318381300151281211001610123001512c1201005118112100061181310005128160141a318393a2000000001903030016118e11003003714a1101000614a1101000614b121010037118f131010027118e111110007118e17016283d3000414a1103030021814a1103001001814a11100060001924a1101010021814a1101110001814a11101000714a11201010001914a1103030001814b1101010001814b1101000614b11010100018118f1103030001814b24a21d016283d303000610120101000181181100101000191181101000612c11110006128150141a31be2000006030300061011010016101103030001812f2182101001612c11010006128150141a31e320202200001b01ee102002222001b018391000002714a12114a1014a1202000614b12000000714b12114b13000000714a11000000714a118016283d20004101111012003141202000614110000027118110000514160141a35100002000001b018383820201c20000501000251411000151012200051181300005141200025118150141a31838230000071012100002714110000161012200002711812000006118130000061412020000218118170141a3183810000161281211000011810120000061181112000001811811000000712c150141a318394e200000000190300000610110000261411000016101200002611812020200018118120000061181300000614170141a31838100001612812010000118101200001612c11020000018118140141a31839382000000001903c202011000027111300000071212100001710101313000006111501631f3e1b10000000181012000000011910110000000001a11811000000714110000000021a118150141a3110000000021b14a1330000000021b14a12114a1014a1330010000001b14a1014b1120010000001b14b12114b1110010000001b14a119016283d100000001810113000000001a1181100000020001b118110000007141100000000021b118150141a31aa200000601cc200000000001b0181000000018101111011000000021911811100000714140141a3186e2000006038013120100000181110121101000001810113000007111501631f3e1b1e200301c2000401c2000050382000050221042101a2103b2c2003073c4a))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_three_same_9 : FanAboveInsideHighDone (fanAboveBothOut 4 false 3) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 8), (0, 16), (14, 16), (8, 16)] := .plan rfl (by decide) (.cut 2 8
  (.tree 0x10300510132031412001006101100020071181100022071181300314160141a3200314a13300200714a1200314b12100400714b11100000714a15016283d1ae200000000001b01810300510132031412203118110031011002006118130031411002206118101181180141a3181aa200000603811000510101112002051310121401631f3e1b282003030004101102020611812100051011110006118140141a32000414a1332000614a1214000614b12020414b1111000614a15016283d1fa200000000001b01830004101100041011200051181120205118140141a3181cc20000060381d1400050100310101313003111301631f3e1b1a20000503b1203101210311813003128130141a31839302041011020410120104118130004128140141a318393002051012100206101102001071181300005128140141a3120400101814b1110000101814a1110400101814a1330200101814a1130400101814a120010514b11020010714a17016283d300205101132001071181100200101811813000051281100000612c150141a31cc2000006028a200000000001b018300205101100205101120010611812001051181300005128150141a3186c2000006039100015101100105101211310121401631f3e1b2e20000504e20000505e20000503b4a20000000019030231012102410110201511813003128140141a311001514a1332005118e123201514b1201314b1214005118f110201514a1314005118e17016283d1bc200000000001b0302310112231011201411813003128140141a31a820000060181223128122211a111213112431012111b111214f12114c1701631e68282000050102310111211811111811003128140141a32000026128150152661281012811011026128140141a1000252012100006241134342311101414140146a1e12000022001a031221311010001712811020000711a11020003710110046520110021511b1210001611b110212b110021511a11002151511a01618a13213110022510120002514811000251681300018520111214b1100005118d111216b11010022714811010022716811a0162829e2000000703d100003613120002514811000251681300018520121000461013210046131100005118d1100001616b14210056101210002616811a016283d38200000603820400501300026101101025101200115118120001511811300006128150141a33000000218101200000011811813000000018128130141a3200135131100000021811a11030000218128130002511a11030000418101100000001816d111002461011200003713120001514b120011512b12110022711a1110022612811000000018118d11d016283d3e20000501010000218101200000111811813000000018128130141a3102001371311000000218148110300002181681300025148110300004181012110024710120000361311020011716b1310020613b1110022614812110022716811000000018118d11c016283d2820000505a20004022003010000462011111811121181100005128140141a3122131110000371011010000712911000466201100000611a1100001611b110212b1100020611b120212e110002161511010000712e11b01618a132131100002616811000026148130000186201110002471011114b111216b1110002271481110002271681190162829e2000000703d3a2040050420000502fe422500012001b02a20030184e20000060393b2c20000000019073c4a)
  (.tree 0x3003101110041011030411c1200311c1401451c3140041313400422120031311400421b114004221140042191200311a170164c291b38401003000221b0184d300041011010410112000511c11100051012000411c1501451c31830020007101102000610110000207101200041014012d292f3100040611b101212040206131302000612110000061191110202071191200041311102000711b110200061211102000711911002000711a11b0164c291b3e200040300041013010410120100061012000411c1200020611c1212000611c1601451c349100002000001b0181bf302000604d32000510113000514124000511812202051181120005101220005118133000514170141a3183811000511110000510120204131301631f3e1b5a20200503b2c200304e2003010210121031011021051013012d292f320310120010511c1201205101210311c1401451c1b100002000001b0320310121204101210311c1301451c182000006031869302041012100412c11120410120104118130004128150141a3183930020510120100512c11012051012001051181300005128150141a318393000206101100100612811200100712c1100120610112000107118150141a33320010018118e1114002101814a1332000101814a1200010614b11240000018118f11200010714a11100000018118e17016283d300020610110010061281102001001812c11200010711811020001018118150141a37a200000601ac200000000001b0183910010161011002006111100110610120231310121501631f3e1b2e20000504e20000505e20000503b4e200304a20000000019030231012102410110201511813003128110200512c150141a311401514a1332005118e123201514b1201314b110201514a1314005118e1110005118e17016283d1bc200000000001b030231011223101120141181300312811200412c150141a31a82000006018201025128120002511a12010451013114c130003513110001515b1015f1701631e68301100002191011003422c11020000021910120001000119118130110000019128150141a318102000002191281320000021811a1100000021811a110200000419101111000021814c130000037131221000001815b1100000001815f11031000001915e11901631e6842000050120000021812812000002711a112000004181013114c1300000371311000001715b1015f1701631e682200005010000012181011003422c1102118122210110000000219218111128160141a3181000000021912811000000021911a11100000001913b110000000419101100000021814c11100000001915b1015f1701631e6829932000060300100012191014210000011911812120000001912c11100000121910122000100419128142201000001191181121312c170141a3181310000021914c1310000021811a12300010041913113100000419101311381110000021811b1200000031814f1110000021811a11115817500010061914a11a01631e681820000501d100200601982000006030101196231310102614c1310002611a13101046101110002611b1200003614f1110002611a1111581501706614a11901631e68291002006019c200000601000412e11000412911121313024433810231138111214f1015f12111a1111581120315e11a01631e682b8260031816001a02820000502002411a11114b1200441012100416d1101341313113110104118f11011412b118016283d1023101012812110120024101112118110212c111118170141a32ce2000000018010000261011003128120102510131223510111102511c150141a1110130000061011310006141131001614140146a1e200302000026128101281301522612811011026128140141a111011343423110000061411101414140146a1a12000022001a01ce20000000180330002510110100512811010251012001151181200015118120110512c160141a31100002711812000310712c110002027101110312c11111811000121711811100016128170141a20000302181281221000031812811100016128130141a300000100191281100000101191013021000001910110011000019128140141a1010000018141100002610121010000019141101310121000027101220314160146a31000000221903c12000022001a05100002222221b031015417f13b133300000614813100006168131000161011000236101200001613110104218b16f2200010614b1100021611a110002161681100005118d11b016283d3e200000200190420000502fe422500012001b02a20030184e20000060393b2c20000000019073c4a)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_three_same_10 : FanAboveInsideHighDone (fanAboveBothOut 4 false 3) [(0, 16), (0, 16), (0, 16), (0, 16), (8, 16), (0, 16), (14, 16), (0, 16)] := .plan rfl (by decide) (.cut 5 8
  (.tree 0x101101451973c583182c)
  (.cut 7 8
    (.cut 3 8
      (.cut 2 8
        (.tree 0x211011021010101301451973c5831830221811021191017110211a1401631e1b1973c5e2cd30002060412118112210120211811112c140141a34812210111171011b112211a1401631e1b6e20000501973c5e592001020001902c)
        (.cut 2 12
          (.cut 1 8
            (.cut 4 12
              (.tree 0x200311c120200511c1201451c31000061011102026101200310111020061014012d292f2001006101200311c1201451c5c200000602cc200000000001b03184d200311c1200200611c1201451c200310111020061012012d292f2a8200000000001b03201005101200311c1201451c35e20000060184d4a202301101805201100002071012012d292f320201161624211000407121100002612115601806421202131100020611a110204131100002071212000020711a1190164c291b1ba200000000001b011101806201111018462011202051011000006111100044621110002061112021017012d292f32aa4020000018020010510120211c1201451c33c2000006010030510101016001060711202106041120220001061011001051016012d292f312000307161200020612134300107221303005072211000206131200020611a11110010713110100307221180164c291b38200000000190100305101302101100022611110002061111021011001051016012d292f32a200000001801000020710110002061012012d292f1121011110040711c10220211c1301451c7e100004000001b010051520110002061012021013012d292f1d8200000000001b031ea322004022001b038320202000001b0184d3e20030014a1014b12000414b13000414a11000414a15016283d102101100041181014130141a31c100002000001b02211414811000413f11022414b12000414911000414a15016283d014a1014b120000514b130000514a110000514a15016283d1000452181102101100405218110404521811000052181014160141a328c100004000001b02c100200000001b01a21018383b2c2003021101200312c1301311810128140141a311020514a133021514a1200105118f120104118f113001514a1300005118e16016283d2110112000512c113001511810128140141a37100002000001b02110110000512c11001411c1110015118140141a3110020614a121214a1330021614a111214b111011517f1102118f1210015118c1111001614a118016283d21101100001611811001411c130141a368200000601ca200000000001b02200040620004021101300141181012812000412c140141a321101100015118110000512c10128140141a3110200614a1201314a1330201614a1101314b11201006118f110001514a11300006118e17016283d21101100001611810128130141a37e200000601bc200000000001b01e200040211011001411811000412c10128140141a30118e1101001614a11114a1303001614a11114b11020006118f16016283d211011000016118101281100100612f140141a31cc2000006010014118110101511b120141a33e200000601ba200000000001b03e200000001807a2000000018018393b2c20000000019073c4a)
              (.tree 0x100310120200511c1201451c310000610110020261012003101110200610110020061015012d292f2001006101200311c1201451c5c200000602cc200000000001b03184d200311c1200200611c1201451c124025101200310111020061011020051014012d292f2a8200000000001b03201005101200311c1201451c35e20000060184d4a20230110041012200411812002411810118140141a318382114a1200314a1014b120000514b130000514a110000514a16016283d10031011020051181100025118101410118150141a33c100002000001b018386820000503b3e20030014a1014b12000414b13000414a11000414a15016283d1021011220411811002411810118140141a31c100002000001b02111811021012021181202311810118150141a31a21018383b2c2003021101111181012c130141a318393b2c20000000019073c4a))
            (.cut 4 12
              (.tree 0x2030416120204121102041312020411a1112041311203121320312170164c291b20033516120024512110022513120024511a11022251311203121320312170164c291b100205111104041110212031013012d292f32b32000000019059100200000001b0112101210310120211c1301451c319100002000001b0184d014a1014b12000414b13000414a11000414a15016283d102101100041181014130141a31c100002000001b02011414811000413f11022414b11000414a14016283d014a1014b120000514b130000514a110000514a15016283d1021011000052181014130141a31dc100004000001b02c100200000001b01a21018383b2c20030211013013118101281012c140141a311020514a133021514a1200105118f120104118f113001514a1300005118e16016283d21101130015118101281012c140141a37100002000001b0211011001411c1110015118130141a3110020614a121214a1330021614a110214b111011517f1210015118c1111001614a17016283d21101100001611811001411c130141a368200000601ca200000000001b02200040620004021101300141181012812000412c140141a32110110001511810128130141a3110200614a1201314a1330201614a1101314b11201006118f110001514a11300006118e17016283d21101100001611810128130141a37e200000601bc200000000001b01e200040211011001411810128130141a3101001614a11114a1303001614a11114b11020006118f15016283d211011000016118101281100100612f140141a31cc2000006010014118110101511b120141a33e200000601ba200000000001b03e200000001807a2000000018018393b2c20000000019073c4a)
              (.tree 0x100310120200511c1201451c310202610110200261012003101110200610110020061015012d292f2001006101200311c1201451c5c200000602cc200000000001b03184d200311c1200200611c1201451c102025101200310111020061011020051014012d292f2a8200000000001b03201005101200311c1201451c35e20000060184d4a20230110041012002411810118130141a318382114a1014b120000514b130000514a110000514a15016283d1003101100025118101410118140141a33c100002000001b018386820000503b3e20030102101202311812111810118140141a31000412f11022414b12000414911000414a14016283d22214a1014b120000514b130000514a110000514a15016283d102101100005218120141a328c100004000001b02c100200000001b01a21018383b2c2003021101111181012c130141a318393b2c20000000019073c4a)))
          (.tree 0x42031012021012003101120041014012d292f2200411c1200311c1201451c3a120002000001b03184d1110121004101102225118110002511811000051181014160141a3222314a1204314a1014a133000514a1222314b1014b121000514b1204314b111000514a119016283d1a8200000000001b0181232414a11214414a11010414a133030514a11232414b11010414b123030514b11214414b111010514a119016283d10231011003101104445218110004521811000052181014160141a31ea100004000001b01828c20000260383b1ac200000200190101000071013030200710110002027101100020071014012d292f202012171012030200711c12010002711c1200311c1401451c1aa20000060230200611c1200311c1201451c18c200000602000100710110200511c12010200711c1301451c010120031011110200710111020061014012d292f1f8200000000001b02001006101200002611c110200511c1301451c7a200000602c20004021004101200311c1201451c58200000603184d1000006101102000610120004101220041011100051015012d292f300041011000051012010006101202200611c1111000611c1501451c6e20000060322000511c12000411c1201451c3199101002012001b0184d2010051281100312c110000512c130141a3183901012010006101014110200027118111000007118150141a320000514a13320000714a11100200714a11100202714a1014a13300000714a120000514b1014b12100000714b119016283d1de200000000001b018101310110004101120000611811000026118110000061181014160141a3181c82000006038310000002001a03b1a82000002001904e200303821021101201025101201451c43024201102320111000161013012d292f211012000026101201451c68200000601de200000000001b0320100261211002411102110001610151200161014012d292f21101200001611c12000026101301451c78200000603101025111024000102720111000261013012d292f1200010418231200000011811c11000411f1301451c3200010218231310010072312000102723111101401452b4e200301b82020000018033000000218101100001021810110000022181011103006331302002041823102100010001811f1100000011811c1701451c1c2205007631601103001833120020162310211101401452b1821030000002181011103006331302002041823102100000011811c1401451c6011030018331611030073312002016231021000413111101501452b282020621031302202022001b05100400000001b02dc2040000018018300441013111811102412812001415c120034118121034118130024128170141a34830001510110103510120000511812000251181300015128120000512c11112c170141a35f101015101240104622110000161611010351011010151512401026261111712000006171180163592111a1200202611a1100101612f1012f110101512e1501631e1ea200000000001b01b7e200005019820000505c1ff3002006022210120211c1201451c3184a20000060694a20000000019073c4a)))
      (.tree 0x3121811115101711111a1401631e1b1973c5e111010101201451973c583182ca400020602c))
    (.tree 0x3111812115111171011b12111a1501631e1b1973c5e211010101201451973c583187e200000602c))) (by decide +kernel)

/-- `s` in node `3`, the heavy link on the side of `t`: `34` boxes. -/
theorem fanAboveInsideHigh_three_same : FanAboveInsideHighDone (fanAboveBothOut 4 false 3) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (9, 16), (0, 16)] := .half 6 12 fanAboveInsideHigh_three_same_1 (.half 6 14 fanAboveInsideHigh_three_same_2 (.half 4 8 (.half 7 8 (.half 3 8 fanAboveInsideHigh_three_same_3 (.half 5 8 fanAboveInsideHigh_three_same_4 (.half 1 8 (.half 2 8 fanAboveInsideHigh_three_same_5 (.half 4 4 fanAboveInsideHigh_three_same_6 fanAboveInsideHigh_three_same_7)) fanAboveInsideHigh_three_same_8))) fanAboveInsideHigh_three_same_9) fanAboveInsideHigh_three_same_10))

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideHigh_three_other_1 : FanAboveInsideHighDone (fanAboveBothOut 4 false 3) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (9, 16)] := .plan rfl (by decide) (.cut 6 8
  (.cut 7 12
    (.tree 0x101101451973c583182c)
    (.tree 0x2112c13111c101281202128140141a310312811023128111331013214e4b01012112813111c12112c1203311c150141a2ac200000001803e82000000000001c0318393b73c4a010121101201451973c583182c5a200040))
  (.cut 6 12
    (.cut 4 8
      (.cut 7 12
        (.cut 4 4
          (.tree 0x2110101011221013012d292f1110120211c12111c1301451c4b100002000001b03184d10131012003118120231181014140141a318381223111101310110331713003111401631f3e1b42000050203312812033101011c1100312b13111b1200312e1601631e681110110231181014130141a3181a82000006038282103b182003073c4a)
          (.tree 0x202310122210101012003101401452b110311c1132311c1011c1301451c7820000000001a0010121101202101301452b582000403182200410120004101201452b318101100612b120010061291100312e120030061291210041291100312f1200000612e1701631e1b5c100311c1200000611c11800310631c1011c1401451c31818a20000060100311c120000511c1180310531c1011c1401451c3186a200000601b820000000001a001012200051012003101202005101401452b200105201100025101100041013061153014012d292f1ec200000000001b0318101400610150100061015030006101211000610130120061015012d292f0101201000071012003101301452b3011020730110010027101100005201100020071014012d292f1cc200000000001b04a20030318010121000007101200310120002007101401452b200001072011000006101110005101100020071014012d292f1cc200000000001b0318200000611a120000061511000006131011a1200000610110004101601631e1b6c19d1002006029d3002006002001022001904d10000020001a03300420112004101201042014010430135104101501452b318010143001062012103101301452b10010061011000052011000051013012d292f1cc200000000001b031832001061011200006101400010621813200106128130010512c150141a348011a112000061011400106151300105171200105151140010611a1601631e1b5e20000506c18d100400607d1004006001012003101200125101301452b110000611c1100200611c1310200611c112221c1401451c20031012000006101201452b62000405e20000000001a03010120001261012200106101202005101401452b110000611c110200511c112221c1130200611c1401451c4e20000000001a02000051012003101201452b1c20004031ca2000000018018188200000601ee1004041c661904d10000260694a3c7))
        (.cut 5 8
          (.tree 0x101101451973c583182c)
          (.tree 0x1221013121011121013012d292f2021011111c1201451c7c200000603184d1013141220311812013201300314140141a3183820132011003111111312003121401631f3e1b4a20000501013141200311812013201300314140141a3183820132011003111111312003121401631f3e1b4820000501c20203b1ba14004073c4a)))
      (.cut 7 12
        (.tree 0x20210111101212101301452b100311c1302311c12111c1301451c411011021011221010101102311c15012d292f4c2000401ce200000000001b0318691110101410118130141a318383b4e2003073c4a)
        (.tree 0x101102241102118101410118150141a110320110031012214e4b010120031411103141014140141a2fa200000001802f4103104040001c0318380101112411021410118140141a33013101304330111210120132014214e4b200310111031012003141212118111118150141a39e20000000180348910102200001a018383ed11000500221a03b73c4a)))
    (.cut 7 12
      (.cut 4 8
        (.tree 0x30230061012012210018101300202001811c1200311c120200511c1501451c21024007101100200610110100200181013012d292f1c200040230230071012012010018101300202001811c1200311c120200511c1501451c10240061011020006101100200610110100200181014012d292f1c200040182020230041012010051011201006101200311c120200511c1501451c29c2002000001903000200710110010200181012012d292f230041012200010018101210000001811c1200311c1401451c3820000060300200610111010200181012012d292f3003101203002001811c11000200711c1301451c7a2000006058200040120005101104005101200310111020061014012d292f4e2000401dc200000000001b03023101221005101200311c120200511c1401451c3002006101100102001810110000061013012d292f20003007101203002001811c1200311c1301451c7a20000060120102001810110010202181013002006101100102001810110000061015012d292f3023101203002001811c1200311c1301451c4a200000601a21012000510110002510110400510110200510111220061011102026101202310122004101110200610101011a012d292f4820004028a200000000001b0282103184d20004121100005119130004161334000622114000522112000513101311000052213400052212000411a11a0164c291b1202051011000051011180005201140005201102000610110000061016012d292f319a2000006014000520110200061012012d292f3100041011020410120100061012000411c1401451c359100002000001b02ab300002000001b0184d3300006101111000610121000512c1120000611811300006128150141a318391030000710111000510121102511812022020711812220000711812000051181300005141202110071181180141a318383001051012012010710112000061181102000171181300105128122010512c160141a318392e2000000001903c210100110271411100000710110010007101200110271181220000611812000000711813000000714170141a3183852011007111100100071014201100713130000007111401631f3e1b382000050100205111111005111102000620111004131300005111501631f3e1b1d82000400001903e20000503b1e120040682003031024101101141012002411812220411812000411813000414120224118170141a3183810244111101141012221310121401631f3e1b3a200005030024101110041012002411812020411813000414122004118160141a318381202411111004101013130004111401631f3e1b4820000502200303b38202302403131200313130216120212134031213003121100312120213122031310131120312132031211c0164c291b01011021012003101202101401452b33d100002000001b018690121222313121004131102131110041213100412160164c291b1003101410042012010411c1100311c1401451c339100002000001b0184d1000414a131000514a111100514a11000414b112000514b110000514a16016283d300042011100420111004118112000521811000414150141a319b300002000001b01838230103611a120010061514013006201120002613110101511b110013511a1410001612f1120002612b1201000612e11901631e6810013510130001510130003510130005514130001514112000061181200045118110101510112000261181300035141240124621811b0141a3181b8200000603810110511120100520101310121401631f3e1b2c20002501cc2000400001903b1d82000004001903c1200401821073c4a)
        (.tree 0x202020614111101100000071181014140141a310020514a13300020714a13100000714a110214b12100010714b11100000714a16016283d298200000000001b0222041011110111200061181100005118111000061181014160141a34830002000001a0110020614a1322000614b1330020614a110010513f110214b110000514a120000514917016283d1232051181111010141100000611811003118150141a33e200000601ca200000000001b01000000714a1100020614a13000020714a12000012714b13020000714a110214b16016283d1110122031011100000721811003006118110000514111400007218160141a31bc100004000001b0102011613b1100120614a1100120613d1300320614a120000161481200300614b110214b1110010613f1100000614a119016283d1bc200000000001b0102205141111011100006118101411000006118150141a320214a1110120613d1100120613d1100120614a1100010613f110214b1100000614a12000006149118016283d2ca220000000001b06c20000000001a0220202021011110101411003118140141a31c2000006010000061181100005318120141a31000414a110000514a1100000614a1310000634b1014b110000534a1610000634a17016283d28a200000000001b0110042181111011000053181014140141a36c502006222001b0014a130000514a110000514a111000514b1014b11000414a16016283d100005118131004518120141a32f100002000001b01da200000000001b032030514b122000512e112000514a11000412f11000414b13030424a12020414917016283d20004118111101011811000051181014150141a34e2000006030000514a1014a110000514a110000514b1014b130120534a16016283d014a1300000614a11b00101644b1300100644b1100000614a15016283d01010118110000061181014140141a329100002000001b01b9300002000001b018100200000001b06b8542301e622001b01cc2000000018018383b10004218110000511810128110000512c140141a36010006218110102161181200001612c12000006118140141a316001000182181102241181320000011812c11200000018118113000000181281100000001812c160141a3221020624b1101023617a1201040624a1102030461824a16041000724a11002414b130100107118b12000012714b12010002714a1100000617a11a016283d282102001040724a12021020724b11046424a110010237118d120214a12003046724a141000524a11002414b1100105118b112214b110000514a110000007118d11c016283d5a200005078200005028c200000000021b010000511811000421810128130141a30101200005101014130146a35100002222221b018a302004444221b001013200410112004101014140146a320014101100311810128130141a32e2000000001903e102002222001b0218100534b11000414a131000514a1130015118e1210005118f11002414b111000514a1310005118e118016283d18100411b21821033118113001512c1110005118110004118110004128160141a329100002000001b02100016118e1210000614a1200000614a11000016118e1014b11000006118f12114b1100000624a12114a119016283d10101007418110100000182181012811010000418218110020512c150141a3130001001824b11500020718218e11700010181834a131b00030191844a1330003011844a110001057318e11000000714b11300010118218f11000002714b11000103744a13114a13200020418318e11c016283d1b910400060200001001834b1100000021814a1014a1300000001814a1014b12000000018118f12114b1100000001814a13000000018118e119016283d10100541817010253181100000011812c1100000001811810128150141a31d100002000001b04e200000001801cf300002000001b0100311b21821033118110000511810118101281100025118160141a36e200000601a21010000511811112c1110341810128140141a0101200005101014130146a3100002222221b010000511811112c1111044181011810128150141a0101200005101014130146a3100002222221b01cc2000006031bb704106166221b07c2000000018018393b1c2003073c4a))
      (.cut 5 8
        (.cut 4 8
          (.tree 0x3110121210120014101102311c12102411c1501451c1014410120031011032410121101121241015012d292f1ca200000000001b0104311c1011c1102311c12111c1401451c5c20000000001a0311011020411c120014101102311c12111c1501451c3110101011110121210120210120014101601452b2a2000401104410112304101310241012110121231015012d292f3110120031012403101111012121012001410122214101701452b38200040199211001000221b05820000060318691213101303324112231411213118110332011033118160141a3183812131111013201211310111401631f3e1b1bc40200503033241101311811033201102314140141a318383000410110024141200041181100141013000414150141a3183810024111100141012113130004111401631f3e1b4820000501ce40200501c2103b4a2003073c4a)
          (.tree 0x101101451973c583182c))
        (.tree 0x111412121413114130146a142118112211812111812112c1311281012c160141a2ae200000000001b0348103311c1110311c140100512811c210212811100412c1302128160141a20010511c12010410110031410230030514122010511c132001514160146a6200040110311c12120412c11821021281120312c118220212c13021281012c170141a2b8200000000001b034820104141114041411021412021181260311813021410118170141a35f10004101100041512000417110211b12021711000411a1601631e1b7820200501d11000412001a0100200611811000100712c1300100611811003128140141a311022007118e133021007118e123001007118f121011207118f111004118f121012007118f11001206118f111001207118e118016283d2bc200000000001b0102005118130100511811100100712c1100312811010120712c150141a330321007118e12030100714b11011006118f120112007118f110101207118e15016283d1c8200000000001b01dc2000006033031281370312813000100712811c2110100612c11003128150141a20001007101200010072412200100710110032014401006201244010072413000100714132000107141180146a3c2000401002006118110010061181100312c11003128110100512c1120312c160141a298200000000001b031c8200000601003118e13301006118e11201206118f11101206118e11202006118f11003118f110100514a11302006118e118016283d1010051181121005118110120512c11001006118110200512c1100312c160141a3188200000601002006118e1101005118e1300100614a12001206118f11001206118e12002006118f11003118f1100100614a118016283d3303128101012000410110100512c110120512c1100100611811003128170141a31d100002000001b019d100000000021b02a8200000001804810001061410171015110211a1401631e30000007171011a11020010715112000007171401631e2100010711110002061211001051113000106111210000071313000206131300020612170163592a200306a2000402010052111010051211010411110000513110000512130020512160163595e2000402100421110204121100320110004131100041213020412160163595c2000401b1fe40200506a200005018a20000501973c5e2c))))) (by decide +kernel)

/-- `s` in node `3`, the heavy link on its side: `13` boxes. -/
theorem fanAboveInsideHigh_three_other : FanAboveInsideHighDone (fanAboveBothOut 4 false 3) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (9, 16)] := fanAboveInsideHigh_three_other_1


end Trees

/-! ## From the lower ends to a plan -/

section Plan

variable {V : Type} {K U M h x y : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {σ e b : Bool} {L : Bool → ℕ → ℝ}

/-- **The side links have the lower ends `L`**, and are at most `71/20` times as long; rung `j` is at most `71/20 * 2 ^ j`. -/
structure FanAboveInsideHighEnds (L : Bool → ℕ → ℝ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (K : ℕ) : Prop where
  low : ∀ a, ∀ j < K, L a j ≤ rungsSide c w a j
  high : ∀ a, ∀ j < K, rungsSide c w a j ≤ 71 / 20 * L a j
  rung : ∀ j ≤ K, rungsRung c w j ≤ 71 / 20 * 2 ^ j

/-- **The links lie in the bounds of the box.** -/
theorem fanAboveInsideHigh_box {cl : List (ℕ × ℕ)} (hl : cl.length = 8) (W : FanAboveBetweenWeights fanAboveBetweenWide c w σ (h + 4) U K) (E : FanAboveInsideHighEnds L c w K) (hK : h + 4 ≤ K) (ha : FanAboveInsideIn cl (fanAboveInsideEnd16 L e h)) :
    FanAboveFourIn 4 false (fanAboveInsideHighBox cl) (fanAboveFourLinks c e h 4 w) := by
  intro l hl'
  have hl' : l < 12 := by simpa using hl'
  have q : (0 : ℝ) < 2 ^ h / 4 := by positivity
  rw [show 3 * 4 + 1 = 13 from rfl, fanAboveInterior_unit]
  by_cases l8 : l < 8
  · have get : (fanAboveInsideHighBox cl).getD l (0, 0) = ((cl.getD l (0, 0)).1 * 2 ^ (l / 2) / 4, (71 * (cl.getD l (0, 0)).2 * 2 ^ (l / 2) + 79) / 80) := by
      unfold fanAboveInsideHighBox
      rw [List.getD_append _ _ _ _ (by simpa using l8), List.getD_eq_getElem?_getD]
      simp [l8]
    obtain ⟨a1, a2⟩ := ha l (by omega)
    have link : fanAboveFourLinks c e h 4 w l = rungsSide c w (fanAboveFourSide e l) (h + l / 2) := by
      unfold fanAboveFourLinks; rw [ite_eq_left (by omega)]
    have b1 := E.low (fanAboveFourSide e l) (h + l / 2) (by omega)
    have b2 := E.high (fanAboveFourSide e l) (h + l / 2) (by omega)
    rw [get, link]
    unfold fanAboveInsideEnd16 at a1 a2
    have p : (0 : ℝ) < 2 ^ (h + l / 2) := by positivity
    rw [le_div_iff₀ p] at a1
    rw [div_le_iff₀ p] at a2
    rw [pow_add] at a1 a2
    generalize cl.getD l (0, 0) = u at a1 a2 ⊢
    have n1 : ((u.1 * 2 ^ (l / 2) / 4 : ℕ) : ℝ) ≤ u.1 * 2 ^ (l / 2) / 4 := (Nat.cast_div_le (α := ℝ)).trans (le_of_eq (by push_cast; ring))
    have n2 : (71 * u.2 * 2 ^ (l / 2) : ℝ) ≤ 80 * (((71 * u.2 * 2 ^ (l / 2) + 79) / 80 : ℕ) : ℝ) := by
      have : 71 * u.2 * 2 ^ (l / 2) ≤ 80 * ((71 * u.2 * 2 ^ (l / 2) + 79) / 80) := by omega
      exact_mod_cast this
    have m1 := mul_le_mul_of_nonneg_right n1 q.le
    have m2 := mul_le_mul_of_nonneg_right n2 q.le
    exact ⟨by simp only; linarith, by simp only; linarith⟩
  · have link : fanAboveFourLinks c e h 4 w l = rungsRung c w (h + (l - 7)) := by
      unfold fanAboveFourLinks; rw [ite_eq_right (by omega), ite_eq_left (by omega), show l - 2 * 4 + 1 = l - 7 by omega]
    have b1 := W.rung0 (h + (l - 7)) (by omega)
    have b2 := E.rung (h + (l - 7)) (by omega)
    have get : (fanAboveInsideHighBox cl).getD l (0, 0) = [(8, 29), (16, 57), (32, 114), (64, 228)].getD (l - 8) (0, 0) := by
      unfold fanAboveInsideHighBox
      rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp
    rw [get, link]
    rw [pow_add] at b1 b2
    interval_cases l <;> simp only [Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ] <;> norm_num at b1 b2 ⊢ <;> constructor <;> linarith

variable [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {Ok : (Sym2 V → ℝ) → Prop} {T : (Sym2 V → ℝ) → ℝ}

/-- **`s` in column `M - 3` or before it**, `M ≥ 4`, `ϑ ≤ 71/20`, the heavy link on any side.  If `s` lies before the window, the two links `top` are not both close to their largest size. -/
theorem fanAboveInsideHigh_plan (H : RungsLadder G B K c) (size : ∀ a j, 0 < L a j ∧ L a j ≤ 2 ^ j) (heavy : ∀ j, j + 1 = M → 9 / 16 * 2 ^ j < L σ j) (W : ∀ w, Ok w → FanAboveBetweenWeights fanAboveBetweenWide c w σ M U K) (E : ∀ w, Ok w → FanAboveInsideHighEnds L c w K)
    (top : ∀ j, x + 3 ≤ j → j + 1 = M → ¬ (7 / 8 * 2 ^ j < L e j ∧ 3 / 4 * 2 ^ (j - 2) < L (!e) (j - 2)))
    (hM : x + 3 ≤ M) (h4 : 4 ≤ M) (hy : M ≤ y) (hy' : y ≤ K) (hU : y ≤ U) (hUK : U ≤ K) (hT : FanAboveThreeGoal G B Ok (c b x) (c e y) T) : FanAboveEndPlan G B Ok (c b x) (c e y) (· ∈ B) T := by
  obtain ⟨h, rfl⟩ : ∃ h, M = h + 4 := ⟨M - 4, by omega⟩
  have all := fanAboveInside_all (e := e) size (heavy (h + 3) rfl)
  by_cases x1 : h + 1 ≤ x
  · obtain ⟨v, v1, v2, v3, rfl, rfl⟩ := fanAboveBoth_number e b (show h ≤ x by omega) (show x < h + 4 by omega)
    have done : FanAboveInsideHighDone (fanAboveBothOut 4 false v) (fanAboveInsideAll (σ == !e)) := by
      have hv : v = 2 ∨ v = 3 := by omega
      rcases hv with rfl | rfl <;> cases (σ == !e)
      exacts [fanAboveInsideHigh_two_same, fanAboveInsideHigh_two_other, fanAboveInsideHigh_three_same, fanAboveInsideHigh_three_other]
    have len : (fanAboveInsideAll (σ == !e)).length = 8 := by cases (σ == !e) <;> rfl
    obtain ⟨cl, A, l1, l2, l3⟩ := done _ all
    exact fanAboveInterior_run_out fanAboveBetween_wide_ok (L := K - (h + 4)) v1 (by norm_num) (fun h => by simp at h) H (by omega) W hUK hy hy' hU (fun w hw => fanAboveInsideHigh_box (l1.trans len) (W w hw) (E w hw) (by omega) l2) (fun _ _ _ h => by simp at h) l3 hT
  · have low : ∃ cl A, cl.length = 8 ∧ FanAboveInsideIn cl (fanAboveInsideEnd16 L e h) ∧ fanAboveInteriorGood fanAboveBetweenWide (fanAboveBothLow 4) (fanAboveInsideHighBox cl) [] A = true := by
      cases g : (σ == !e) <;> rw [g] at all
      · by_cases t : fanAboveInsideEnd16 L e h 6 ≤ 14
        · refine fanAboveInsideHigh_low_same _ fun l hl => ?_
          have hl : l < 8 := by simpa using hl
          have a := all l (by simpa [fanAboveInsideAll] using hl)
          interval_cases l <;> simp only [fanAboveInsideAll, List.getD_cons_zero, List.getD_cons_succ] at a ⊢ <;> first | exact a | exact ⟨a.1, by exact_mod_cast t⟩
        · have t' : fanAboveInsideEnd16 L e h 3 ≤ 12 := by
            by_contra t'
            refine top (h + 3) (by omega) rfl ⟨?_, ?_⟩
            · have := not_le.1 t
              unfold fanAboveInsideEnd16 at this
              rw [lt_div_iff₀ (by positivity)] at this
              simp only [fanAboveFourSide] at this
              norm_num at this ⊢; linarith
            · have := not_le.1 t'
              unfold fanAboveInsideEnd16 at this
              rw [lt_div_iff₀ (by positivity)] at this
              simp only [fanAboveFourSide] at this
              norm_num at this ⊢; linarith
          refine fanAboveInsideHigh_low_top _ fun l hl => ?_
          have hl : l < 8 := by simpa using hl
          have a := all l (by simpa [fanAboveInsideAll] using hl)
          interval_cases l <;> simp only [fanAboveInsideAll, List.getD_cons_zero, List.getD_cons_succ] at a ⊢ <;> first | exact a | exact ⟨a.1, by exact_mod_cast t'⟩ | exact ⟨by exact_mod_cast (not_le.1 t).le, a.2⟩
      · exact fanAboveInsideHigh_low_other _ all
    obtain ⟨cl, A, l1, l2, l3⟩ := low
    exact fanAboveInterior_run_low fanAboveBetween_wide_ok (N := 4) (L := K - (h + 4)) (by norm_num) (by norm_num) H (by omega) W hUK (by omega) hy hy' hU (fun w hw => fanAboveInsideHigh_box l1 (W w hw) (E w hw) (by omega) l2) (fun _ _ _ h => by simp at h) l3 hT

end Plan

/-! ## The instances -/

section Instances

/-- **The corner that stays open**: `j` is the last heavy gap before `t`, at least three columns behind `s`; its link on the side `e` of `t` is above `7/8` of the largest size, and so is, above `3/4`, the link of gap `j - 2` on the other side. -/
def FanAboveInsideHighCorner (L : Bool → ℕ → ℝ) (e : Bool) (x y : ℕ) : Prop :=
  ∃ j, 3 ≤ j ∧ x + 3 ≤ j ∧ j < y ∧ 7 / 8 * 2 ^ j < L e j ∧ 3 / 4 * 2 ^ (j - 2) < L (!e) (j - 2) ∧ ∀ i, j < i → i < y → ∀ a, L a i ≤ 9 / 16 * 2 ^ i

/-- **Rungs `2 ^ i`, the side links of gap `j` anything in `(0, 2 ^ j]`, `1 ≤ ϑ ≤ 71/20`, any two nodes `s`, `t`, any length**, but not in the corner `FanAboveInsideHighCorner`: ratio at most `1999/1000`, by one rule.  `L a j` is the side link of gap `j` on the side `a`. -/
theorem fanAboveInsideHigh_ratio {n : ℕ} {θ : ℝ} {L : Bool → ℕ → ℝ} (size : ∀ a j, 0 < L a j ∧ L a j ≤ 2 ^ j) (h1 : 1 ≤ θ) (h2 : θ ≤ 71 / 20) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) (top : ¬ FanAboveInsideHighCorner L b' x y) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ i) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = L a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ 1999 / 1000 := by
  by_cases old : ∀ j, 3 ≤ j → x + 1 < j → j < y → L false j ≤ 9 / 16 * 2 ^ j ∧ L true j ≤ 9 / 16 * 2 ^ j
  · obtain ⟨I, c, H, hv, e1, e2, e3, g⟩ := fanAboveBetween_next_ratio (size false) (size true) h1 (by linarith) b b' hx hy hne old
    exact ⟨I, c, H, hv, e1, fun a j hj => by cases a; exacts [e3 j hj, e2 j hj], g⟩
  push Not at old
  obtain ⟨j₀, j1, j2, j3, j4⟩ := old
  have j5 : ¬ (L false j₀ ≤ 9 / 16 * 2 ^ j₀ ∧ L true j₀ ≤ 9 / 16 * 2 ^ j₀) := fun h => absurd h.2 (not_le.2 (j4 h.1))
  have p : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (r := fun i => 2 ^ i) (α := L false) (β := L true) p (fun j => (size false j).1) (fun j => (size true j).1) h1 hx hy hne
  have ends : ∀ a, ∀ j < n, rungsSide c I.lo a j = L a j := fun a j hj => by cases a; exacts [e3 j hj, e2 j hj]
  refine ⟨I, c, H, hv, e1, ends, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  obtain ⟨M, m1, m2, m3⟩ := fanAboveBoth_last (fun j => ¬ (L false j ≤ 9 / 16 * 2 ^ j ∧ L true j ≤ 9 / 16 * 2 ^ j)) y
  have k1 : j₀ < M := by
    by_contra h
    exact m2 j₀ j3 (by omega) j5
  have light : ∀ a j, M ≤ j → j < y → L a j ≤ 9 / 16 * 2 ^ j := fun a j hM hj => by
    have l := not_not.1 (m2 j hj hM)
    cases a; exacts [l.1, l.2]
  obtain ⟨σ, hσ⟩ : ∃ σ : Bool, ∀ j, j + 1 = M → 9 / 16 * 2 ^ j < L σ j := by
    obtain ⟨h, rfl⟩ : ∃ h, M = h + 1 := ⟨M - 1, by omega⟩
    rcases not_and_or.1 (m3 h rfl) with g | g
    · exact ⟨false, fun j hj => by obtain rfl : j = h := by omega
                                   exact not_le.1 g⟩
    · exact ⟨true, fun j hj => by obtain rfl : j = h := by omega
                                  exact not_le.1 g⟩
  have E : ∀ w, ChordsOk I'.G Finset.univ I'.lo I'.vartheta w → FanAboveInsideHighEnds L c w n := fun w hw => by
    obtain ⟨k1, k2⟩ := H.ok pos hw
    rw [hv] at k1 k2
    refine ⟨fun a j hj => ?_, fun a j hj => ?_, fun j hj => ?_⟩
    · rw [← ends a j hj]; exact (k1 a j hj).2.1
    · have := (k1 a j hj).2.2
      rw [ends a j hj] at this
      exact this.trans (mul_le_mul_of_nonneg_right h2 (size a j).1.le)
    · have := (k2 j hj).2.2
      rw [e1 j hj] at this
      exact this.trans (mul_le_mul_of_nonneg_right h2 (p j).le)
  have W : ∀ w, ChordsOk I'.G Finset.univ I'.lo I'.vartheta w → FanAboveBetweenWeights fanAboveBetweenWide c w σ M y n := fun w hw => by
    obtain ⟨-, k2⟩ := H.ok pos hw
    have u : ((fanAboveBetweenWide.u : ℕ) : ℝ) = 15 := by norm_num [fanAboveBetweenWide]
    have E := E w hw
    refine ⟨fun a j hj => (size a j).1.le.trans (E.low a j hj), fun a j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun a j hj hM hj' => ?_, fun j hj => (hσ j hj).le.trans (E.low σ j (by omega))⟩
    · rw [u]; linarith [E.high a j hj, (size a j).2, p j]
    · have := (k2 j hj).2.1
      rwa [e1 j hj] at this
    · rw [u]; linarith [E.rung j hj, p j]
    · rw [u]; linarith [E.high a j hj, light a j hM hj', p j]
  obtain ⟨W, hW⟩ := fanAboveBetween_goal H W hx hy (b := b) (b' := b') fun T hT => fanAboveInsideHigh_plan H size hσ W E
    (fun j a1 a2 a3 => top ⟨j, by omega, a1, by omega, a3.1, a3.2, fun i b1 b2 a => light a i (by omega) b2⟩) (by omega) (by omega) m1 hy le_rfl hy hT
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by norm_num) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I' hab.1)⟩⟩

/-- **The same as `min(ϑ, 2) - 1/1000`**, for `2 < ϑ ≤ 71/20`: these ladders give no lower bound `2` there. -/
theorem fanAboveInsideHigh_two_ratio {n : ℕ} {θ : ℝ} {L : Bool → ℕ → ℝ} (size : ∀ a j, 0 < L a j ∧ L a j ≤ 2 ^ j) (h1 : 2 < θ) (h2 : θ ≤ 71 / 20) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) (top : ¬ FanAboveInsideHighCorner L b' x y) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ i) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = L a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ min θ 2 - 1 / 1000 := by
  rw [min_eq_right h1.le, show (2 : ℝ) - 1 / 1000 = 1999 / 1000 by norm_num]
  exact fanAboveInsideHigh_ratio size (by linarith) h2 b b' hx hy hne top

/-- **`t` at most three columns behind `s`, or before it**: no condition on the links. -/
theorem fanAboveInsideHigh_back {L : Bool → ℕ → ℝ} {e : Bool} {x y : ℕ} (h : y ≤ x + 3) : ¬ FanAboveInsideHighCorner L e x y := by
  rintro ⟨j, -, h1, h2, -⟩; omega

/-- **The links on the side of `t` at most `7/8` of the largest size**: no condition on the other side. -/
theorem fanAboveInsideHigh_side {L : Bool → ℕ → ℝ} {e : Bool} {x y : ℕ} (h : ∀ j, 3 ≤ j → x + 3 ≤ j → j < y → L e j ≤ 7 / 8 * 2 ^ j) : ¬ FanAboveInsideHighCorner L e x y := by
  rintro ⟨j, h0, h1, h2, h3, -⟩; exact absurd h3 (not_lt.2 (h j h0 h1 h2))

/-- **The links on the other side at most `3/4` of the largest size**: no condition on the side of `t`. -/
theorem fanAboveInsideHigh_other {L : Bool → ℕ → ℝ} {e : Bool} {x y : ℕ} (h : ∀ j, x + 1 ≤ j → j + 2 < y → L (!e) j ≤ 3 / 4 * 2 ^ j) : ¬ FanAboveInsideHighCorner L e x y := by
  rintro ⟨j, h0, h1, h2, -, h4, -⟩; exact absurd h4 (not_lt.2 (h (j - 2) (by omega) (by omega)))

/-- **All side links `7/8 * 2 ^ j`**: every gap is heavy, and the ladder is not in the corner. -/
theorem fanAboveInsideHigh_heavy (e : Bool) (x y : ℕ) : (∀ j : ℕ, (9 / 16 * 2 ^ j : ℝ) < 7 / 8 * 2 ^ j) ∧ ¬ FanAboveInsideHighCorner (fun _ j => 7 / 8 * 2 ^ j) e x y :=
  ⟨fun j => mul_lt_mul_of_pos_right (by norm_num) (by positivity), fanAboveInsideHigh_side fun _ _ _ _ => le_rfl⟩

/-- **The corner is not empty**: all side links `2 ^ j`, `y ≥ x + 4` and `y ≥ 4`. -/
theorem fanAboveInsideHigh_open (e : Bool) {x y : ℕ} (h : x + 4 ≤ y) : FanAboveInsideHighCorner (fun _ j => 2 ^ j) e x y := by
  have p : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
  exact ⟨y - 1, by omega, by omega, by omega, by linarith [p (y - 1)], by linarith [p (y - 1 - 2)], fun i h1 h2 => by omega⟩

end Instances

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInsideHigh
