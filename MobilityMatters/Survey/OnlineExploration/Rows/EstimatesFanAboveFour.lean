module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveThree
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with links and rungs `2 ^ i`, `s` and `t` any two nodes, `ϑ ≤ 15/4`

Hub task #7851 (continues `EstimatesFanAboveThree`, #7832), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task is proved**: for `17/5 < ϑ < 941/251` and `t` in one of the last `13` columns (in fact in any column) one rule has ratio at most `1999/1000`, for `s` anywhere and for every length.  So growing links with rungs `2 ^ i` give no lower bound `2` for any `ϑ` in the open range of row E2.
Item (2), a value above `17/5`, is contained in it: the value here is `15/4`.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.  One side link of gap `j` is `2 ^ j`, the other one anything in `(0, 2 ^ j]`, on either side; rung `i` is `2 ^ i`.

1. `fanAboveFour_ratio`: for `1 ≤ ϑ ≤ 15/4` and any two different nodes `s`, `t`, the rule `fanAboveLastRule (1999 / 1000)` has ratio at most `1999/1000`.
2. `fanAboveFour_two_ratio`: for `2 < ϑ ≤ 15/4` this is `min(ϑ, 2) - 1/1000`.  The gain depends neither on `ϑ` nor on the length.
3. `fanAboveFour_last_columns`: item (1) in the words of the task.

## Proof

*Where three gaps stop being enough.*  Let `K` be the last column and `e` the side of the end in it.  With `ϑ` up to `15/4` a robot that looks at the last three gaps is still good enough for all places of `s` and `t` but one: `t = (e, K)`, `s` before the last three gaps, and the long links of these gaps on the sides `e, !e, e`, or `!e, e, e`, or `!e, !e, e`.  Here the robot looks at the last four gaps.  (That three gaps fail for the first and the third of these patterns is a computation, see below; that four are enough for all of them is proved.)

*The plans are decision trees* (`FanAboveFourTree`).  Seen from column `h = K - N`, the nodes behind it have the numbers `2 i` (column `h + i`, side `e`) and `2 i + 1` (side `!e`); the links have the numbers `2 i`, `2 i + 1` (gap `h + i`), `2 N + i` (rung `h + i + 1`) and `3 N` (the way around column `0`).  Weights are compared with whole numbers in units of `2 ^ h / 4`.
In a node of the tree the robot compares one link (`cut`) or a combination of links (`split`) with a number, or walks to another node by the cheapest of some ways (`go`), or walks home by the cheapest of some ways (`done`).  It may only use links at nodes that it has visited; this is part of the test.
A leaf carries a certificate: combinations with natural coefficients of the possible prices and of the comparisons made before.  `fanAboveFourLeaf` runs through the classes of tours gap by gap from the last one, with whole numbers, and checks that for each class one of the combinations is at most `1999/1000` times its share of the tour.

*One lemma instead of many.*  `fanAboveFour_tree` and `fanAboveFour_price` say once and for all that a tree that passes the test (`fanAboveFourGood`) is an online plan with ratio `1999/1000`.  The theorems `fanAboveFour_good_…` are the runs of the test, by the kernel (`decide +kernel`).

*The gaps before column `h`* (`fanAboveFour_below`).  As in `EstimatesFanAboveThree` there is a reserve in proportion to `2 ^ h`, and it goes from gap to gap.  In units of `2 ^ h / 4000` it is `4040, 30000, 9050, 15060` (passages of robot and tour on a side of gap `h` even; even and joined; odd; odd and joined), and `-3996, -3996, -11992, 15000` if the robot passes every side link there once.

*The cases* (`fanAboveFour_plan`), with `K ≥ 2`:
* both ends in the columns up to `K - 2`, or on different sides in the last two columns: the fixed walk of `EstimatesFanAboveLast`;
* one end in column `K - 1`, the other before it, or both on one side in the last two columns: two gaps;
* one end in column `K`, the other in the columns up to `K - 2`: three gaps, or four as said above; ladders with two or three gaps are looked at as a whole.

One gap (`K = 1`) has the fixed walk.

## By computation (no theorem rests on this)

Local C++ and Python, about `29` CPU-minutes of search in total.  The trees, their certificates and the reserves were found this way; what is said about them above is then proved in Lean, where the search plays no part.
* At `ϑ = 15/4`, with weights on random grids, looking at three gaps seems to fail in one place only, the one named above: the robot is above twice the tour by up to `0.68` (in units of the first of these gaps) for the pattern `!e, !e, e`, and by about `0.07` for `e, !e, e`; for `!e, e, e` it is below by about `0.13`, so three gaps may be enough there; the proof uses four.  For `!e, !e, e` the excess is about `0` at `ϑ = 18/5` and `-0.58` at `ϑ = 7/2`.  This is evidence on grids, not a proof.

## Status

"Ladder" means `RungsLadder`, "weights" means `FanAboveFourWeights`, "place" means `FanAboveFourPlace`, "passages" means `FanAboveFourPasses`, "bounds" means `FanAboveFourIn`, "goal" means `FanAboveThreeGoal`.  No source has any of these; they are our own.

| Lean | content | status |
|---|---|---|
| `FanAboveFourTree`, `FanAboveFourJob`, `FanAboveFourRow`, `fanAboveFourCheck`, `fanAboveFourLeaf`, `fanAboveFourGood` and the functions before them | trees and the test | DEFINED |
| `fanAboveFourTree…` | the trees | DEFINED |
| `fanAboveFour_add`, `_mul`, `_bump`, `_ev_…`, `_sum`, `_top`, `_shift`, `_beq` | linear forms and numbers | PROVED (hypotheses: about numbers only) |
| `FanAboveFourUp.…`, `fanAboveFour_le`, `_old`, `_put`, `_more`, `_part` | the lists of classes of tours | PROVED (hypotheses: about numbers and lists only) |
| `fanAboveFour_rows`, `fanAboveFour_leaf` | **the test at a leaf is sound** | PROVED (hypotheses: a unit `≥ 0`, passages, links in their bounds; for `_leaf` also a passed test and a bound for the part before column `h`) |
| `fanAboveFour_leg`, `_side_two`, `_step`, `_walk`, `_unseen`, `_seen`, `_known`, `_cheapest` | ways and what the robot knows | PROVED (hypotheses: ladder and neighbouring nodes for `_step` and `_walk`; what is seen for `_seen`, `_known`; known differences for `_cheapest`) |
| `FanAboveFourIn.set`, `fanAboveFour_form` | bounds and certificates | PROVED (hypotheses: about numbers only) |
| `fanAboveFour_tree` | **a tree that passes the test is a plan** | PROVED (hypotheses: ladder, `h = 0` for whole ladders, a last leg, the price at the leaves, a passed test, and the state of the robot) |
| `fanAboveFour_first`, `fanAboveFour_next`, `fanAboveFour_gap` | the reserves from gap to gap | PROVED (no hypotheses for the first two; numbers only for the third) |
| `fanAboveFour_below` | **the gaps before column `h`** | PROVED (hypotheses: weights, the passages of a tour, the same ends up to column `h`; for the second set of reserves both ends behind column `h`, on different sides) |
| `fanAboveFour_price`, `fanAboveFour_box` | **price against a tour**; the bounds at the start | PROVED (hypotheses: ladder, weights, place, bounds, a passed test at the leaf, a tour; for `_box` at most four gaps and weights) |
| `fanAboveFour_same`, `_place_top`, `_place_whole` | the numbers of the nodes | PROVED (hypotheses: numbers in range) |
| `fanAboveFour_run`, `_run_low`, `_run_back`, `_run_top`, `_run_whole` | from a tree to a plan with a price | PROVED (hypotheses: ladder, weights, at most four gaps looked at, the place of the ends, a passed test, goal) |
| `fanAboveFour_fixed_two`, `_fixed_one`, `fanAboveFour_good_…` | **the runs of the test** | PROVED (by the kernel; hypotheses: only the pattern of the long links where it is named) |
| `fanAboveFour_fixed_low`, `_fixed_top`, `_fixed_short` | **the fixed walk** | PROVED (hypotheses: ladder, weights, the place of the ends, a tour; for one gap two different nodes) |
| `fanAboveFour_goal` | from plans with a price to a ratio | PROVED (hypotheses: ladder, weights, a plan for every goal) |
| `fanAboveFour_plan_out`, `_plan_in` | **one end in the last column** | PROVED (hypotheses: ladder, weights, the other end before the last two gaps, goal) |
| `fanAboveFour_plan`, `fanAboveFour_plan_short` | **the plan** for two gaps or more, and for one | PROVED (hypotheses: ladder, weights, two different nodes) |
| `fanAboveFour_ratio` | **links and rungs `2 ^ i`, `1 ≤ ϑ ≤ 15/4`, any `s`, `t`** | PROVED (hypotheses: shorter links in `(0, 2 ^ j]`, rungs exactly `2 ^ i`, two different nodes) |
| `fanAboveFour_two_ratio` | **the same as `min(ϑ, 2) - 1/1000`** | PROVED (hypotheses: the same, `2 < ϑ ≤ 15/4`) |
| `fanAboveFour_last_columns` | **item (1)**: `17/5 < ϑ < 941/251`, `t` in the columns `n - 11, …, n + 1` | PROVED (hypotheses: the same, with this `ϑ` and `t`; the place of `t` is not used) |
| none | that three gaps are not enough for some patterns | NOT STATED: computation only |
| none | [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. `ϑ > 15/4` on these ladders.  (For `ϑ ≥ 941/251` row E2 itself holds, by other instances: `ratio_ge_upperI`.)
2. Rungs that are not exactly `2 ^ i`: for longer rungs see `fanAboveLast_rungs`; shorter rungs are open.
3. Gaps in which both side links are below `2 ^ j` (for `ϑ < 3` see `fanAboveLast_ratio`).
4. The bound `ϑ` of row E2 for `ϑ ≤ 1999/1000`: there `1999/1000` is not below `min(ϑ, 2)`, so the ratio proved here says nothing against that bound.
5. Growing links with a factor other than `2`; graphs that are not ladders; randomised algorithms; lower bounds; row E2 itself.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveFour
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

/-! ## Trees and their test -/

/-- **A decision tree for the robot.**  `cut l z`: is link `l` at most `z`?  `split c z`: is this combination of links at most `z`?  `go`: walk to the next node by the cheapest of these ways.  `done`: walk home by the cheapest of these ways; the second list is a certificate for the price. -/
inductive FanAboveFourTree where
  | cut (l z : ℕ) (L R : FanAboveFourTree)
  | split (f : List ℤ) (z : ℤ) (L R : FanAboveFourTree)
  | go (ps : List ℕ) (T : FanAboveFourTree)
  | done (ps : List ℕ) (cs : List (List (ℕ × ℕ) × List ℕ))

/-- The sum of two forms. -/
def fanAboveFourAdd : List ℤ → List ℤ → List ℤ
  | [], g => g
  | a :: f, [] => a :: f
  | a :: f, b :: g => (a + b) :: fanAboveFourAdd f g

/-- A multiple of a form. -/
def fanAboveFourMul (z : ℤ) (f : List ℤ) : List ℤ := f.map (z * ·)

/-- One more passage of link `l`. -/
def fanAboveFourBump : ℕ → List ℤ → List ℤ
  | 0, [] => [1]
  | 0, a :: f => (a + 1) :: f
  | l + 1, [] => 0 :: fanAboveFourBump l []
  | l + 1, a :: f => a :: fanAboveFourBump l f

/-- The nodes of a way, written as the digits of a number, the first one last, with a `1` in front. -/
def fanAboveFourDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => if n < 10 then [] else n % 10 :: fanAboveFourDigits k (n / 10)

/-- The link between two neighbouring nodes. -/
def fanAboveFourLink (N u v : ℕ) : ℕ := if v = u + 2 then u else if u = v + 2 then v else if u / 2 = 0 then 3 * N else 2 * N + u / 2 - 1

/-- Two nodes are neighbours. -/
def fanAboveFourNext (N u v : ℕ) : Bool := decide (u < 2 * N + 2) && decide (v < 2 * N + 2) && (decide (v = u + 2) || decide (u = v + 2) || (decide (u / 2 = v / 2) && decide (u ≠ v)))

def fanAboveFourWalkOk (N : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | u, v :: p => fanAboveFourNext N u v && fanAboveFourWalkOk N v p

def fanAboveFourWalkEnd : ℕ → List ℕ → ℕ
  | u, [] => u
  | _, v :: p => fanAboveFourWalkEnd v p

def fanAboveFourWalk (N : ℕ) : ℕ → List ℕ → List ℤ
  | _, [] => []
  | u, v :: p => fanAboveFourBump (fanAboveFourLink N u v) (fanAboveFourWalk N v p)

/-- The robot has seen link `l`. -/
def fanAboveFourSeen (N : ℕ) (whole : Bool) (vis : List ℕ) (l : ℕ) : Bool :=
  if l < 2 * N then vis.contains l || vis.contains (l + 2)
  else if l < 3 * N then vis.contains (2 * (l - 2 * N + 1)) || vis.contains (2 * (l - 2 * N + 1) + 1)
  else if l = 3 * N then whole && (vis.contains 0 || vis.contains 1) else true

/-- The robot knows which of two ways is cheaper. -/
def fanAboveFourKnown (N : ℕ) (whole : Bool) (vis : List ℕ) (f g : List ℤ) : Bool :=
  (List.range (3 * N + 2)).all fun l => decide (f.getD l 0 = g.getD l 0) || fanAboveFourSeen N whole vis l

/-- The greatest value of `c x`, for `x` between two bounds. -/
def fanAboveFourTop (b : ℕ × ℕ) (c : ℤ) : ℤ := if 0 ≤ c then c * b.2 else c * b.1

/-- A number that is added to all entries, so that they are natural numbers. -/
def fanAboveFourShift : ℕ := 1000000000000

/-- The entries for `p` passages of link `l`. -/
def fanAboveFourTab (bx : List (ℕ × ℕ)) (fs : List (List ℤ × ℕ)) (l p : ℕ) : List ℕ :=
  fs.map fun f => (fanAboveFourTop (bx.getD l (0, 0)) (1000 * f.1.getD l 0 - 1999 * f.2 * p) + fanAboveFourShift).toNat

def fanAboveFourPlus : List ℕ → List ℕ → List ℕ
  | a :: v, b :: w => Nat.add a b :: fanAboveFourPlus v w
  | _, _ => []

/-- Entry by entry at most. -/
noncomputable def fanAboveFourLe (v : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun w => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) w) (fun a _ ih w => List.rec (motive := fun _ => Bool) false (fun b w _ => Bool.rec false (ih w) (Nat.ble a b)) w) v

/-- A class of tours: the parities of the passages of both sides of a gap, whether they are joined behind it, and a bound for each form. -/
structure FanAboveFourRow where
  a : ℕ
  b : ℕ
  z : Bool
  v : List ℕ

/-- The row `r` is below a row of the list. -/
noncomputable def fanAboveFourOld (r : FanAboveFourRow) (S : List FanAboveFourRow) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun s _ ih => Bool.rec ih true (Bool.rec false (Bool.rec false (Bool.rec false (fanAboveFourLe r.v s.v) (Bool.rec (Bool.rec true false s.z) s.z r.z)) (Nat.beq r.b s.b)) (Nat.beq r.a s.a))) S

noncomputable def fanAboveFourPut (r : FanAboveFourRow) (S : List FanAboveFourRow) : List FanAboveFourRow := Bool.rec (r :: S) S (fanAboveFourOld r S)

/-- All ways to pass one more gap and the rung behind it. -/
def fanAboveFourMore (R P Q : List (List ℕ)) (s₀ s₁ : ℕ) (r : FanAboveFourRow) : List FanAboveFourRow :=
  [0, 1, 2].flatMap fun n =>
    let j := !Nat.beq n 0 || r.z
    let v := fanAboveFourPlus r.v (R.getD n [])
    (if Nat.beq (Nat.mod (Nat.add (Nat.add r.a n) s₀) 2) 0 then [0, 2] else [1]).flatMap fun p =>
      let v' := fanAboveFourPlus v (P.getD p [])
      (if Nat.beq (Nat.mod (Nat.add (Nat.add r.b n) s₁) 2) 0 then [0, 2] else [1]).flatMap fun q =>
        if (!Nat.beq p 0 && !Nat.beq q 0) || ((!Nat.beq p 0 || !Nat.beq q 0) && j) then [⟨Nat.mod p 2, Nat.mod q 2, !Nat.beq p 0 && (!Nat.beq q 0 && j), fanAboveFourPlus v' (Q.getD q [])⟩] else []

/-- How many of the two ends are node `v`. -/
def fanAboveFourEnds (s t v : ℕ) : ℕ := (if v = s then 1 else 0) + if v = t then 1 else 0

/-- The classes of tours in the last `k` gaps. -/
noncomputable def fanAboveFourRows (N s t : ℕ) (bx : List (ℕ × ℕ)) (fs : List (List ℤ × ℕ)) : ℕ → List FanAboveFourRow
  | 0 => [⟨0, 0, false, fs.map fun f => (1000 * f.1.getD (3 * N + 1) 0 + (fanAboveFourShift : ℤ)).toNat⟩]
  | k + 1 =>
    ((fanAboveFourRows N s t bx fs k).flatMap (fanAboveFourMore ([0, 1, 2].map (fanAboveFourTab bx fs (2 * N + (N - 1 - k)))) ([0, 1, 2].map (fanAboveFourTab bx fs (2 * (N - 1 - k)))) ([0, 1, 2].map (fanAboveFourTab bx fs (2 * (N - 1 - k) + 1)))
      (fanAboveFourEnds s t (2 * (N - 1 - k) + 2)) (fanAboveFourEnds s t (2 * (N - 1 - k) + 3)))).foldr fanAboveFourPut []

/-- **The reserves**, in units of `l / 4000`. -/
def fanAboveFourReserve : Bool → ℕ → Bool → ℤ
  | false, 0, false => 4040
  | false, 0, true => 30000
  | false, _, false => 9050
  | false, _, true => 15060
  | true, 0, _ => -3996
  | true, _, false => -11992
  | true, _, true => 15000

/-- What a plan is made for. -/
structure FanAboveFourJob where
  N : ℕ
  whole : Bool
  s : ℕ
  t : ℕ
  start : ℕ
  goal : ℕ
  once : Bool
  k : ℕ

/-- **Every tour is dear enough for one of the forms.** -/
noncomputable def fanAboveFourLeaf (J : FanAboveFourJob) (bx : List (ℕ × ℕ)) (fs : List (List ℤ × ℕ)) : Bool :=
  fs.all (fun f => Nat.ble 1 f.2 && (J.whole || decide (f.1.getD (3 * J.N) 0 = f.2))) &&
  (fanAboveFourRows J.N J.s J.t bx fs J.N).all fun r =>
    if J.whole then [0, 1, 2].all fun n => !(Nat.beq ((r.a + n + fanAboveFourEnds J.s J.t 0) % 2) 0 && (!Nat.beq n 0 || r.z)) || (fanAboveFourPlus r.v (fanAboveFourTab bx fs (3 * J.N) n)).any fun x => Nat.ble x ((3 * J.N + 2) * fanAboveFourShift)
    else (fanAboveFourPlus r.v (fs.map fun f => (f.2 * fanAboveFourReserve J.once ((r.a + J.k) % 2) r.z + fanAboveFourShift).toNat)).any fun x => Nat.ble x ((3 * J.N + 2) * fanAboveFourShift)

/-- The form of a certificate. -/
def fanAboveFourForm (W Cs : List (List ℤ)) (c : List (ℕ × ℕ) × List ℕ) : List ℤ × ℕ :=
  (fanAboveFourAdd ((c.1.map fun m => fanAboveFourMul m.2 (W.getD m.1 (W.headD []))).foldr fanAboveFourAdd []) ((List.zipWith (fun (z : ℕ) f => fanAboveFourMul z f) c.2 Cs).foldr fanAboveFourAdd []), (c.1.map fun m => m.2).sum)

/-- **The test for a tree.** -/
noncomputable def fanAboveFourCheck (J : FanAboveFourJob) : FanAboveFourTree → ℕ → List ℕ → Bool → List (ℕ × ℕ) → List (List ℤ) → List (List ℤ) → Bool
  | .cut l z L R, v, vis, low, bx, W, Cs => fanAboveFourSeen J.N J.whole vis l &&
      (fanAboveFourCheck J L v vis low (bx.set l ((bx.getD l (0, 0)).1, z)) W Cs && fanAboveFourCheck J R v vis low (bx.set l (z, (bx.getD l (0, 0)).2)) W Cs)
  | .split f z L R, v, vis, low, bx, W, Cs => fanAboveFourKnown J.N J.whole vis f [] &&
      (fanAboveFourCheck J L v vis low bx W (Cs ++ [(fanAboveFourMul (-1) (fanAboveFourAdd f (List.replicate (3 * J.N + 1) 0 ++ [-z])))]) && fanAboveFourCheck J R v vis low bx W (Cs ++ [fanAboveFourAdd f (List.replicate (3 * J.N + 1) 0 ++ [-z])]))
  | .go ps T, v, vis, low, bx, W, Cs =>
      let qs := ps.map (fanAboveFourDigits 20)
      let q := qs.headD []
      let F := fanAboveFourWalk J.N v q
      let r := fanAboveFourWalkEnd v q
      !qs.isEmpty && qs.all (fun p => fanAboveFourWalkOk J.N v p && Nat.beq (fanAboveFourWalkEnd v p) r && fanAboveFourKnown J.N J.whole vis (fanAboveFourWalk J.N v p) F) &&
        fanAboveFourCheck J T r ((if qs.length = 1 then q else [r]) ++ vis) (low || decide (0 < F.getD (3 * J.N) 0)) bx (W.flatMap fun f => qs.map fun p => fanAboveFourAdd f (fanAboveFourWalk J.N v p)) Cs
  | .done ps cs, v, vis, low, bx, W, Cs =>
      let qs := ps.map (fanAboveFourDigits 20)
      let F := fanAboveFourWalk J.N v (qs.headD [])
      !qs.isEmpty && qs.all (fun p => fanAboveFourWalkOk J.N v p && Nat.beq (fanAboveFourWalkEnd v p) J.goal && fanAboveFourKnown J.N J.whole vis (fanAboveFourWalk J.N v p) F && (List.range (2 * J.N + 2)).all fun u => vis.contains u || p.contains u) &&
        (J.whole || low || decide (0 < F.getD (3 * J.N) 0)) &&
        fanAboveFourLeaf J bx (cs.map (fanAboveFourForm (W.flatMap fun f => qs.map fun p => fanAboveFourAdd f (fanAboveFourWalk J.N v p)) Cs))

/-- The bounds for the links, in units of `2 ^ h / 4`; `g i` says that the long link of gap `h + i` is on the side `!e`. -/
def fanAboveFourBox (N : ℕ) (g : List Bool) : List (ℕ × ℕ) :=
  (List.range N).flatMap (fun i => [(if g.getD i false then 0 else 4 * 2 ^ i, 15 * 2 ^ i), (if g.getD i false then 4 * 2 ^ i else 0, 15 * 2 ^ i)]) ++ (List.range N).map (fun i => (4 * 2 ^ (i + 1), 15 * 2 ^ (i + 1))) ++ [(4, 15)]

/-- A tree passes the test. -/
noncomputable def fanAboveFourGood (J : FanAboveFourJob) (g : List Bool) (T : FanAboveFourTree) : Bool :=
  fanAboveFourCheck J T J.start [J.start] false (fanAboveFourBox J.N g) [[]] []

/-! ## The test at a leaf is sound -/

section Numbers

variable {N : ℕ} {f g : List ℤ} {x : ℕ → ℝ} {u : ℝ}

theorem fanAboveFour_add (f g : List ℤ) (l : ℕ) : (fanAboveFourAdd f g).getD l 0 = f.getD l 0 + g.getD l 0 := by
  induction f generalizing g l with
  | nil => simp [fanAboveFourAdd]
  | cons a f ih =>
    cases g with
    | nil => simp [fanAboveFourAdd]
    | cons b g =>
      cases l with
      | zero => simp [fanAboveFourAdd]
      | succ l => simpa [fanAboveFourAdd] using ih g l

theorem fanAboveFour_mul (z : ℤ) (f : List ℤ) (l : ℕ) : (fanAboveFourMul z f).getD l 0 = z * f.getD l 0 := by
  induction f generalizing l with
  | nil => simp [fanAboveFourMul]
  | cons a f ih =>
    cases l with
    | zero => simp [fanAboveFourMul]
    | succ l => simpa [fanAboveFourMul] using ih l

theorem fanAboveFour_bump (k : ℕ) (f : List ℤ) (l : ℕ) : (fanAboveFourBump k f).getD l 0 = f.getD l 0 + if l = k then 1 else 0 := by
  induction k generalizing f l with
  | zero => cases f <;> cases l <;> simp [fanAboveFourBump]
  | succ k ih =>
    cases f with
    | nil =>
      cases l with
      | zero => simp [fanAboveFourBump]
      | succ l => simpa [fanAboveFourBump] using ih [] l
    | cons a f =>
      cases l with
      | zero => simp [fanAboveFourBump]
      | succ l => simpa [fanAboveFourBump] using ih f l

/-- The value of a form. -/
def fanAboveFourEv (N : ℕ) (x : ℕ → ℝ) (f : List ℤ) : ℝ := ∑ l ∈ Finset.range (3 * N + 2), (f.getD l 0 : ℝ) * x l

theorem fanAboveFour_ev_add (f g : List ℤ) : fanAboveFourEv N x (fanAboveFourAdd f g) = fanAboveFourEv N x f + fanAboveFourEv N x g := by
  unfold fanAboveFourEv
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [fanAboveFour_add]; push_cast; ring

theorem fanAboveFour_ev_mul (z : ℤ) (f : List ℤ) : fanAboveFourEv N x (fanAboveFourMul z f) = z * fanAboveFourEv N x f := by
  unfold fanAboveFourEv
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [fanAboveFour_mul]; push_cast; ring

theorem fanAboveFour_ev_bump {k : ℕ} (hk : k < 3 * N + 2) (f : List ℤ) : fanAboveFourEv N x (fanAboveFourBump k f) = fanAboveFourEv N x f + x k := by
  unfold fanAboveFourEv
  have : x k = ∑ l ∈ Finset.range (3 * N + 2), (if l = k then 1 else 0) * x l := by
    simp [Finset.sum_ite_eq', hk]
  rw [this, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [fanAboveFour_bump]; split_ifs <;> push_cast <;> ring

theorem fanAboveFour_ev_nil : fanAboveFourEv N x [] = 0 := by simp [fanAboveFourEv]

/-- A form gap by gap. -/
theorem fanAboveFour_sum (G : ℕ → ℝ) : ∀ N, ∑ l ∈ Finset.range (3 * N + 2), G l = ∑ i ∈ Finset.range N, (G (2 * N + i) + G (2 * i) + G (2 * i + 1)) + G (3 * N) + G (3 * N + 1) := by
  have two : ∀ N, ∑ l ∈ Finset.range (2 * N), G l = ∑ i ∈ Finset.range N, (G (2 * i) + G (2 * i + 1)) := fun N => by
    induction N with
    | zero => simp
    | succ N ih => rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  intro N
  rw [Finset.sum_range_succ, Finset.sum_range_succ, show 3 * N = 2 * N + N by ring, Finset.sum_range_add, two, ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by ring

theorem fanAboveFour_top {b : ℕ × ℕ} {y : ℝ} (h1 : b.1 * u ≤ y) (h2 : y ≤ b.2 * u) (z : ℤ) : (z : ℝ) * y ≤ u * fanAboveFourTop b z := by
  unfold fanAboveFourTop
  split_ifs with hz
  · have : (0 : ℝ) ≤ z := by exact_mod_cast hz
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 this]
  · have : (0 : ℝ) ≤ -z := by exact_mod_cast (by omega : (0 : ℤ) ≤ -z)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 this]

/-- An entry bounds a number after the shift. -/
theorem fanAboveFour_shift (u0 : 0 ≤ u) {y : ℝ} {z : ℤ} (h : y ≤ u * z) : y ≤ u * (((z + fanAboveFourShift).toNat : ℝ) - fanAboveFourShift) := by
  refine h.trans (mul_le_mul_of_nonneg_left ?_ u0)
  have : z + (fanAboveFourShift : ℤ) ≤ ((z + fanAboveFourShift).toNat : ℤ) := Int.self_le_toNat _
  have : ((z + (fanAboveFourShift : ℤ) : ℤ) : ℝ) ≤ (((z + fanAboveFourShift).toNat : ℤ) : ℝ) := by exact_mod_cast this
  push_cast at this
  linarith

/-- The entries `v` bound the numbers `T f`. -/
def FanAboveFourUp (u : ℝ) (fs : List (List ℤ × ℕ)) (T : List ℤ × ℕ → ℝ) (i : ℕ) (v : List ℕ) : Prop :=
  List.Forall₂ (fun f (a : ℕ) => T f ≤ u * ((a : ℝ) - i * fanAboveFourShift)) fs v

variable {fs : List (List ℤ × ℕ)} {T T' : List ℤ × ℕ → ℝ} {i j : ℕ} {v v' : List ℕ}

theorem FanAboveFourUp.plus (h : FanAboveFourUp u fs T i v) (h' : FanAboveFourUp u fs T' j v') : FanAboveFourUp u fs (fun f => T f + T' f) (i + j) (fanAboveFourPlus v v') := by
  unfold FanAboveFourUp at *
  induction h generalizing v' with
  | nil => exact List.Forall₂.nil
  | cons a _ ih =>
    cases h' with
    | cons a' h' =>
      refine List.Forall₂.cons ?_ (ih h')
      change _ ≤ u * (((_ + _ : ℕ) : ℝ) - _)
      push_cast
      linarith

theorem FanAboveFourUp.one (F : List ℤ × ℕ → ℤ) (u0 : 0 ≤ u) (h : ∀ f ∈ fs, T f ≤ u * F f) : FanAboveFourUp u fs T 1 (fs.map fun f => (F f + (fanAboveFourShift : ℤ)).toNat) := by
  unfold FanAboveFourUp
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro f hf
  have := fanAboveFour_shift u0 (h f hf)
  simpa using this

theorem FanAboveFourUp.tab {bx : List (ℕ × ℕ)} {l : ℕ} (u0 : 0 ≤ u) (h1 : (bx.getD l (0, 0)).1 * u ≤ x l) (h2 : x l ≤ (bx.getD l (0, 0)).2 * u) (p : ℕ) :
    FanAboveFourUp u fs (fun f => (1000 * f.1.getD l 0 - 1999 * f.2 * p) * x l) 1 (fanAboveFourTab bx fs l p) :=
  .one (fun f => fanAboveFourTop (bx.getD l (0, 0)) (1000 * f.1.getD l 0 - 1999 * f.2 * p)) u0 fun f _ => by
    have := fanAboveFour_top h1 h2 (1000 * f.1.getD l 0 - 1999 * f.2 * p)
    push_cast at this ⊢
    exact this

theorem fanAboveFour_le : ∀ {v w : List ℕ}, fanAboveFourLe v w = true → List.Forall₂ (· ≤ ·) v w
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [fanAboveFourLe] at h
  | _ :: _, [], h => by simp [fanAboveFourLe] at h
  | a :: v, b :: w, h => by
    change (Bool.rec false (fanAboveFourLe v w) (Nat.ble a b) : Bool) = true at h
    cases e : Nat.ble a b with
    | false => rw [e] at h; cases h
    | true => rw [e] at h; exact .cons (Nat.le_of_ble_eq_true e) (fanAboveFour_le h)

theorem FanAboveFourUp.mono (u0 : 0 ≤ u) (h : FanAboveFourUp u fs T i v) (h' : List.Forall₂ (· ≤ ·) v v') : FanAboveFourUp u fs T i v' := by
  unfold FanAboveFourUp at *
  induction h generalizing v' with
  | nil => cases h'; exact .nil
  | cons a _ ih =>
    cases h' with
    | cons a' h' =>
      refine .cons (a.trans (mul_le_mul_of_nonneg_left ?_ u0)) (ih h')
      have := (Nat.cast_le (α := ℝ)).2 a'
      linarith

theorem FanAboveFourUp.any (u0 : 0 ≤ u) (h : FanAboveFourUp u fs T i v) (hv : (v.any fun a => Nat.ble a (i * fanAboveFourShift)) = true) : ∃ f ∈ fs, T f ≤ 0 := by
  unfold FanAboveFourUp at *
  induction h with
  | nil => simp at hv
  | cons a _ ih =>
    rw [List.any_cons, Bool.or_eq_true] at hv
    rcases hv with hv | hv
    · refine ⟨_, List.mem_cons_self, a.trans (mul_nonpos_of_nonneg_of_nonpos u0 ?_)⟩
      have := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_ble_eq_true hv)
      push_cast at this
      linarith
    · obtain ⟨f, hf, h⟩ := ih hv
      exact ⟨f, List.mem_cons_of_mem _ hf, h⟩

/-- `r` is below `s`. -/
def FanAboveFourUnder (r s : FanAboveFourRow) : Prop := r.a = s.a ∧ r.b = s.b ∧ r.z = s.z ∧ List.Forall₂ (· ≤ ·) r.v s.v

theorem fanAboveFour_old {r : FanAboveFourRow} : ∀ {S : List FanAboveFourRow}, fanAboveFourOld r S = true → ∃ s ∈ S, FanAboveFourUnder r s
  | [], h => by simp [fanAboveFourOld] at h
  | s :: S, h => by
    change (Bool.rec (fanAboveFourOld r S) true (Bool.rec false (Bool.rec false (Bool.rec false (fanAboveFourLe r.v s.v) (Bool.rec (Bool.rec true false s.z) s.z r.z)) (Nat.beq r.b s.b)) (Nat.beq r.a s.a) : Bool) : Bool) = true at h
    have next : fanAboveFourOld r S = true → ∃ s' ∈ s :: S, FanAboveFourUnder r s' := fun h => by
      obtain ⟨s', h1, h2⟩ := fanAboveFour_old h
      exact ⟨s', List.mem_cons_of_mem _ h1, h2⟩
    cases e1 : Nat.beq r.a s.a <;> rw [e1] at h
    · exact next h
    cases e2 : Nat.beq r.b s.b <;> rw [e2] at h
    · exact next h
    cases e3 : r.z <;> cases e4 : s.z <;> rw [e3, e4] at h
    · cases e5 : fanAboveFourLe r.v s.v <;> rw [e5] at h
      · exact next h
      · exact ⟨s, List.mem_cons_self, Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2, e3.trans e4.symm, fanAboveFour_le e5⟩
    · exact next h
    · exact next h
    · cases e5 : fanAboveFourLe r.v s.v <;> rw [e5] at h
      · exact next h
      · exact ⟨s, List.mem_cons_self, Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2, e3.trans e4.symm, fanAboveFour_le e5⟩

/-- Rows that are left out are below others. -/
theorem fanAboveFour_put : ∀ {S : List FanAboveFourRow}, ∀ r ∈ S, ∃ s ∈ S.foldr fanAboveFourPut [], FanAboveFourUnder r s
  | [], r, h => by simp at h
  | a :: S, r, h => by
    have e : (a :: S).foldr fanAboveFourPut [] = Bool.rec (a :: S.foldr fanAboveFourPut []) (S.foldr fanAboveFourPut []) (fanAboveFourOld a (S.foldr fanAboveFourPut [])) := rfl
    have refl : ∀ r, FanAboveFourUnder r r := fun r => ⟨rfl, rfl, rfl, List.forall₂_same.2 fun _ _ => le_rfl⟩
    rw [e]
    cases o : fanAboveFourOld a (S.foldr fanAboveFourPut [])
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨r, List.mem_cons_self, refl r⟩
      · obtain ⟨s, h1, h2⟩ := fanAboveFour_put r h
        exact ⟨s, List.mem_cons_of_mem _ h1, h2⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact fanAboveFour_old o
      · exact fanAboveFour_put r h

theorem fanAboveFour_beq (m : ℕ) : (!Nat.beq m 0) = true ↔ m ≠ 0 := by
  cases m
  · simp
  · exact iff_of_true rfl (Nat.succ_ne_zero _)

/-- Every way to pass a gap is listed. -/
theorem fanAboveFour_more {R P Q : List (List ℕ)} {s₀ s₁ n p q : ℕ} {r : FanAboveFourRow} (hn : n ≤ 2) (hp : p ≤ 2) (hq : q ≤ 2) (h1 : (p + (r.a + n + s₀)) % 2 = 0) (h2 : (q + (r.b + n + s₁)) % 2 = 0)
    (h3 : ¬ (p = 0 ∧ q = 0)) (h4 : p = 0 ∨ q = 0 → n ≠ 0 ∨ r.z = true) :
    ∃ s ∈ fanAboveFourMore R P Q s₀ s₁ r, s.a = p % 2 ∧ s.b = q % 2 ∧ (p ≠ 0 → q ≠ 0 → n ≠ 0 ∨ r.z = true → s.z = true) ∧ s.v = fanAboveFourPlus (fanAboveFourPlus (fanAboveFourPlus r.v (R.getD n [])) (P.getD p [])) (Q.getD q []) := by
  refine ⟨⟨Nat.mod p 2, Nat.mod q 2, !Nat.beq p 0 && (!Nat.beq q 0 && (!Nat.beq n 0 || r.z)), fanAboveFourPlus (fanAboveFourPlus (fanAboveFourPlus r.v (R.getD n [])) (P.getD p [])) (Q.getD q [])⟩, ?_, rfl, rfl, ?_, rfl⟩
  · have k1 : p ∈ (if Nat.beq (Nat.mod (Nat.add (Nat.add r.a n) s₀) 2) 0 then [0, 2] else [1]) := by
      change p ∈ (if Nat.beq ((r.a + n + s₀) % 2) 0 then [0, 2] else [1])
      rcases Nat.mod_two_eq_zero_or_one (r.a + n + s₀) with e | e <;> rw [e] <;> simp <;> omega
    have k2 : q ∈ (if Nat.beq (Nat.mod (Nat.add (Nat.add r.b n) s₁) 2) 0 then [0, 2] else [1]) := by
      change q ∈ (if Nat.beq ((r.b + n + s₁) % 2) 0 then [0, 2] else [1])
      rcases Nat.mod_two_eq_zero_or_one (r.b + n + s₁) with e | e <;> rw [e] <;> simp <;> omega
    refine List.mem_flatMap.2 ⟨n, by simp; omega, List.mem_flatMap.2 ⟨p, k1, List.mem_flatMap.2 ⟨q, k2, ?_⟩⟩⟩
    rw [ite_eq_left]
    · exact List.mem_singleton.2 rfl
    · simp only [Bool.or_eq_true, Bool.and_eq_true, fanAboveFour_beq]
      by_cases p0 : p = 0
      · exact Or.inr ⟨Or.inr fun q0 => h3 ⟨p0, q0⟩, h4 (Or.inl p0)⟩
      · by_cases q0 : q = 0
        · exact Or.inr ⟨Or.inl p0, h4 (Or.inr q0)⟩
        · exact Or.inl ⟨p0, q0⟩
  · intro p0 q0 hz
    simp only [Bool.or_eq_true, Bool.and_eq_true, fanAboveFour_beq]
    exact ⟨p0, q0, hz⟩

/-- **The passages of a tour in the last `N` gaps**, at most two of every link: `P i`, `Q i` those of the sides `e` and `!e` of gap `i`, `R i` those of the rung behind it; `s` and `t` are the numbers of the ends. -/
structure FanAboveFourPasses (N s t : ℕ) (P Q R : ℕ → ℕ) (Z : ℕ → Prop) : Prop where
  P2 : ∀ i, P i ≤ 2
  Q2 : ∀ i, Q i ≤ 2
  R2 : ∀ i, R i ≤ 2
  P0 : P N = 0
  Q0 : Q N = 0
  Z0 : ¬ Z N
  evenP : ∀ i < N, (P i + (P (i + 1) + R i + fanAboveFourEnds s t (2 * i + 2))) % 2 = 0
  evenQ : ∀ i < N, (Q i + (Q (i + 1) + R i + fanAboveFourEnds s t (2 * i + 3))) % 2 = 0
  used : ∀ i < N, ¬ (P i = 0 ∧ Q i = 0)
  joined : ∀ i < N, P i = 0 ∨ Q i = 0 → R i ≠ 0 ∨ Z (i + 1)
  behind : ∀ i < N, Z i → P i ≠ 0 ∧ Q i ≠ 0 ∧ (R i ≠ 0 ∨ Z (i + 1))

variable {s t : ℕ} {P Q R : ℕ → ℕ} {Z : ℕ → Prop} {bx : List (ℕ × ℕ)}

/-- What `1000` times a form is above `1999` times the tour, on one link. -/
def fanAboveFourTerm (x : ℕ → ℝ) (l p : ℕ) (f : List ℤ × ℕ) : ℝ := (1000 * f.1.getD l 0 - 1999 * f.2 * p) * x l

/-- The same on the last `k` gaps. -/
def fanAboveFourPart (N : ℕ) (x : ℕ → ℝ) (P Q R : ℕ → ℕ) (k : ℕ) (f : List ℤ × ℕ) : ℝ :=
  1000 * f.1.getD (3 * N + 1) 0 * x (3 * N + 1) + ∑ j ∈ Finset.range k, (fanAboveFourTerm x (2 * N + (N - 1 - j)) (R (N - 1 - j)) f + fanAboveFourTerm x (2 * (N - 1 - j)) (P (N - 1 - j)) f + fanAboveFourTerm x (2 * (N - 1 - j) + 1) (Q (N - 1 - j)) f)

/-- **The rows bound all tours.** -/
theorem fanAboveFour_rows (u0 : 0 ≤ x (3 * N + 1)) (h : FanAboveFourPasses N s t P Q R Z) (hb : ∀ l < 3 * N, (bx.getD l (0, 0)).1 * x (3 * N + 1) ≤ x l ∧ x l ≤ (bx.getD l (0, 0)).2 * x (3 * N + 1)) :
    ∀ k ≤ N, ∃ r ∈ fanAboveFourRows N s t bx fs k, r.a = P (N - k) % 2 ∧ r.b = Q (N - k) % 2 ∧ (Z (N - k) → r.z = true) ∧ FanAboveFourUp (x (3 * N + 1)) fs (fanAboveFourPart N x P Q R k) (3 * k + 1) r.v := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨_, List.mem_singleton.2 rfl, by simp [h.P0], by simp [h.Q0], fun z => absurd z h.Z0, ?_⟩
    refine FanAboveFourUp.one (fun f => 1000 * f.1.getD (3 * N + 1) 0) u0 fun f _ => ?_
    simp only [fanAboveFourPart, Finset.range_zero, Finset.sum_empty]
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
      (s₀ := fanAboveFourEnds s t (2 * i + 2)) (s₁ := fanAboveFourEnds s t (2 * i + 3)) (r := r) (h.R2 i) (h.P2 i) (h.Q2 i) (by omega) (by omega) (h.used i (by omega)) fun z => (h.joined i (by omega) z).imp_right r4
    have get : ∀ l, ∀ p ≤ 2, ([0, 1, 2].map (fanAboveFourTab bx fs l)).getD p [] = fanAboveFourTab bx fs l p := fun l p hp => by
      interval_cases p <;> rfl
    rw [get _ _ (h.R2 i), get _ _ (h.P2 i), get _ _ (h.Q2 i)] at s5
    have mem : s' ∈ (fanAboveFourRows (i + k + 1) s t bx fs k).flatMap (fanAboveFourMore ([0, 1, 2].map (fanAboveFourTab bx fs (2 * (i + k + 1) + i))) ([0, 1, 2].map (fanAboveFourTab bx fs (2 * i))) ([0, 1, 2].map (fanAboveFourTab bx fs (2 * i + 1))) (fanAboveFourEnds s t (2 * i + 2)) (fanAboveFourEnds s t (2 * i + 3))) := List.mem_flatMap.2 ⟨r, r1, s1⟩
    obtain ⟨y, y1, y2, y3, y4, y5⟩ := fanAboveFour_put s' mem
    refine ⟨y, by rw [fanAboveFourRows, e2]; exact y1, y2.symm.trans s2, y3.symm.trans s3, fun z => ?_, ?_⟩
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

/-- All links of the last `N` gaps together. -/
def fanAboveFourTour (N : ℕ) (x : ℕ → ℝ) (P Q R : ℕ → ℕ) : ℝ := ∑ i ∈ Finset.range N, (R i * x (2 * N + i) + P i * x (2 * i) + Q i * x (2 * i + 1))

theorem fanAboveFour_part (f : List ℤ × ℕ) : fanAboveFourPart N x P Q R N f = 1000 * (fanAboveFourEv N x f.1 - f.1.getD (3 * N) 0 * x (3 * N)) - 1999 * f.2 * fanAboveFourTour N x P Q R := by
  unfold fanAboveFourPart fanAboveFourEv fanAboveFourTour
  rw [Finset.sum_range_reflect (fun i => fanAboveFourTerm x (2 * N + i) (R i) f + fanAboveFourTerm x (2 * i) (P i) f + fanAboveFourTerm x (2 * i + 1) (Q i) f) N, fanAboveFour_sum]
  simp only [fanAboveFourTerm]
  rw [show ∀ a b c d z : ℝ, 1000 * (a + b + c - b) - z * d = 1000 * a + 1000 * c - z * d from fun a b c d z => by ring, Finset.mul_sum, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

/-- **The test for a leaf is sound**: some form costs at most `1999/1000` times its share of the tour. -/
theorem fanAboveFour_leaf {J : FanAboveFourJob} (ok : fanAboveFourLeaf J bx fs = true) (u0 : 0 ≤ x (3 * J.N + 1)) (h : FanAboveFourPasses J.N J.s J.t P Q R Z)
    (hb : ∀ l < 3 * J.N, (bx.getD l (0, 0)).1 * x (3 * J.N + 1) ≤ x l ∧ x l ≤ (bx.getD l (0, 0)).2 * x (3 * J.N + 1)) {Y : ℝ} {n : ℕ}
    (hw : J.whole = true → ((bx.getD (3 * J.N) (0, 0)).1 * x (3 * J.N + 1) ≤ x (3 * J.N) ∧ x (3 * J.N) ≤ (bx.getD (3 * J.N) (0, 0)).2 * x (3 * J.N + 1)) ∧ n ≤ 2 ∧ (P 0 + n + fanAboveFourEnds J.s J.t 0) % 2 = 0 ∧ (n ≠ 0 ∨ Z 0) ∧ Y = -(1999 * n * x (3 * J.N)))
    (hr : J.whole = false → ∀ z : Bool, (Z 0 → z = true) → Y ≤ x (3 * J.N + 1) * fanAboveFourReserve J.once ((P 0 + J.k) % 2) z) :
    ∃ f ∈ fs, 0 < f.2 ∧ (J.whole = false → f.1.getD (3 * J.N) 0 = f.2) ∧ 1000 * (fanAboveFourEv J.N x f.1 - (if J.whole then 0 else f.2 * x (3 * J.N))) - 1999 * f.2 * fanAboveFourTour J.N x P Q R + f.2 * Y ≤ 0 := by
  unfold fanAboveFourLeaf at ok
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at ok
  obtain ⟨o1, o2⟩ := ok
  have o1 : ∀ f ∈ fs, 0 < f.2 ∧ (J.whole = false → f.1.getD (3 * J.N) 0 = f.2) := fun f hf => by
    have := o1 f hf
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff] at this
    exact ⟨Nat.le_of_ble_eq_true this.1, fun e => this.2.resolve_left (by rw [e]; simp)⟩
  obtain ⟨r, r1, r2, r3, r4, r5⟩ := fanAboveFour_rows (fs := fs) u0 h hb J.N le_rfl
  rw [Nat.sub_self] at r2 r3 r4
  have o2 := o2 r r1
  cases e : J.whole
  · rw [e, ite_eq_right (by simp)] at o2
    have key := r5.plus (.one (T := fun f => f.2 * Y) (fun f => f.2 * fanAboveFourReserve J.once ((r.a + J.k) % 2) r.z) u0 fun f _ => ?_)
    · obtain ⟨f, f1, f2⟩ := key.any u0 (by convert o2 using 3)
      refine ⟨f, f1, (o1 f f1).1, fun _ => (o1 f f1).2 e, ?_⟩
      have a := (o1 f f1).2 e
      rw [fanAboveFour_part, a] at f2
      rw [ite_eq_right (by simp)]
      push_cast at f2
      linarith
    · have y := hr e r.z r4
      rw [r2, show (P 0 % 2 + J.k) % 2 = (P 0 + J.k) % 2 by omega]
      push_cast
      have := mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α := ℝ) f.2)
      linarith
  · rw [e, ite_eq_left rfl, List.all_eq_true] at o2
    obtain ⟨w1, w2, w3, w4, rfl⟩ := hw e
    have o3 := o2 n (by simp; omega)
    rw [Bool.or_eq_true] at o3
    have o3 := o3.resolve_left (by
      have a1 : Nat.beq ((r.a + n + fanAboveFourEnds J.s J.t 0) % 2) 0 = true := by
        rw [r2, show (P 0 % 2 + n + fanAboveFourEnds J.s J.t 0) % 2 = 0 by omega]; rfl
      have a2 : (!Nat.beq n 0 || r.z) = true := by
        rcases w4 with w4 | w4
        · rw [(fanAboveFour_beq n).2 w4, Bool.true_or]
        · rw [r4 w4, Bool.or_true]
      rw [a1, a2]; simp)
    obtain ⟨f, f1, f2⟩ := (r5.plus (.tab u0 w1.1 w1.2 n)).any u0 (by convert o3 using 3)
    refine ⟨f, f1, (o1 f f1).1, fun h => by simp at h, ?_⟩
    rw [fanAboveFour_part] at f2
    rw [ite_eq_left rfl]
    linarith

end Numbers

/-! ## A tree is a plan -/

section Tree

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K h N : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {e : Bool} {p q r : V} {P P' : (Sym2 V → ℝ) → ℝ} {D D' S : Bool → ℕ → Prop} {Kn : (Sym2 V → ℝ) → Prop} {vis : List ℕ}

/-- The side of node `v`. -/
def fanAboveFourSide (e : Bool) (v : ℕ) : Bool := if v % 2 = 0 then e else !e

/-- **Node `v`**: `2 i` and `2 i + 1` are the nodes of column `h + i` on the sides `e` and `!e`. -/
def fanAboveFourNode (c : Bool → ℕ → V) (e : Bool) (h v : ℕ) : V := c (fanAboveFourSide e v) (h + v / 2)

/-- **The weight of link `l`**: the side links of the last `N` gaps, the rungs behind them, the way around column `0`, and the unit `2 ^ h / 4`. -/
noncomputable def fanAboveFourLinks (c : Bool → ℕ → V) (e : Bool) (h N : ℕ) (w : Sym2 V → ℝ) (l : ℕ) : ℝ :=
  if l < 2 * N then rungsSide c w (fanAboveFourSide e l) (h + l / 2) else if l < 3 * N then rungsRung c w (h + (l - 2 * N + 1)) else if l = 3 * N then fanAboveThreeAround c w h else 2 ^ h / 4

theorem fanAboveFour_leg (l : FanAboveThreeLeg G B c p q P D) (hP : ∀ w, P w = P' w) (hD : ∀ a j, D' a j → D a j) : FanAboveThreeLeg G B c p q P' D' := by
  obtain ⟨L, a1, a2, a3⟩ := l
  exact ⟨L, a1, fun w => (a2 w).trans (hP w), fun a j h => a3 a j (hD a j h)⟩

theorem fanAboveFour_side_two (e : Bool) (v : ℕ) : fanAboveFourSide e (v + 2) = fanAboveFourSide e v := by unfold fanAboveFourSide; rw [Nat.add_mod_right]

/-- One step. -/
theorem fanAboveFour_step (H : RungsLadder G B (h + N) c) {u v : ℕ} (ok : fanAboveFourNext N u v = true) :
    fanAboveFourLink N u v < 3 * N + 2 ∧ ∃ D, FanAboveThreeLeg G B c (fanAboveFourNode c e h u) (fanAboveFourNode c e h v) (fun w => fanAboveFourLinks c e h N w (fanAboveFourLink N u v)) D ∧
      D (fanAboveFourSide e u) (h + u / 2) ∧ (fanAboveFourLink N u v = 3 * N → ∀ a i, i ≤ h → D a i) := by
  simp only [fanAboveFourNext, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff] at ok
  obtain ⟨⟨hu, hv⟩, ok⟩ := ok
  unfold fanAboveFourLink
  by_cases c1 : v = u + 2
  · subst c1
    rw [ite_eq_left rfl]
    refine ⟨by omega, fun a i => a = fanAboveFourSide e u ∧ (i = h + u / 2 ∨ i = h + u / 2 + 1), ?_, ⟨rfl, Or.inl rfl⟩, fun e => by omega⟩
    unfold fanAboveFourNode
    rw [fanAboveFour_side_two, show h + (u + 2) / 2 = h + u / 2 + 1 by omega]
    refine fanAboveFour_leg (fanAboveThree_up H (fanAboveFourSide e u) (by omega)) (fun w => ?_) (fun _ _ => id)
    unfold fanAboveFourLinks; rw [ite_eq_left (by omega)]
  by_cases c2 : u = v + 2
  · subst c2
    rw [ite_eq_right c1, ite_eq_left rfl]
    have x2 := (fanAboveThree_up H (fanAboveFourSide e v) (j := h + v / 2) (by omega)).back
    refine ⟨by omega, fun a i => a = fanAboveFourSide e v ∧ (i = h + v / 2 ∨ i = h + v / 2 + 1), ?_, ⟨fanAboveFour_side_two e v, Or.inr (by omega)⟩, fun e => by omega⟩
    unfold fanAboveFourNode
    rw [fanAboveFour_side_two, show h + (v + 2) / 2 = h + v / 2 + 1 by omega]
    refine fanAboveFour_leg x2 (fun w => ?_) (fun _ _ => id)
    unfold fanAboveFourLinks; rw [ite_eq_left (by omega)]
  obtain ⟨c3, c4⟩ : u / 2 = v / 2 ∧ u ≠ v := by omega
  rw [ite_eq_right c1, ite_eq_right c2]
  have sides : fanAboveFourSide e v = !fanAboveFourSide e u := by
    unfold fanAboveFourSide
    rcases Nat.mod_two_eq_zero_or_one u with a | a
    · rw [a, show v % 2 = 1 by omega]; simp
    · rw [a, show v % 2 = 0 by omega]; simp
  unfold fanAboveFourNode
  rw [sides, ← c3]
  by_cases c5 : u / 2 = 0
  · rw [ite_eq_left c5, c5]
    refine ⟨by omega, _, fanAboveFour_leg (fanAboveThree_turn H (fanAboveFourSide e u) (h := h) (by omega)) (fun w => ?_) (fun _ _ => id), by simp, fun _ a i hi => hi⟩
    unfold fanAboveFourLinks; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · rw [ite_eq_right c5]
    refine ⟨by omega, _, fanAboveFour_leg (fanAboveThree_over H (fanAboveFourSide e u) (j := h + u / 2) (by omega)) (fun w => ?_) (fun _ _ => id), rfl, fun e => by omega⟩
    unfold fanAboveFourLinks; rw [ite_eq_right (by omega), ite_eq_left (by omega), show 2 * N + u / 2 - 1 - 2 * N + 1 = u / 2 by omega]

/-- **A way**, written as a list of nodes, is a leg. -/
theorem fanAboveFour_walk (H : RungsLadder G B (h + N) c) : ∀ (p : List ℕ) (u : ℕ), u < 2 * N + 2 → fanAboveFourWalkOk N u p = true →
    fanAboveFourWalkEnd u p < 2 * N + 2 ∧ ∃ D, FanAboveThreeLeg G B c (fanAboveFourNode c e h u) (fanAboveFourNode c e h (fanAboveFourWalkEnd u p)) (fun w => fanAboveFourEv N (fanAboveFourLinks c e h N w) (fanAboveFourWalk N u p)) D ∧
      (∀ r, r = u ∨ r ∈ p → D (fanAboveFourSide e r) (h + r / 2)) ∧ (0 < (fanAboveFourWalk N u p).getD (3 * N) 0 → ∀ a i, i ≤ h → D a i)
  | [], u, hu, _ => ⟨hu, _, fanAboveFour_leg (fanAboveThree_here H (fanAboveFourSide e u) (j := h + u / 2) (by omega)) (fun w => fanAboveFour_ev_nil.symm) (fun _ _ => id), fun r hr => by
      obtain rfl : r = u := by simpa using hr
      exact ⟨rfl, rfl⟩, fun h => by simp [fanAboveFourWalk] at h⟩
  | v :: p, u, hu, ok => by
    rw [fanAboveFourWalkOk, Bool.and_eq_true] at ok
    have hv : v < 2 * N + 2 := by
      have := ok.1
      simp only [fanAboveFourNext, Bool.and_eq_true, decide_eq_true_iff] at this
      exact this.1.2
    obtain ⟨l1, D₁, a1, a2, a3⟩ := fanAboveFour_step (e := e) H ok.1
    obtain ⟨l2, D₂, b1, b2, b3⟩ := fanAboveFour_walk H p v hv ok.2
    refine ⟨l2, _, fanAboveFour_leg (a1.glue b1) (fun w => ?_) (fun _ _ => id), ?_, ?_⟩
    · rw [fanAboveFourWalk, fanAboveFour_ev_bump l1, add_comm]
    · rintro r (rfl | hr)
      · exact Or.inl a2
      · exact Or.inr (b2 r (List.mem_cons.1 hr))
    · intro hA a i hi
      rw [fanAboveFourWalk, fanAboveFour_bump] at hA
      split_ifs at hA with e1
      · exact Or.inl (a3 e1.symm a i hi)
      · exact Or.inr (b3 (by simpa using hA) a i hi)

theorem fanAboveFour_unseen {whole : Bool} (h : whole = false) : ¬ fanAboveFourSeen N whole vis (3 * N) = true := by
  unfold fanAboveFourSeen
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, h]
  simp

/-- What the robot has seen it knows. -/
theorem fanAboveFour_seen {whole : Bool} (h0 : whole = true → h = 0) (d : FanAboveThreeDet c Kn S) (hS : ∀ r ∈ vis, S (fanAboveFourSide e r) (h + r / 2)) {l : ℕ} (ok : fanAboveFourSeen N whole vis l = true) : FanAboveThreeSure Kn fun w => fanAboveFourLinks c e h N w l := by
  have s0 : ∀ k, fanAboveFourSide e (2 * k) = e := fun k => by unfold fanAboveFourSide; rw [ite_eq_left (by omega)]
  have s1 : ∀ k, fanAboveFourSide e (2 * k + 1) = !e := fun k => by unfold fanAboveFourSide; rw [ite_eq_right (by omega)]
  unfold fanAboveFourSeen at ok
  unfold fanAboveFourLinks
  by_cases c1 : l < 2 * N
  · simp only [c1, ite_true, Bool.or_eq_true, List.contains_iff_mem] at ok ⊢
    refine d.side (ok.imp (hS l) fun m => ?_)
    have := hS _ m
    rwa [fanAboveFour_side_two, show h + (l + 2) / 2 = h + l / 2 + 1 by omega] at this
  by_cases c2 : l < 3 * N
  · simp only [c1, c2, ite_true, ite_false, Bool.or_eq_true, List.contains_iff_mem] at ok ⊢
    refine d.rung e (ok.imp (fun m => ?_) fun m => ?_)
    · have := hS _ m
      rwa [s0, show h + 2 * (l - 2 * N + 1) / 2 = h + (l - 2 * N + 1) by omega] at this
    · have := hS _ m
      rwa [s1, show h + (2 * (l - 2 * N + 1) + 1) / 2 = h + (l - 2 * N + 1) by omega] at this
  by_cases c3 : l = 3 * N
  · simp only [c3, ite_true, ite_false, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, lt_irrefl, show ¬ 3 * N < 2 * N by omega] at ok ⊢
    obtain rfl := h0 ok.1
    have : FanAboveThreeSure Kn fun w => rungsRung c w 0 := d.rung e (ok.2.imp (fun m => by simpa [fanAboveFourSide] using hS _ m) fun m => by simpa [fanAboveFourSide] using hS _ m)
    intro w w' hw hw'
    simpa [fanAboveThreeAround] using this w w' hw hw'
  · simp only [c1, c2, c3, ite_false]
    exact fun _ _ _ _ => rfl

theorem fanAboveFour_known {whole : Bool} (h0 : whole = true → h = 0) (d : FanAboveThreeDet c Kn S) (hS : ∀ r ∈ vis, S (fanAboveFourSide e r) (h + r / 2)) {f g : List ℤ} (ok : fanAboveFourKnown N whole vis f g = true) :
    FanAboveThreeSure Kn fun w => fanAboveFourEv N (fanAboveFourLinks c e h N w) f - fanAboveFourEv N (fanAboveFourLinks c e h N w) g := fun w w' hw hw' => by
  unfold fanAboveFourKnown at ok
  rw [List.all_eq_true] at ok
  simp only [fanAboveFourEv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  have := ok l (List.mem_range.2 (Finset.mem_range.1 hl))
  rw [Bool.or_eq_true, decide_eq_true_iff] at this
  rcases this with e1 | e1
  · rw [e1]; ring
  · have := fanAboveFour_seen (N := N) h0 d hS e1 w w' hw hw'
    beta_reduce at this
    rw [this]

/-- **The cheapest of some ways**, if the robot knows their differences. -/
theorem fanAboveFour_cheapest {qs : List (List ℕ)} {f : List ℕ → (Sym2 V → ℝ) → ℝ} {g : (Sym2 V → ℝ) → ℝ} (h0 : qs ≠ []) (hs : ∀ p ∈ qs, FanAboveThreeSure Kn fun w => f p w - g w) : ∃ p ∈ qs, ∀ w, Kn w → ∀ p' ∈ qs, f p w ≤ f p' w := by
  by_cases hw : ∃ w, Kn w
  · obtain ⟨w, hw⟩ := hw
    obtain ⟨p, h1, h2⟩ := qs.toFinset.exists_min_image (fun p => f p w) (List.toFinset_nonempty_iff _ |>.2 h0)
    refine ⟨p, List.mem_toFinset.1 h1, fun w' hw' p' hp' => ?_⟩
    have a1 := hs p (List.mem_toFinset.1 h1) w w' hw hw'
    have a2 := hs p' hp' w w' hw hw'
    have a3 := h2 p' (List.mem_toFinset.2 hp')
    beta_reduce at a1 a2 a3
    linarith
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h0
    exact ⟨p, hp, fun w h => absurd ⟨w, h⟩ hw⟩

/-- The links lie in their bounds. -/
def FanAboveFourIn (N : ℕ) (whole : Bool) (bx : List (ℕ × ℕ)) (x : ℕ → ℝ) : Prop :=
  ∀ l, l < 3 * N ∨ (whole = true ∧ l = 3 * N) → (bx.getD l (0, 0)).1 * x (3 * N + 1) ≤ x l ∧ x l ≤ (bx.getD l (0, 0)).2 * x (3 * N + 1)

theorem FanAboveFourIn.set {whole : Bool} {bx : List (ℕ × ℕ)} {x : ℕ → ℝ} (h : FanAboveFourIn N whole bx x) {l : ℕ} {b : ℕ × ℕ} (hb : l < 3 * N ∨ (whole = true ∧ l = 3 * N) → b.1 * x (3 * N + 1) ≤ x l ∧ x l ≤ b.2 * x (3 * N + 1)) : FanAboveFourIn N whole (bx.set l b) x := fun k hk => by
  have : (bx.set l b).getD k (0, 0) = if l = k ∧ k < bx.length then b else bx.getD k (0, 0) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases e1 : l = k
    · subst e1
      by_cases e2 : l < bx.length <;> simp [e2]
    · simp [e1]
  rw [this]
  split_ifs with e1
  · obtain ⟨rfl, -⟩ := e1
    exact hb hk
  · exact h k hk

theorem fanAboveFour_ev_const {x : ℕ → ℝ} (f : List ℤ) (z : ℤ) : fanAboveFourEv N x (fanAboveFourAdd f (List.replicate (3 * N + 1) 0 ++ [-z])) = fanAboveFourEv N x f - z * x (3 * N + 1) := by
  rw [fanAboveFour_ev_add]
  have : fanAboveFourEv N x (List.replicate (3 * N + 1) 0 ++ [-z]) = -z * x (3 * N + 1) := by
    unfold fanAboveFourEv
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    · simp [List.getD_eq_getElem?_getD]
    · intro l hl
      have hl := Finset.mem_range.1 hl
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hl), List.getElem?_replicate]
      simp [hl]
  rw [this]; ring

/-- The form of a certificate costs at least its share. -/
theorem fanAboveFour_form {x : ℕ → ℝ} {W Cs : List (List ℤ)} {C : ℝ} (hW : W ≠ []) (h1 : ∀ f ∈ W, C ≤ fanAboveFourEv N x f) (h2 : ∀ f ∈ Cs, 0 ≤ fanAboveFourEv N x f) (a : List (ℕ × ℕ) × List ℕ) :
    (fanAboveFourForm W Cs a).2 * C ≤ fanAboveFourEv N x (fanAboveFourForm W Cs a).1 := by
  obtain ⟨m, z⟩ := a
  unfold fanAboveFourForm
  rw [fanAboveFour_ev_add]
  have a1 : (((m.map fun m => m.2).sum : ℕ) : ℝ) * C ≤ fanAboveFourEv N x ((m.map fun m => fanAboveFourMul m.2 (W.getD m.1 (W.headD []))).foldr fanAboveFourAdd []) := by
    induction m with
    | nil => simp [fanAboveFour_ev_nil]
    | cons k m ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [fanAboveFour_ev_add, fanAboveFour_ev_mul]
      have mem : W.getD k.1 (W.headD []) ∈ W := by
        rcases Nat.lt_or_ge k.1 W.length with hk | hk
        · rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
        · rw [List.getD_eq_default _ _ hk]
          cases W with
          | nil => exact absurd rfl hW
          | cons f W => exact List.mem_cons_self
      have := mul_le_mul_of_nonneg_left (h1 _ mem) (Nat.cast_nonneg (α := ℝ) k.2)
      push_cast at ih ⊢
      linarith
  have a2 : 0 ≤ fanAboveFourEv N x ((List.zipWith (fun (z : ℕ) f => fanAboveFourMul z f) z Cs).foldr fanAboveFourAdd []) := by
    induction z generalizing Cs with
    | nil => simp [fanAboveFour_ev_nil]
    | cons k z ih =>
      cases Cs with
      | nil => simp [fanAboveFour_ev_nil]
      | cons f Cs =>
        simp only [List.zipWith_cons_cons, List.foldr_cons]
        rw [fanAboveFour_ev_add, fanAboveFour_ev_mul]
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (h2 f List.mem_cons_self)
        have := ih fun f hf => h2 f (List.mem_cons_of_mem _ hf)
        push_cast
        linarith
  linarith

/-- **A tree that passes the test is a plan.**  `E` is what the robot has paid before, `E'` the price of the last leg from the node `J.goal` to `q`; `hT` compares the price with the tours. -/
theorem fanAboveFour_tree {J : FanAboveFourJob} {Ok : (Sym2 V → ℝ) → Prop} {T E E' : (Sym2 V → ℝ) → ℝ} {D' : Bool → ℕ → Prop} (H : RungsLadder G B (h + J.N) c) (h0 : J.whole = true → h = 0) (last : FanAboveThreeLeg G B c (fanAboveFourNode c e h J.goal) q E' D')
    (hT : ∀ w, Ok w → ∀ bx fs, fanAboveFourLeaf J bx fs = true → FanAboveFourIn J.N J.whole bx (fanAboveFourLinks c e h J.N w) → ∀ C, (∀ f ∈ fs, f.2 * C ≤ fanAboveFourEv J.N (fanAboveFourLinks c e h J.N w) f.1) → C + (E w + E' w) ≤ T w) :
    ∀ (A : FanAboveFourTree) (v : ℕ) (vis : List ℕ) (low : Bool) (bx : List (ℕ × ℕ)) (W Cs : List (List ℤ)) (Kn : (Sym2 V → ℝ) → Prop) (S : Bool → ℕ → Prop) (C : (Sym2 V → ℝ) → ℝ), fanAboveFourCheck J A v vis low bx W Cs = true → v < 2 * J.N + 2 → (∀ w, Kn w → Ok w) →
      (∀ r ∈ vis, S (fanAboveFourSide e r) (h + r / 2)) → (J.whole = false → low = true → ∀ a i, i ≤ h → S a i) → (∀ w, Kn w → FanAboveFourIn J.N J.whole bx (fanAboveFourLinks c e h J.N w)) → W ≠ [] → (∀ w, Kn w → ∀ f ∈ W, C w ≤ E w + fanAboveFourEv J.N (fanAboveFourLinks c e h J.N w) f) →
      (∀ w, Kn w → ∀ f ∈ Cs, 0 ≤ fanAboveFourEv J.N (fanAboveFourLinks c e h J.N w) f) → FanAboveThreeGo G B (h + J.N) c T q Kn S C (fanAboveFourNode c e h v) := by
  have unit : ∀ w, fanAboveFourLinks c e h J.N w (3 * J.N + 1) = 2 ^ h / 4 := fun w => by
    unfold fanAboveFourLinks; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  -- the cheapest way
  have pick : ∀ {qs : List (List ℕ)} {F : List ℤ} {v : ℕ} {vis : List ℕ} {Kn : (Sym2 V → ℝ) → Prop} {S : Bool → ℕ → Prop}, FanAboveThreeDet c Kn S → (∀ r ∈ vis, S (fanAboveFourSide e r) (h + r / 2)) → (!qs.isEmpty) = true → (∀ p ∈ qs, fanAboveFourKnown J.N J.whole vis (fanAboveFourWalk J.N v p) F = true) →
      ∃ p ∈ qs, ∀ w, Kn w → ∀ p' ∈ qs, fanAboveFourEv J.N (fanAboveFourLinks c e h J.N w) (fanAboveFourWalk J.N v p) ≤ fanAboveFourEv J.N (fanAboveFourLinks c e h J.N w) (fanAboveFourWalk J.N v p') := fun d hS hq hk =>
    fanAboveFour_cheapest (f := fun p w => fanAboveFourEv J.N (fanAboveFourLinks c e h J.N w) (fanAboveFourWalk J.N _ p)) (by rintro rfl; simp at hq) fun p hp => fanAboveFour_known h0 d hS (hk p hp)
  have grow : ∀ {W : List (List ℤ)} {qs : List (List ℕ)} {v : ℕ} {Kn : (Sym2 V → ℝ) → Prop} {C : (Sym2 V → ℝ) → ℝ} {p : List ℕ}, (∀ w, Kn w → ∀ f ∈ W, C w ≤ E w + fanAboveFourEv J.N (fanAboveFourLinks c e h J.N w) f) →
      (∀ w, Kn w → ∀ p' ∈ qs, fanAboveFourEv J.N (fanAboveFourLinks c e h J.N w) (fanAboveFourWalk J.N v p) ≤ fanAboveFourEv J.N (fanAboveFourLinks c e h J.N w) (fanAboveFourWalk J.N v p')) →
      ∀ w, Kn w → ∀ f ∈ W.flatMap fun f => qs.map fun p => fanAboveFourAdd f (fanAboveFourWalk J.N v p), C w + fanAboveFourEv J.N (fanAboveFourLinks c e h J.N w) (fanAboveFourWalk J.N v p) ≤ E w + fanAboveFourEv J.N (fanAboveFourLinks c e h J.N w) f := fun h1 h2 w hw f hf => by
    obtain ⟨g, hg, hf⟩ := List.mem_flatMap.1 hf
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hf
    rw [fanAboveFour_ev_add]
    linarith [h1 w hw g hg, h2 w hw p' hp']
  have ne : ∀ {W : List (List ℤ)} {qs : List (List ℕ)} {v : ℕ} {p : List ℕ}, W ≠ [] → p ∈ qs → (W.flatMap fun f => qs.map fun p => fanAboveFourAdd f (fanAboveFourWalk J.N v p)) ≠ [] := fun hW hp e => by
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hW
    have := List.flatMap_eq_nil_iff.1 e f hf
    rw [List.map_eq_nil_iff] at this
    rw [this] at hp
    exact absurd hp List.not_mem_nil
  intro A
  induction A with
  | cut l z L R ihL ihR =>
    intro v vis low bx W Cs Kn S C ok hv hK hS hlow hb hW hC hc
    rw [fanAboveFourCheck, Bool.and_eq_true, Bool.and_eq_true] at ok
    refine fanAboveThree_know fun d => ?_
    rcases (fanAboveFour_seen h0 d hS ok.1).split (z * (2 ^ h / 4)) with s | s
    · exact ihL v vis low _ W Cs Kn S C ok.2.1 hv hK hS hlow (fun w hw => (hb w hw).set fun hl => ⟨(hb w hw l hl).1, by rw [unit]; exact s w hw⟩) hW hC hc
    · exact ihR v vis low _ W Cs Kn S C ok.2.2 hv hK hS hlow (fun w hw => (hb w hw).set fun hl => ⟨by rw [unit]; exact s w hw, (hb w hw l hl).2⟩) hW hC hc
  | split f z L R ihL ihR =>
    intro v vis low bx W Cs Kn S C ok hv hK hS hlow hb hW hC hc
    rw [fanAboveFourCheck, Bool.and_eq_true, Bool.and_eq_true] at ok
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
    rw [fanAboveFourCheck] at ok
    simp only [Bool.and_eq_true, List.all_eq_true] at ok
    obtain ⟨⟨o1, o2⟩, o3⟩ := ok
    refine fanAboveThree_know fun d => ?_
    obtain ⟨p, hp, le⟩ := pick d hS o1 fun p hp => (o2 p hp).2
    obtain ⟨⟨p1, p2⟩, p3⟩ := o2 p hp
    obtain ⟨l1, D, l2, l3, l4⟩ := fanAboveFour_walk (e := e) H p v hv p1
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
        have := List.all_eq_true.1 p3 (3 * J.N) (List.mem_range.2 (by omega))
        rw [Bool.or_eq_true, decide_eq_true_iff] at this
        rw [this.resolve_right (fanAboveFour_unseen (by simpa using w0))]
        exact hl
  | done ps cs =>
    intro v vis low bx W Cs Kn S C ok hv hK hS hlow hb hW hC hc
    rw [fanAboveFourCheck] at ok
    simp only [Bool.and_eq_true, List.all_eq_true] at ok
    obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := ok
    refine fanAboveThree_know fun d => ?_
    obtain ⟨p, hp, le⟩ := pick d hS o1 fun p hp => (o2 p hp).1.2
    obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := o2 p hp
    obtain ⟨l1, D, l2, l3, l4⟩ := fanAboveFour_walk (e := e) H p v hv p1
    rw [Nat.eq_of_beq_eq_true p2] at l2
    refine fanAboveThree_done (l2.glue last) (fun a j hj => ?_) fun w hw => ?_
    · by_cases hj' : h ≤ j
      · have key : ∀ r, r < 2 * J.N + 2 → S (fanAboveFourSide e r) (h + r / 2) ∨ D (fanAboveFourSide e r) (h + r / 2) := fun r hr => by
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
      · have w0 : ¬ J.whole = true := fun w0 => hj' (by rw [h0 w0]; exact Nat.zero_le _)
        rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_iff] at o3
        rcases o3 with (o3 | o3) | o3
        · exact absurd o3 w0
        · exact Or.inl (hlow (by simpa using w0) o3 a j (by omega))
        · refine Or.inr (Or.inl (l4 ?_ a j (by omega)))
          have := List.all_eq_true.1 p3 (3 * J.N) (List.mem_range.2 (by omega))
          rw [Bool.or_eq_true, decide_eq_true_iff] at this
          rw [this.resolve_right (fanAboveFour_unseen (by simpa using w0))]
          exact o3
    · have key := hT w (hK w hw) bx _ o4 (hb w hw) (C w + fanAboveFourEv J.N (fanAboveFourLinks c e h J.N w) (fanAboveFourWalk J.N v p) - E w) fun f hf => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
        exact fanAboveFour_form (ne hW hp) (fun f hf => by linarith [grow hC le w hw f hf]) (hc w hw) a
      linarith

end Tree

/-! ## The gaps before column `h` -/

section Below

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K h x y x' y' : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {g : ℕ → Bool} {b b' d d' : Bool} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} {κ : Bool}

/-- **The weights** for `ϑ ≤ 15/4`: the side links of gap `j` weigh at most `15/4 · 2 ^ j`, the one on the side `g j` at least `2 ^ j`, and rung `j` between `2 ^ j` and `15/4 · 2 ^ j`. -/
structure FanAboveFourWeights (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (g : ℕ → Bool) (K : ℕ) : Prop where
  side0 : ∀ a, ∀ j < K, 0 ≤ rungsSide c w a j
  side1 : ∀ a, ∀ j < K, rungsSide c w a j ≤ 15 / 4 * 2 ^ j
  long : ∀ j < K, 2 ^ j ≤ rungsSide c w (g j) j
  rung0 : ∀ j ≤ K, 2 ^ j ≤ rungsRung c w j
  rung1 : ∀ j ≤ K, rungsRung c w j ≤ 15 / 4 * 2 ^ j

/-- **The reserves hold at column `0`**, in whole numbers: `o` passages of the robot, `n` of the tour. -/
theorem fanAboveFour_first : ∀ (κ z : Bool) (o n : Fin 3), (o.1 ≠ 0 ∧ (κ = false ∨ o.1 = 1) ∧ (n.1 ≠ 0 ∨ z = true)) → fanAboveFourTop (4, 15) (1000 * o.1 - 1999 * n.1) ≤ fanAboveFourReserve κ ((n.1 + o.1) % 2) z := by decide +kernel

/-- One gap in whole numbers: `α`, `β` passages of the robot and `p`, `q` of the tour on the two sides, `n` of the tour on the rung behind; the first side is the long one. -/
def fanAboveFourNextOk (κ z : Bool) (α β p q n : ℕ) : Bool :=
  !(decide (α ≠ 0) && decide (β ≠ 0) && (!κ || (decide (α = 1) && decide (β = 1))) && decide ((p + α) % 2 = (q + β) % 2) && (decide (p ≠ 0) || decide (q ≠ 0)) && ((decide (p ≠ 0) && decide (q ≠ 0)) || decide (n ≠ 0) || z)) ||
    decide (fanAboveFourTop (4, 15) (1000 * α - 1999 * p) + fanAboveFourTop (0, 15) (1000 * β - 1999 * q) + fanAboveFourTop (8, 30) (-1999 * n) + fanAboveFourReserve κ ((p + α) % 2) (decide (p ≠ 0) && (decide (q ≠ 0) && (decide (n ≠ 0) || z))) ≤ 2 * fanAboveFourReserve κ ((p + α + n) % 2) z)

/-- **The reserves go from gap to gap**, in whole numbers. -/
theorem fanAboveFour_next : ∀ (κ z : Bool) (α β p q n : Fin 3), fanAboveFourNextOk κ z α β p q n = true := by decide +kernel

/-- The same for weights, `v` is the size of the gap over `4`, `X` what the robot pays before it above the tour; `F` is the long link. -/
theorem fanAboveFour_gap {z : Bool} {α β p q n : ℕ} {v F T R X : ℝ} (hα : α = 1 ∨ α = 2) (hβ : β = 1 ∨ β = 2) (one : κ = true → α = 1 ∧ β = 1) (par : (p + α) % 2 = (q + β) % 2) (used : ¬ (p = 0 ∧ q = 0)) (join : p = 0 ∨ q = 0 → n ≠ 0 ∨ z = true)
    (v0 : 0 ≤ v) (F0 : 4 * v ≤ F) (F1 : F ≤ 15 * v) (T0 : 0 ≤ T) (T1 : T ≤ 15 * v) (R0 : 8 * v ≤ R) (R1 : R ≤ 30 * v)
    (hX : ∀ z' : Bool, (p ≠ 0 → q ≠ 0 → n ≠ 0 ∨ z = true → z' = true) → X ≤ v * fanAboveFourReserve κ ((p + α) % 2) z') :
    X + (1000 * α - 1999 * p) * F + (1000 * β - 1999 * q) * T - 1999 * n * R ≤ 2 * v * fanAboveFourReserve κ ((p + α + n) % 2) z := by
  obtain ⟨p', p1, p2, p3, p4⟩ := fanAboveRungs_small p
  obtain ⟨q', q1, q2, q3, q4⟩ := fanAboveRungs_small q
  obtain ⟨n', n1, n2, n3, n4⟩ := fanAboveRungs_small n
  have key := fanAboveFour_next κ z ⟨α, by omega⟩ ⟨β, by omega⟩ ⟨p', by omega⟩ ⟨q', by omega⟩ ⟨n', by omega⟩
  have a1 : (!κ || (decide (α = 1) && decide (β = 1))) = true := by
    cases κ
    · rfl
    · obtain ⟨rfl, rfl⟩ := one rfl; rfl
  have a2 : ((decide (p' ≠ 0) && decide (q' ≠ 0)) || decide (n' ≠ 0) || z) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, ne_eq, p4, q4, n4]
    by_cases h : p = 0 ∨ q = 0
    · exact (join h).elim (fun h => Or.inl (Or.inr h)) Or.inr
    · exact Or.inl (Or.inl (not_or.1 h))
  have a3 : (decide (p' ≠ 0) || decide (q' ≠ 0)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_iff]; omega
  simp only [fanAboveFourNextOk] at key
  rw [a1, a2, a3, decide_eq_true (show α ≠ 0 by omega), decide_eq_true (show β ≠ 0 by omega), decide_eq_true (show (p' + α) % 2 = (q' + β) % 2 by omega)] at key
  simp only [Bool.and_true, Bool.not_true, Bool.false_or, decide_eq_true_iff] at key
  rw [show (p' + α) % 2 = (p + α) % 2 by omega, show (p' + α + n') % 2 = (p + α + n) % 2 by omega] at key
  have x := hX (decide (p' ≠ 0) && (decide (q' ≠ 0) && (decide (n' ≠ 0) || z))) fun h1 h2 h3 => by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, ne_eq, p4, q4, n4]
    exact ⟨h1, h2, h3⟩
  have key := mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℝ)).2 key) v0
  have t1 := fanAboveFour_top (b := (4, 15)) (u := v) (y := F) (by push_cast; linarith) (by push_cast; linarith) (1000 * (α : ℤ) - 1999 * (p' : ℤ))
  have t2 := fanAboveFour_top (b := (0, 15)) (u := v) (y := T) (by push_cast; linarith) (by push_cast; linarith) (1000 * (β : ℤ) - 1999 * (q' : ℤ))
  have t3 := fanAboveFour_top (b := (8, 30)) (u := v) (y := R) (by push_cast; linarith) (by push_cast; linarith) (-1999 * (n' : ℤ))
  have m1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 p2) (show 0 ≤ F by linarith)
  have m2 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 q2) T0
  have m3 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n2) (show 0 ≤ R by linarith)
  push_cast at key t1 t2 t3
  linarith

/-- **The gaps before column `h`**: what the robot pays there is above `1999/1000` times what the tour pays by at most the reserve.  The robot passes them like the fixed walk between `(d, x')` and `(d', y')`, which are the ends of the tour as far as they lie in the columns up to `h`; for `κ = true` it passes every side link there once. -/
theorem fanAboveFour_below (W : FanAboveFourWeights c w g K) (u : FanAboveLastUse K x y b b' m n) (hh : h ≤ K) (ends : ∀ a, ∀ i ≤ h, fanAboveRungsEnds d x' d' y' a i % 2 = fanAboveRungsEnds b x b' y a i % 2)
    (once : κ = true → d ≠ d' ∧ h ≤ x' ∧ h ≤ y') (e : Bool) (z : Bool) (hz : fanAboveLastJoined m n h → z = true) :
    1000 * fanAboveLastPrice h c w d x' d' y' - 1999 * (n 0 * rungsRung c w 0 + ∑ j ∈ Finset.range h, (m false j * rungsSide c w false j + m true j * rungsSide c w true j + n (j + 1) * rungsRung c w (j + 1))) ≤ 2 ^ h / 4 * fanAboveFourReserve κ ((m e h + fanAboveLastPass d x' d' y' e h) % 2) z := by
  have par : ∀ j ≤ h, (m false j + fanAboveLastPass d x' d' y' false j) % 2 = (m true j + fanAboveLastPass d x' d' y' true j) % 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      have e1 := u.first_even false
      have e2 := u.first_even true
      have f1 := fanAboveLast_pass_first d x' d' y' false
      have f2 := fanAboveLast_pass_first d x' d' y' true
      have g1 := ends false 0 (Nat.zero_le _)
      have g2 := ends true 0 (Nat.zero_le _)
      unfold fanAboveRungsEnds at g1 g2
      omega
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have e1 := u.even false j (by omega)
      have e2 := u.even true j (by omega)
      have f1 := fanAboveLast_pass_even d x' d' y' false j
      have f2 := fanAboveLast_pass_even d x' d' y' true j
      have g1 := ends false (j + 1) hj
      have g2 := ends true (j + 1) hj
      unfold fanAboveRungsEnds at g1 g2
      omega
  have go : ∀ j ≤ h, ∀ z : Bool, (fanAboveLastJoined m n j → z = true) →
      1000 * fanAboveLastPrice j c w d x' d' y' - 1999 * (n 0 * rungsRung c w 0 + ∑ i ∈ Finset.range j, (m false i * rungsSide c w false i + m true i * rungsSide c w true i + n (i + 1) * rungsRung c w (i + 1))) ≤ 2 ^ j / 4 * fanAboveFourReserve κ ((m false j + fanAboveLastPass d x' d' y' false j) % 2) z := by
    intro j
    induction j with
    | zero =>
      intro _ z hz
      have r0 := W.rung0 0 (Nat.zero_le _)
      have r1 := W.rung1 0 (Nat.zero_le _)
      rw [pow_zero] at r0 r1
      obtain ⟨n', n1, n2, n3, n4⟩ := fanAboveRungs_small (n 0)
      have q : (n' + fanAboveLastOver d d') % 2 = (m false 0 + fanAboveLastPass d x' d' y' false 0) % 2 := by
        have e1 := u.first_even false
        have f1 := fanAboveLast_pass_first d x' d' y' false
        have g1 := ends false 0 (Nat.zero_le _)
        unfold fanAboveRungsEnds at g1
        omega
      have o1 : fanAboveLastOver d d' < 3 ∧ fanAboveLastOver d d' ≠ 0 := by unfold fanAboveLastOver; split_ifs <;> simp
      have key := fanAboveFour_first κ z ⟨_, o1.1⟩ ⟨n', by omega⟩ ⟨o1.2, ?_, u.first.imp (fun h => by simpa only [ne_eq, n4] using h) hz⟩
      swap
      · cases κ
        · exact Or.inl rfl
        · exact Or.inr (by simp [fanAboveLastOver, (once rfl).1])
      simp only at key
      rw [q] at key
      have top := fanAboveFour_top (b := (4, 15)) (u := 1 / 4) (y := rungsRung c w 0) (by push_cast; linarith) (by push_cast; linarith) (1000 * (fanAboveLastOver d d' : ℤ) - 1999 * (n' : ℤ))
      have key := (Int.cast_le (R := ℝ)).2 key
      have n2 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n2) (show 0 ≤ rungsRung c w 0 by linarith)
      rw [fanAboveLastPrice, Finset.sum_range_zero, Finset.sum_range_zero, pow_zero]
      push_cast at top
      linarith
    | succ j ih =>
      intro hj z hz
      have pj : (0 : ℝ) < 2 ^ j := by positivity
      have pr := par j (by omega)
      have used := u.used j (by omega)
      have join := fun h => (u.joined j (by omega) h).imp id hz
      have next : (m false j + fanAboveLastPass d x' d' y' false j + n (j + 1)) % 2 = (m false (j + 1) + fanAboveLastPass d x' d' y' false (j + 1)) % 2 := by
        have e1 := u.even false j (by omega)
        have f1 := fanAboveLast_pass_even d x' d' y' false j
        have g1 := ends false (j + 1) hj
        unfold fanAboveRungsEnds at g1
        omega
      have one : κ = true → ∀ a, fanAboveLastPass d x' d' y' a j = 1 := fun hκ a => by
        obtain ⟨o1, o2, o3⟩ := once hκ
        have f1 : j < x' := by omega
        have f2 : j < y' := by omega
        unfold fanAboveLastPass
        cases a <;> cases d <;> cases d' <;> simp_all
      have r0 := W.rung0 (j + 1) (by omega)
      have r1 := W.rung1 (j + 1) (by omega)
      rw [pow_succ] at r0 r1
      have s0 := fun a => W.side0 a j (by omega)
      have s1 := fun a => W.side1 a j (by omega)
      have lg := W.long j (by omega)
      have before := fun z' (h : m false j ≠ 0 → m true j ≠ 0 → n (j + 1) ≠ 0 ∨ z = true → z' = true) => ih (by omega) z' fun hZ => h hZ.1 hZ.2.1 ((u.behind j hZ).imp id hz)
      have e : 1000 * fanAboveLastPrice (j + 1) c w d x' d' y' - 1999 * (n 0 * rungsRung c w 0 + ∑ i ∈ Finset.range (j + 1), (m false i * rungsSide c w false i + m true i * rungsSide c w true i + n (i + 1) * rungsRung c w (i + 1))) =
          1000 * fanAboveLastPrice j c w d x' d' y' - 1999 * (n 0 * rungsRung c w 0 + ∑ i ∈ Finset.range j, (m false i * rungsSide c w false i + m true i * rungsSide c w true i + n (i + 1) * rungsRung c w (i + 1))) +
            (1000 * fanAboveLastPass d x' d' y' false j - 1999 * m false j) * rungsSide c w false j + (1000 * fanAboveLastPass d x' d' y' true j - 1999 * m true j) * rungsSide c w true j - 1999 * n (j + 1) * rungsRung c w (j + 1) := by
        unfold fanAboveLastPrice
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      rw [e, ← next, show (2 : ℝ) ^ (j + 1) / 4 = 2 * (2 ^ j / 4) by ring]
      cases gj : g j <;> rw [gj] at lg
      · exact fanAboveFour_gap (fanAboveLast_pass _ _ _ _ _ _) (fanAboveLast_pass _ _ _ _ _ _) (fun hκ => ⟨one hκ _, one hκ _⟩) pr used join (by positivity) (by linarith) (by linarith [s1 false]) (s0 true) (by linarith [s1 true]) (by linarith) (by linarith) before
      · have key := fanAboveFour_gap (fanAboveLast_pass d x' d' y' true j) (fanAboveLast_pass d x' d' y' false j) (κ := κ) (z := z) (n := n (j + 1)) (p := m true j) (q := m false j) (F := rungsSide c w true j) (T := rungsSide c w false j) (fun hκ => ⟨one hκ _, one hκ _⟩) pr.symm (fun h => used h.symm) (fun h => join h.symm) (v := 2 ^ j / 4) (by positivity) (by linarith) (by linarith [s1 true]) (s0 false) (by linarith [s1 false]) (R := rungsRung c w (j + 1)) (by linarith) (by linarith) fun z' h => by
          rw [← pr]; exact before z' fun a b => h b a
        rw [show (m true j + fanAboveLastPass d x' d' y' true j + n (j + 1)) % 2 = (m false j + fanAboveLastPass d x' d' y' false j + n (j + 1)) % 2 by omega] at key
        linarith
  have key := go h le_rfl z hz
  cases e
  · exact key
  · rwa [par h le_rfl] at key

end Below

/-! ## The price of a plan against a tour -/

section Price

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {h x y x' y' : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {g : ℕ → Bool} {e b b' d d' : Bool} {J : FanAboveFourJob}

/-- **Where the ends lie**: `J` describes the tours from `(b, x)` to `(b', y)`, seen from column `h`; before column `h` the robot walks like the fixed walk between `(d, x')` and `(d', y')`. -/
structure FanAboveFourPlace (J : FanAboveFourJob) (h : ℕ) (e b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) (d : Bool) (x' : ℕ) (d' : Bool) (y' : ℕ) : Prop where
  zero : J.whole = true → h = 0
  ends : ∀ v < 2 * J.N + 2, J.whole = true ∨ 2 ≤ v → fanAboveRungsEnds b x b' y (fanAboveFourSide e v) (h + v / 2) = fanAboveFourEnds J.s J.t v
  low : J.whole = false → ∀ a, ∀ i ≤ h, fanAboveRungsEnds d x' d' y' a i % 2 = fanAboveRungsEnds b x b' y a i % 2
  once : J.whole = false → J.once = true → d ≠ d' ∧ h ≤ x' ∧ h ≤ y'
  k : J.whole = false → J.k % 2 = fanAboveLastPass d x' d' y' e h % 2

/-- What the robot pays before column `h`, apart from the way around column `0`. -/
noncomputable def fanAboveFourRest (J : FanAboveFourJob) (h : ℕ) (c : Bool → ℕ → V) (d : Bool) (x' : ℕ) (d' : Bool) (y' : ℕ) (w : Sym2 V → ℝ) : ℝ := if J.whole then 0 else fanAboveLastPrice h c w d x' d' y' - fanAboveThreeAround c w h

/-- **The price against a tour.** -/
theorem fanAboveFour_price (H : RungsLadder G B (h + J.N) c) (W : FanAboveFourWeights c w g (h + J.N)) (hx : x ≤ h + J.N) (hy : y ≤ h + J.N) (S : FanAboveFourPlace J h e b x b' y d x' d' y') {bx : List (ℕ × ℕ)} {fs : List (List ℤ × ℕ)} (ok : fanAboveFourLeaf J bx fs = true)
    (hb : FanAboveFourIn J.N J.whole bx (fanAboveFourLinks c e h J.N w)) {C : ℝ} (hC : ∀ f ∈ fs, f.2 * C ≤ fanAboveFourEv J.N (fanAboveFourLinks c e h J.N w) f.1) {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) :
    C + fanAboveFourRest J h c d x' d' y' w ≤ 1999 / 1000 * walkWeight w Q := by
  obtain ⟨m, n, u, hu⟩ := fanAboveLast_use H hx hy hQ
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
  have pass : FanAboveFourPasses J.N J.s J.t (fun i => sm (m e (h + i))) (fun i => sm (m (!e) (h + i))) (fun i => sm (n (h + i + 1))) (fun i => fanAboveLastJoined m n (h + i)) := by
    refine ⟨fun i => s1 _, fun i => s1 _, fun i => s1 _, (s4 _).2 (u.last e), (s4 _).2 (u.last _), fun z => z.1 (u.last false), fun i hi => ?_, fun i hi => ?_, fun i hi z => ?_, fun i hi z => ?_, fun i hi z => ?_⟩
    · have e1 := u.even e (h + i) (by omega)
      have e2 := S.ends (2 * (i + 1)) (by omega) (Or.inr (by omega))
      rw [s0, show h + 2 * (i + 1) / 2 = h + i + 1 by omega] at e2
      unfold fanAboveRungsEnds at e2
      have a1 := s3 (m e (h + i))
      have a2 := s3 (m e (h + (i + 1)))
      have a3 := s3 (n (h + i + 1))
      rw [show 2 * i + 2 = 2 * (i + 1) by ring]
      change (sm (m e (h + i)) + (sm (m e (h + (i + 1))) + sm (n (h + i + 1)) + _)) % 2 = 0
      rw [← add_assoc h i 1] at a2 ⊢
      omega
    · have e1 := u.even (!e) (h + i) (by omega)
      have e2 := S.ends (2 * (i + 1) + 1) (by omega) (Or.inr (by omega))
      rw [s0', show h + (2 * (i + 1) + 1) / 2 = h + i + 1 by omega] at e2
      unfold fanAboveRungsEnds at e2
      have a1 := s3 (m (!e) (h + i))
      have a2 := s3 (m (!e) (h + (i + 1)))
      have a3 := s3 (n (h + i + 1))
      rw [show 2 * i + 3 = 2 * (i + 1) + 1 by ring]
      change (sm (m (!e) (h + i)) + (sm (m (!e) (h + (i + 1))) + sm (n (h + i + 1)) + _)) % 2 = 0
      rw [← add_assoc h i 1] at a2 ⊢
      omega
    · simp only [s4] at z
      exact u.used (h + i) (by omega) (by
        cases e
        exacts [z, z.symm])
    · simp only [s4] at z
      simp only [ne_eq, s4]
      exact u.joined (h + i) (by omega) (by
        cases e
        exacts [z, z.symm])
    · simp only [ne_eq, s4]
      exact ⟨(both _ ⟨z.1, z.2.1⟩).1, (both _ ⟨z.1, z.2.1⟩).2, u.behind (h + i) z⟩
  have u0 : 0 ≤ fanAboveFourLinks c e h J.N w (3 * J.N + 1) := by rw [unit]; positivity
  -- the whole tour
  have tour : fanAboveFourTour J.N (fanAboveFourLinks c e h J.N w) (fun i => sm (m e (h + i))) (fun i => sm (m (!e) (h + i))) (fun i => sm (n (h + i + 1))) ≤ ∑ i ∈ Finset.range J.N, (m false (h + i) * rungsSide c w false (h + i) + m true (h + i) * rungsSide c w true (h + i) + n (h + i + 1) * rungsRung c w (h + i + 1)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have l1 : fanAboveFourLinks c e h J.N w (2 * J.N + i) = rungsRung c w (h + i + 1) := by
      unfold fanAboveFourLinks; rw [ite_eq_right (by omega), ite_eq_left (by omega), show 2 * J.N + i - 2 * J.N + 1 = i + 1 by omega, add_assoc]
    have l2 : fanAboveFourLinks c e h J.N w (2 * i) = rungsSide c w e (h + i) := by
      unfold fanAboveFourLinks; rw [ite_eq_left (by omega), s0, show 2 * i / 2 = i by omega]
    have l3 : fanAboveFourLinks c e h J.N w (2 * i + 1) = rungsSide c w (!e) (h + i) := by
      unfold fanAboveFourLinks; rw [ite_eq_left (by omega), s0', show (2 * i + 1) / 2 = i by omega]
    rw [l1, l2, l3]
    have mul : ∀ (k : ℕ) {z : ℝ}, 0 ≤ z → (sm k : ℝ) * z ≤ k * z := fun k z hz => mul_le_mul_of_nonneg_right (by exact_mod_cast s2 k) hz
    have a1 := mul (m e (h + i)) (W.side0 e (h + i) (by omega))
    have a2 := mul (m (!e) (h + i)) (W.side0 (!e) (h + i) (by omega))
    have a3 := mul (n (h + i + 1)) ((pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _).trans (W.rung0 (h + i + 1) (by omega)))
    cases e <;> simp only [Bool.not_false, Bool.not_true] at a1 a2 ⊢ <;> linarith
  rw [hu, Finset.sum_range_add, fanAboveFourRest]
  have fin : ∀ {F D : ℝ}, 0 < D → D * F ≤ 0 → F ≤ 0 := fun hD h => by
    by_contra hF
    exact absurd h (not_le.2 (mul_pos hD (not_le.1 hF)))
  cases hw : J.whole
  · obtain ⟨f, f1, f2, -, f4⟩ := fanAboveFour_leaf ok u0 pass (fun l hl => hb l (Or.inl hl)) (Y := 1000 * fanAboveLastPrice h c w d x' d' y' - 1999 * (n 0 * rungsRung c w 0 + ∑ j ∈ Finset.range h, (m false j * rungsSide c w false j + m true j * rungsSide c w true j + n (j + 1) * rungsRung c w (j + 1)))) (n := 0) (fun h => by simp [hw] at h) fun _ z hz => by
      rw [unit, show (sm (m e (h + 0)) + J.k) % 2 = (m e h + fanAboveLastPass d x' d' y' e h) % 2 by have := s3 (m e h); have := S.k hw; rw [add_zero]; omega]
      exact fanAboveFour_below W u (by omega) (S.low hw) (S.once hw) e z hz
    rw [hw, ite_eq_right (by simp), around] at f4
    rw [ite_eq_right (by simp)]
    have c1 := hC f f1
    have p : (0 : ℝ) < f.2 := by exact_mod_cast f2
    have c2 := mul_le_mul_of_nonneg_left tour p.le
    have := fin (F := 1000 * (C + (fanAboveLastPrice h c w d x' d' y' - fanAboveThreeAround c w h)) - 1999 * (n 0 * rungsRung c w 0 + (∑ j ∈ Finset.range h, (m false j * rungsSide c w false j + m true j * rungsSide c w true j + n (j + 1) * rungsRung c w (j + 1)) + ∑ i ∈ Finset.range J.N, (m false (h + i) * rungsSide c w false (h + i) + m true (h + i) * rungsSide c w true (h + i) + n (h + i + 1) * rungsRung c w (h + i + 1))))) p (by linarith)
    linarith
  · obtain rfl := S.zero hw
    have a0 : fanAboveThreeAround c w 0 = rungsRung c w 0 := by simp [fanAboveThreeAround]
    have r0 := W.rung0 0 (Nat.zero_le _)
    rw [pow_zero] at r0
    obtain ⟨f, f1, f2, -, f4⟩ := fanAboveFour_leaf ok u0 pass (fun l hl => hb l (Or.inl hl)) (n := sm (n 0)) (Y := -(1999 * (sm (n 0) : ℕ) * fanAboveFourLinks c e 0 J.N w (3 * J.N))) (fun _ => by
      refine ⟨hb _ (Or.inr ⟨hw, rfl⟩), s1 _, ?_, ?_, rfl⟩
      · have e1 := u.first_even e
        have e2 := S.ends (2 * 0) (by omega) (Or.inl hw)
        rw [s0] at e2
        unfold fanAboveRungsEnds at e2
        simp only [Nat.mul_zero, Nat.zero_div, Nat.add_zero] at e2 ⊢
        have a1 := s3 (m e 0)
        have a3 := s3 (n 0)
        omega
      · rw [ne_eq, s4]; exact u.first) fun h => by simp [hw] at h
    rw [hw, ite_eq_left rfl, around, a0] at f4
    rw [ite_eq_left rfl, Finset.sum_range_zero]
    have c1 := hC f f1
    have p : (0 : ℝ) < f.2 := by exact_mod_cast f2
    have c2 := mul_le_mul_of_nonneg_left tour p.le
    have c3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 (s2 (n 0))) (by linarith : 0 ≤ rungsRung c w 0)) p.le
    have := fin (F := 1000 * C - 1999 * (n 0 * rungsRung c w 0 + ∑ i ∈ Finset.range J.N, (m false (0 + i) * rungsSide c w false (0 + i) + m true (0 + i) * rungsSide c w true (0 + i) + n (0 + i + 1) * rungsRung c w (0 + i + 1)))) p (by linarith)
    linarith

/-- The pattern of the long links in the last `N` gaps. -/
def fanAboveFourSigns (g : ℕ → Bool) (e : Bool) (h N : ℕ) : List Bool := (List.range N).map fun i => g (h + i) == !e

omit [DecidableEq V] in
/-- The links lie in the bounds at the start. -/
theorem fanAboveFour_box {N : ℕ} (hN : N ≤ 4) {whole : Bool} (h0 : whole = true → h = 0) (W : FanAboveFourWeights c w g (h + N)) : FanAboveFourIn N whole (fanAboveFourBox N (fanAboveFourSigns g e h N)) (fanAboveFourLinks c e h N w) := by
  have unit : fanAboveFourLinks c e h N w (3 * N + 1) = 2 ^ h / 4 := by
    unfold fanAboveFourLinks; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have p : (0 : ℝ) < 2 ^ h := by positivity
  have side : ∀ i < N, ∀ a, ((if (g (h + i) == !e) = (a == e) then 0 else 4 * 2 ^ i : ℕ) : ℝ) * (2 ^ h / 4) ≤ rungsSide c w a (h + i) ∧ rungsSide c w a (h + i) ≤ ((15 * 2 ^ i : ℕ) : ℝ) * (2 ^ h / 4) := fun i hi a => by
    have a1 := W.side0 a (h + i) (by omega)
    have a2 := W.side1 a (h + i) (by omega)
    have a3 := W.long (h + i) (by omega)
    rw [pow_add] at a2 a3
    refine ⟨?_, by push_cast; linarith⟩
    split_ifs with q
    · simpa using a1
    · have : g (h + i) = a := by
        revert q
        cases g (h + i) <;> cases e <;> cases a <;> simp
      rw [this] at a3
      push_cast; linarith
  have rung : ∀ i < N, ((4 * 2 ^ (i + 1) : ℕ) : ℝ) * (2 ^ h / 4) ≤ rungsRung c w (h + (i + 1)) ∧ rungsRung c w (h + (i + 1)) ≤ ((15 * 2 ^ (i + 1) : ℕ) : ℝ) * (2 ^ h / 4) := fun i hi => by
    have a1 := W.rung0 (h + (i + 1)) (by omega)
    have a2 := W.rung1 (h + (i + 1)) (by omega)
    rw [pow_add] at a1 a2
    push_cast
    exact ⟨by linarith, by linarith⟩
  intro l hl
  rw [unit]
  have sg : ∀ i < N, (fanAboveFourSigns g e h N)[i]?.getD false = (g (h + i) == !e) := fun i hi => by simp [fanAboveFourSigns, hi]
  have key : ∀ l, l < 3 * N ∨ l = 3 * N → (fanAboveFourBox N (fanAboveFourSigns g e h N)).getD l (0, 0) = if l < 2 * N then (if l % 2 = 0 then (if g (h + l / 2) == !e then 0 else 4 * 2 ^ (l / 2), 15 * 2 ^ (l / 2)) else (if g (h + l / 2) == !e then 4 * 2 ^ (l / 2) else 0, 15 * 2 ^ (l / 2))) else if l < 3 * N then (4 * 2 ^ (l - 2 * N + 1), 15 * 2 ^ (l - 2 * N + 1)) else (4, 15) := fun l hl => by
    have s0 := sg 0
    have s1 := sg 1
    have s2 := sg 2
    have s3 := sg 3
    unfold fanAboveFourBox
    generalize fanAboveFourSigns g e h N = L at s0 s1 s2 s3 ⊢
    have hl : l ≤ 3 * N := by omega
    clear sg side rung W unit
    interval_cases N <;> simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil] <;> interval_cases l <;> simp [s0, s1, s2, s3]
  rcases hl with hl | ⟨hw, rfl⟩
  · rw [key l (Or.inl hl)]
    unfold fanAboveFourLinks
    by_cases c1 : l < 2 * N
    · rw [ite_eq_left c1, ite_eq_left c1]
      have k := side (l / 2) (by omega) (fanAboveFourSide e l)
      unfold fanAboveFourSide at k ⊢
      split_ifs at k ⊢ <;> simp_all
    · rw [ite_eq_right c1, ite_eq_left hl, ite_eq_right c1, ite_eq_left hl]
      exact rung _ (by omega)
  · obtain rfl := h0 hw
    rw [key _ (Or.inr rfl), ite_eq_right (by omega), ite_eq_right (by omega)]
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

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {h N x y x' y' r r' : ℕ} {c : Bool → ℕ → V} {g : ℕ → Bool} {e b b' d d' : Bool} {J : FanAboveFourJob} {Ok : (Sym2 V → ℝ) → Prop} {T E₁ E₂ : (Sym2 V → ℝ) → ℝ} {D₁ D₂ : Bool → ℕ → Prop} {A : FanAboveFourTree}

omit [DecidableEq V] in
/-- Different numbers are different nodes. -/
theorem fanAboveFour_same (e : Bool) (h v r : ℕ) : (fanAboveFourSide e v, h + v / 2) = (fanAboveFourSide e r, h + r / 2) ↔ v = r := by
  constructor
  · intro H
    obtain ⟨h1, h2⟩ := Prod.mk.inj H
    unfold fanAboveFourSide at h1
    have : v % 2 = r % 2 := by
      rcases Nat.mod_two_eq_zero_or_one v with a | a <;> rcases Nat.mod_two_eq_zero_or_one r with a' | a' <;> rw [a, a'] at h1 ⊢ <;> simp at h1
    omega
  · rintro rfl; rfl

/-- **A tree that passes the test gives a plan with a price**, if the two ends lie as `J` says. -/
theorem fanAboveFour_run (H : RungsLadder G B (h + J.N) c) (W : ∀ w, Ok w → FanAboveFourWeights c w g (h + J.N)) (hN : J.N ≤ 4) (hs : J.start < 2 * J.N + 2) (hx : x ≤ h + J.N) (hy : y ≤ h + J.N) (S : FanAboveFourPlace J h e b x b' y d x' d' y')
    (ok : fanAboveFourGood J (fanAboveFourSigns g e h J.N) A = true) (l₁ : FanAboveThreeLeg G B c (c b x) (fanAboveFourNode c e h J.start) E₁ D₁) (l₂ : FanAboveThreeLeg G B c (fanAboveFourNode c e h J.goal) (c b' y) E₂ D₂)
    (sum : ∀ w, E₁ w + E₂ w = fanAboveFourRest J h c d x' d' y' w) (hT : FanAboveThreeGoal G B Ok (c b x) (c b' y) T) : FanAboveEndPlan G B Ok (c b x) (c b' y) (· ∈ B) T := by
  have l₁ : FanAboveThreeLeg G B c (c b x) (fanAboveFourNode c e h J.start) E₁ (fun a j => a = fanAboveFourSide e J.start ∧ j = h + J.start / 2) := by
    obtain ⟨L, a1, a2, -⟩ := l₁
    refine ⟨L, a1, a2, ?_⟩
    rintro a j ⟨rfl, rfl⟩
    exact List.mem_of_getLast? a1.last
  refine fanAboveThree_start H (fanAboveThree_go l₁ fun Kn s => ?_)
  refine fanAboveFour_tree (E := E₁) H S.zero l₂ (fun w hw bx fs o i C hC => hT w hw _ fun Q hQ => ?_) A J.start [J.start] false _ [[]] [] Kn _ _ ok hs s (fun r hr => ?_) (fun _ h => by simp at h) (fun w hw => fanAboveFour_box hN S.zero (W w (s w hw))) (by simp) (fun w _ f hf => ?_) (fun w _ f hf => by simp at hf)
  · rw [sum]; exact fanAboveFour_price H (W w hw) hx hy S o i hC hQ
  · obtain rfl := List.mem_singleton.1 hr
    exact Or.inr ⟨rfl, rfl⟩
  · rw [List.mem_singleton.1 hf, fanAboveFour_ev_nil]; linarith

/-- **`s` before the last `N` gaps**: the robot climbs to the side of `t` (`σ = 0`) or to the other one (`σ = 1`); `r` is the number of `t`. -/
theorem fanAboveFour_run_low (e : Bool) (σ r : ℕ) (hJ : J = ⟨N, false, 99, r, σ, r, false, 2 - σ⟩) (hσ : σ ≤ 1) (h2 : 2 ≤ r) (hr : r < 2 * N + 2) (H : RungsLadder G B (h + N) c) (W : ∀ w, Ok w → FanAboveFourWeights c w g (h + N)) (hN : N ≤ 4) (hx : x ≤ h)
    (ok : fanAboveFourGood J (fanAboveFourSigns g e h N) A = true) (hT : FanAboveThreeGoal G B Ok (c b x) (c (fanAboveFourSide e r) (h + r / 2)) T) : FanAboveEndPlan G B Ok (c b x) (c (fanAboveFourSide e r) (h + r / 2)) (· ∈ B) T := by
  subst hJ
  have l₁ := fanAboveThree_climb H hx (show h < h + N by omega) b (!fanAboveFourSide e σ)
  rw [Bool.not_not] at l₁
  have st : fanAboveFourNode c e h σ = c (fanAboveFourSide e σ) h := by unfold fanAboveFourNode; rw [show h + σ / 2 = h by omega]
  rw [← st] at l₁
  refine fanAboveFour_run (J := ⟨N, false, 99, r, σ, r, false, 2 - σ⟩) (d := b) (x' := x) (d' := !fanAboveFourSide e σ) (y' := h + N) H W hN (by first | omega | (simp only; omega)) (by omega) (by first | omega | (simp only; omega)) ⟨by simp, fun v hv h' => ?_, fun _ a i hi => ?_, by simp, fun _ => ?_⟩ ok l₁ (fanAboveThree_here H _ (by first | omega | (simp only; omega))) (fun w => ?_) hT
  · simp only [Bool.false_eq_true, false_or] at hv h'
    unfold fanAboveRungsEnds fanAboveFourEnds
    simp only [fanAboveFour_same]
    rw [ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (show ¬ v = 99 by omega)]
  · unfold fanAboveRungsEnds
    rw [ite_eq_right (show ¬ (a, i) = (!fanAboveFourSide e σ, h + N) by simp only [Prod.mk.injEq]; omega), ite_eq_right (show ¬ (a, i) = (fanAboveFourSide e r, h + r / 2) by simp only [Prod.mk.injEq]; omega)]
  · obtain rfl | rfl : σ = 0 ∨ σ = 1 := by omega
    · simp [fanAboveLastPass, fanAboveFourSide, show ¬ h < x by omega]
    · simp [fanAboveLastPass, fanAboveFourSide, show ¬ h < x by omega, show 0 < N by omega]
  · simp [fanAboveFourRest]

/-- **`t` before the last `N` gaps**, `r` is the number of `s`. -/
theorem fanAboveFour_run_back (e : Bool) (σ r : ℕ) (hJ : J = ⟨N, false, r, 99, r, σ, false, 2 - σ⟩) (hσ : σ ≤ 1) (h2 : 2 ≤ r) (hr : r < 2 * N + 2) (H : RungsLadder G B (h + N) c) (W : ∀ w, Ok w → FanAboveFourWeights c w g (h + N)) (hN : N ≤ 4) (hy : y ≤ h)
    (ok : fanAboveFourGood J (fanAboveFourSigns g e h N) A = true) (hT : FanAboveThreeGoal G B Ok (c (fanAboveFourSide e r) (h + r / 2)) (c b' y) T) : FanAboveEndPlan G B Ok (c (fanAboveFourSide e r) (h + r / 2)) (c b' y) (· ∈ B) T := by
  subst hJ
  have l₂ := (fanAboveThree_climb H hy (show h < h + N by omega) b' (!fanAboveFourSide e σ)).back
  rw [Bool.not_not] at l₂
  have st : fanAboveFourNode c e h σ = c (fanAboveFourSide e σ) h := by unfold fanAboveFourNode; rw [show h + σ / 2 = h by omega]
  rw [← st] at l₂
  refine fanAboveFour_run (J := ⟨N, false, r, 99, r, σ, false, 2 - σ⟩) (d := b') (x' := y) (d' := !fanAboveFourSide e σ) (y' := h + N) H W hN (by omega) (by first | omega | (simp only; omega)) (by omega) ⟨by simp, fun v hv h' => ?_, fun _ a i hi => ?_, by simp, fun _ => ?_⟩ ok (fanAboveThree_here H _ (by omega)) l₂ (fun w => ?_) hT
  · simp only [Bool.false_eq_true, false_or] at hv h'
    unfold fanAboveRungsEnds fanAboveFourEnds
    simp only [fanAboveFour_same]
    rw [ite_eq_right (show ¬ (fanAboveFourSide e v, h + v / 2) = (b', y) by simp only [Prod.mk.injEq]; omega), ite_eq_right (show ¬ v = 99 by omega)]
  · unfold fanAboveRungsEnds
    rw [ite_eq_right (show ¬ (a, i) = (!fanAboveFourSide e σ, h + N) by simp only [Prod.mk.injEq]; omega), ite_eq_right (show ¬ (a, i) = (fanAboveFourSide e r, h + r / 2) by simp only [Prod.mk.injEq]; omega), add_zero, zero_add]
  · obtain rfl | rfl : σ = 0 ∨ σ = 1 := by omega
    · simp [fanAboveLastPass, fanAboveFourSide, show ¬ h < y by omega]
    · simp [fanAboveLastPass, fanAboveFourSide, show ¬ h < y by omega, show 0 < N by omega]
  · simp [fanAboveFourRest]

omit [DecidableEq V] in
/-- Both ends behind column `h`: where they lie. -/
theorem fanAboveFour_place_top (e : Bool) {r r' k k' : ℕ} (h2 : 2 ≤ r) (h2' : 2 ≤ r') (N : ℕ) : FanAboveFourPlace ⟨N, false, r, r', k, k', true, 1⟩ h e (fanAboveFourSide e r) (h + r / 2) (fanAboveFourSide e r') (h + r' / 2) (!e) (h + N + 1) e (h + N + 1) := by
  refine ⟨by simp, fun v _ _ => ?_, fun _ a i hi => ?_, fun _ _ => ⟨by simp, by omega, by omega⟩, fun _ => ?_⟩
  · unfold fanAboveRungsEnds fanAboveFourEnds
    simp only [fanAboveFour_same]
  · unfold fanAboveRungsEnds
    rw [ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega)]
  · simp [fanAboveLastPass, show h < h + N + 1 by omega]

/-- **Both ends behind column `h`**, `r` and `r'` are their numbers. -/
theorem fanAboveFour_run_top (e : Bool) (r r' : ℕ) (hJ : J = ⟨N, false, r, r', r, r', true, 1⟩) (h2 : 2 ≤ r) (h2' : 2 ≤ r') (hr : r < 2 * N + 2) (hr' : r' < 2 * N + 2) (H : RungsLadder G B (h + N) c) (W : ∀ w, Ok w → FanAboveFourWeights c w g (h + N)) (hN : N ≤ 4)
    (ok : fanAboveFourGood J (fanAboveFourSigns g e h N) A = true) (hT : FanAboveThreeGoal G B Ok (c (fanAboveFourSide e r) (h + r / 2)) (c (fanAboveFourSide e r') (h + r' / 2)) T) : FanAboveEndPlan G B Ok (c (fanAboveFourSide e r) (h + r / 2)) (c (fanAboveFourSide e r') (h + r' / 2)) (· ∈ B) T := by
  subst hJ
  refine fanAboveFour_run (J := ⟨N, false, r, r', r, r', true, 1⟩) H W hN hr (by first | omega | (simp only; omega)) (by first | omega | (simp only; omega)) (fanAboveFour_place_top e h2 h2' N) ok (fanAboveThree_here H _ (by omega)) (fanAboveThree_here H _ (by first | omega | (simp only; omega))) (fun w => ?_) hT
  simp [fanAboveFourRest, fanAboveThree_price_around (c := c) (w := w) (e := e) (show h ≤ h + N + 1 by omega) (show h ≤ h + N + 1 by omega)]

omit [DecidableEq V] in
theorem fanAboveFour_place_whole (e : Bool) (r r' k k' : ℕ) (N : ℕ) : FanAboveFourPlace ⟨N, true, r, r', k, k', false, 0⟩ 0 e (fanAboveFourSide e r) (0 + r / 2) (fanAboveFourSide e r') (0 + r' / 2) true 0 true 0 :=
  ⟨fun _ => rfl, fun v _ _ => by
    unfold fanAboveRungsEnds fanAboveFourEnds
    simp only [fanAboveFour_same], by simp, by simp, by simp⟩

/-- **The whole ladder**: `h = 0`, any two nodes. -/
theorem fanAboveFour_run_whole (e : Bool) (r r' : ℕ) (hJ : J = ⟨N, true, r, r', r, r', false, 0⟩) (hr : r < 2 * N + 2) (hr' : r' < 2 * N + 2) (H : RungsLadder G B (0 + N) c) (W : ∀ w, Ok w → FanAboveFourWeights c w g (0 + N)) (hN : N ≤ 4)
    (ok : fanAboveFourGood J (fanAboveFourSigns g e 0 N) A = true) (hT : FanAboveThreeGoal G B Ok (c (fanAboveFourSide e r) (0 + r / 2)) (c (fanAboveFourSide e r') (0 + r' / 2)) T) : FanAboveEndPlan G B Ok (c (fanAboveFourSide e r) (0 + r / 2)) (c (fanAboveFourSide e r') (0 + r' / 2)) (· ∈ B) T := by
  subst hJ
  refine fanAboveFour_run (J := ⟨N, true, r, r', r, r', false, 0⟩) H W hN hr (by first | omega | (simp only; omega)) (by first | omega | (simp only; omega)) (fanAboveFour_place_whole e r r' r r' N) ok (fanAboveThree_here H _ (by omega)) (fanAboveThree_here H _ (by first | omega | (simp only; omega))) (fun w => ?_) hT
  simp [fanAboveFourRest]

end Run

/-! ## The fixed walk -/

section Fixed

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {h x y : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {g : ℕ → Bool} {b b' : Bool} {Q : List V}

/-- The fixed walk against all tours: both ends before the last two gaps (`99`), or on different sides behind them. -/
theorem fanAboveFour_fixed_two : (∀ a b : Bool, fanAboveFourLeaf ⟨2, false, 99, 99, 0, 0, false, 0⟩ (fanAboveFourBox 2 [a, b]) [([2, 2, 2, 2, 0, 0, 1, 0], 1)] = true) ∧
    ∀ (a b : Bool) (i j : Fin 2), fanAboveFourLeaf ⟨2, false, 2 * i + 3, 2 * j + 2, 0, 0, true, 1⟩ (fanAboveFourBox 2 [a, b]) [([1, 1, 2 - j, 2 - i, 0, 0, 1, 0], 1)] = true := by decide +kernel

/-- The fixed walk for one gap. -/
theorem fanAboveFour_fixed_one : ∀ (a : Bool) (r r' : Fin 4), r ≠ r' → fanAboveFourLeaf ⟨1, true, r, r', 0, 0, false, 0⟩ (fanAboveFourBox 1 [a]) [([fanAboveLastPass (fanAboveFourSide true r) (r / 2) (fanAboveFourSide true r') (r' / 2) true 0, fanAboveLastPass (fanAboveFourSide true r) (r / 2) (fanAboveFourSide true r') (r' / 2) false 0, 0, fanAboveLastOver (fanAboveFourSide true r) (fanAboveFourSide true r'), 0], 1)] = true := by decide +kernel

/-- Both ends before the last two gaps. -/
theorem fanAboveFour_fixed_low (H : RungsLadder G B (h + 2) c) (W : FanAboveFourWeights c w g (h + 2)) (hx : x ≤ h) (hy : y ≤ h) (hQ : ModesTour G B (c b x) (c b' y) Q) : fanAboveLastPrice (h + 2) c w b x b' y ≤ 1999 / 1000 * walkWeight w Q := by
  have S : FanAboveFourPlace ⟨2, false, 99, 99, 0, 0, false, 0⟩ h true b x b' y b x b' y := by
    refine ⟨by simp, fun v hv h' => ?_, fun _ _ _ _ => rfl, by simp, fun _ => by simp [fanAboveLastPass, show ¬ h < x by omega, show ¬ h < y by omega]⟩
    simp only [Bool.false_eq_true, false_or] at hv h'
    unfold fanAboveRungsEnds fanAboveFourEnds
    rw [ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (show ¬ v = 99 by omega)]
  have key := fanAboveFour_price (J := ⟨2, false, 99, 99, 0, 0, false, 0⟩) H W (by omega) (by omega) S (fanAboveFour_fixed_two.1 _ _) (fanAboveFour_box (by norm_num) (by simp) W) (C := fanAboveFourEv 2 (fanAboveFourLinks c true h 2 w) [2, 2, 2, 2, 0, 0, 1, 0]) (by simp) hQ
  refine le_trans (le_of_eq ?_) key
  unfold fanAboveLastPrice
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp [fanAboveFourEv, Finset.sum_range_succ, fanAboveFourLinks, fanAboveFourSide, fanAboveFourRest, fanAboveLastPrice, fanAboveLastPass, show ¬ h < x by omega, show ¬ h < y by omega, show ¬ h + 1 < x by omega, show ¬ h + 1 < y by omega]
  ring

/-- On different sides in the last two columns. -/
theorem fanAboveFour_fixed_top (H : RungsLadder G B (h + 2) c) (W : FanAboveFourWeights c w g (h + 2)) (e : Bool) (i j : Fin 2) (hQ : ModesTour G B (c (!e) (h + (i + 1))) (c e (h + (j + 1))) Q) : fanAboveLastPrice (h + 2) c w (!e) (h + (i + 1)) e (h + (j + 1)) ≤ 1999 / 1000 * walkWeight w Q := by
  have S := fanAboveFour_place_top (h := h) e (r := 2 * i + 3) (r' := 2 * j + 2) (k := 0) (k' := 0) (by omega) (by omega) 2
  rw [show fanAboveFourSide e (2 * i + 3) = !e by unfold fanAboveFourSide; rw [ite_eq_right (by omega)], show fanAboveFourSide e (2 * j + 2) = e by unfold fanAboveFourSide; rw [ite_eq_left (by omega)], show (2 * i.1 + 3) / 2 = i + 1 by omega, show (2 * j.1 + 2) / 2 = j + 1 by omega] at S
  have key := fanAboveFour_price (J := ⟨2, false, 2 * i + 3, 2 * j + 2, 0, 0, true, 1⟩) H W (by first | omega | (simp only; omega)) (by first | omega | (simp only; omega)) S (fanAboveFour_fixed_two.2 _ _ i j) (fanAboveFour_box (by norm_num) (by simp) W) (C := fanAboveFourEv 2 (fanAboveFourLinks c e h 2 w) [1, 1, 2 - j, 2 - i, 0, 0, 1, 0]) (by simp) hQ
  refine le_trans (le_of_eq ?_) key
  unfold fanAboveFourRest
  rw [ite_eq_right (by simp), fanAboveThree_price_around (e := e) (show h ≤ h + 2 + 1 by omega) (show h ≤ h + 2 + 1 by omega), ← fanAboveThree_price_around (c := c) (w := w) (e := e) (show h ≤ h + (i + 1) by omega) (show h ≤ h + (j + 1) by omega), sub_self, add_zero]
  have a0 := fanAboveThree_price_around (c := c) (w := w) (e := e) (show h ≤ h + (i + 1) by omega) (show h ≤ h + (j + 1) by omega)
  unfold fanAboveLastPrice at a0 ⊢
  have e1 : ∀ {r s A B C D z : ℝ}, r + s = z → r + (s + (A + B) + (C + D)) = z + (A + B) + (C + D) := fun h => by linarith
  rw [Finset.sum_range_succ, Finset.sum_range_succ, e1 a0]
  fin_cases i <;> fin_cases j <;> cases e <;> simp [fanAboveFourEv, Finset.sum_range_succ, fanAboveFourLinks, fanAboveFourSide, fanAboveLastPass] <;> ring

/-- One gap. -/
theorem fanAboveFour_fixed_short (H : RungsLadder G B 1 c) (W : FanAboveFourWeights c w g 1) (hx : x ≤ 1) (hy : y ≤ 1) (hne : (b, x) ≠ (b', y)) (hQ : ModesTour G B (c b x) (c b' y) Q) : fanAboveLastPrice 1 c w b x b' y ≤ 1999 / 1000 * walkWeight w Q := by
  have num : ∀ (a : Bool) (z : ℕ), z ≤ 1 → ∃ r : Fin 4, fanAboveFourSide true r = a ∧ r.1 / 2 = z := by
    intro a z hz
    interval_cases z <;> cases a
    exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩, ⟨3, rfl, rfl⟩, ⟨2, rfl, rfl⟩]
  obtain ⟨r, rfl, rfl⟩ := num b x hx
  obtain ⟨r', rfl, rfl⟩ := num b' y hy
  have ne : r ≠ r' := fun h => hne (by rw [h])
  have S := fanAboveFour_place_whole true r r' 0 0 1
  rw [Nat.zero_add, Nat.zero_add] at S
  have H' : RungsLadder G B (0 + 1) c := H
  have W' : FanAboveFourWeights c w g (0 + 1) := W
  have key := fanAboveFour_price (J := ⟨1, true, r, r', 0, 0, false, 0⟩) H' W' (by omega) (by omega) S (fanAboveFour_fixed_one _ r r' ne) (fanAboveFour_box (by norm_num) (by simp) W') (C := fanAboveFourEv 1 (fanAboveFourLinks c true 0 1 w) [fanAboveLastPass (fanAboveFourSide true r) (r / 2) (fanAboveFourSide true r') (r' / 2) true 0, fanAboveLastPass (fanAboveFourSide true r) (r / 2) (fanAboveFourSide true r') (r' / 2) false 0, 0, fanAboveLastOver (fanAboveFourSide true r) (fanAboveFourSide true r'), 0]) (by simp) hQ
  refine le_trans (le_of_eq ?_) key
  unfold fanAboveLastPrice
  simp [fanAboveFourEv, Finset.sum_range_succ, fanAboveFourLinks, fanAboveFourSide, fanAboveFourRest, fanAboveThreeAround]
  ring

end Fixed

/-! ## The trees -/

section Trees

/-- Trees: `s` before the last two gaps, `t = (e, K - 1)`. -/
def fanAboveFourTreeTwoLow : Bool → Bool → FanAboveFourTree
  | false, false => .go [1201353] (.done [124, 1235453] [([(0, 1)], []), ([(1, 1)], [])])
  | false, true => .go [153] (.split [0, 0, 0, 4, -2] 95 (.go [12013] (.done [124] [([(0, 1)], []), ([(0, 2)], [1])])) (.go [124] (.done [12310] [([(0, 1)], [1]), ([(0, 1)], [])])))
  | true, false => .go [1201353] (.done [124, 1235453] [([(0, 1)], []), ([(1, 1)], [])])
  | true, true => .go [153] (.split [0, 0, 0, 4, -2] 95 (.go [12013] (.done [124] [([(0, 1)], []), ([(0, 2)], [1])])) (.go [124] (.done [12310] [([(0, 1)], [1]), ([(0, 1)], [])])))

/-- Trees: the same backwards. -/
def fanAboveFourTreeTwoBack : Bool → Bool → FanAboveFourTree
  | false, false => .go [14] (.split [0, 0, 4, 0, -2] 95 (.go [13102] (.done [1135] [([(0, 1)], []), ([(0, 2)], [1])])) (.go [135] (.done [1102] [([(0, 1)], [1]), ([(0, 1)], [])])))
  | false, true => .go [131024] (.done [1135, 11324542] [([(0, 1)], []), ([(1, 1)], [])])
  | true, false => .go [14] (.split [0, 0, 0, 0, 4, 4] 110 (.cut 2 14 (.go [13102] (.done [1135] [([(0, 1)], [])])) (.go [135] (.done [1102] [([(0, 3)], [1])]))) (.go [13102] (.done [1135] [([(0, 1)], []), ([(0, 2)], [1])])))
  | true, true => .go [131024] (.done [1135, 11324542] [([(0, 1)], []), ([(1, 1)], [])])

/-- Trees: `s = (e, K - 1)`, `t = (e, K)`. -/
def fanAboveFourTreeTwoOut : Bool → Bool → FanAboveFourTree
  | false, false => .go [15310] (.done [1423, 14] [([(0, 1)], []), ([(1, 1)], [])])
  | false, true => .go [15310] (.done [1423, 14] [([(0, 1)], []), ([(1, 1)], [])])
  | true, false => .go [15310] (.done [1423, 14] [([(0, 1)], []), ([(1, 1)], [])])
  | true, true => .go [15310] (.done [1423, 14] [([(0, 1)], []), ([(1, 1)], [])])

/-- Trees: `s = (e, K)`, `t = (e, K - 1)`. -/
def fanAboveFourTreeTwoIn : Bool → Bool → FanAboveFourTree
  | false, false => .cut 5 29 (.go [10135] (.done [12] [([(0, 1)], [])])) (.go [132] (.done [120135] [([(0, 1)], [])]))
  | false, true => .cut 5 29 (.go [10135] (.done [12] [([(0, 1)], [])])) (.go [13102] (.done [1235] [([(0, 1)], [])]))
  | true, false => .cut 5 29 (.go [10135] (.done [12] [([(0, 1)], [])])) (.go [13102] (.done [1235] [([(0, 1)], [])]))
  | true, true => .cut 5 29 (.go [10135] (.done [12] [([(0, 1)], [])])) (.go [13102] (.done [1235] [([(0, 1)], [])]))

/-- Trees: two gaps in all, `s = (e, 0)`, `t = (e, 2)`. -/
def fanAboveFourTreeShortOut : Bool → Bool → FanAboveFourTree
  | false, false => .go [1531] (.go [12013, 123] (.done [14] [([(1, 1)], []), ([(0, 1)], [])]))
  | false, true => .go [1531] (.go [12013, 123] (.done [14] [([(1, 1)], []), ([(0, 1)], [])]))
  | true, false => .go [1531] (.go [12013, 123] (.done [14] [([(1, 1)], []), ([(0, 1)], [])]))
  | true, true => .go [1531] (.go [12013, 123] (.done [14] [([(1, 1)], []), ([(0, 1)], [])]))

/-- Trees: two gaps in all, `s = (!e, 0)`, `t = (e, 2)`. -/
def fanAboveFourTreeShortOver : Bool → Bool → FanAboveFourTree
  | false, false => .go [153] (.split [0, 0, 0, 0, 4, 4] 110 (.go [123] (.done [1420] [([(0, 1)], []), ([(0, 2)], [1])])) (.go [12013] (.done [14] [([(0, 1)], []), ([(0, 2)], [1])])))
  | false, true => .go [153] (.cut 4 11 (.go [123] (.done [1420, 14231013] [([(0, 1)], []), ([(0, 1), (1, 1)], [])])) (.go [12013] (.done [14] [([(0, 1)], [])])))
  | true, false => .go [153] (.cut 4 19 (.go [123] (.done [1420] [([(0, 1)], [])])) (.go [12013] (.done [14] [([(0, 1)], [])])))
  | true, true => .go [153] (.cut 4 19 (.go [123] (.done [1420] [([(0, 1)], [])])) (.go [12013] (.done [14] [([(0, 1)], [])])))

/-- Trees: two gaps in all, `s = (e, 2)`, `t = (e, 0)`. -/
def fanAboveFourTreeShortIn : Bool → Bool → FanAboveFourTree
  | false, false => .go [12] (.cut 4 19 (.go [11353] (.done [1023, 10] [([(1, 1)], [])])) (.go [1310] (.done [10135] [([(0, 1)], [])])))
  | false, true => .go [12] (.cut 4 19 (.go [11353] (.done [1023, 10] [([(1, 1)], [])])) (.go [1310] (.done [10135] [([(0, 1)], [])])))
  | true, false => .go [13102] (.done [10135, 10235] [([(1, 1)], []), ([(0, 1)], [])])
  | true, true => .go [13102] (.done [10135, 10235] [([(1, 1)], []), ([(0, 1)], [])])

/-- Trees: two gaps in all, `s = (e, 2)`, `t = (!e, 0)`. -/
def fanAboveFourTreeShortBack : Bool → Bool → FanAboveFourTree
  | false, false => .go [102] (.cut 4 11 (.go [132] (.done [1135] [([(0, 1)], [])])) (.go [131] (.done [1135] [([(0, 1)], [])])))
  | false, true => .go [102] (.cut 4 11 (.go [132] (.done [1135, 11324542] [([(0, 1)], []), ([(0, 1), (1, 1)], [])])) (.go [131] (.done [1135] [([(0, 1)], [])])))
  | true, false => .go [102] (.cut 4 19 (.go [132] (.done [1135] [([(0, 1)], [])])) (.go [131] (.done [1135] [([(0, 1)], [])])))
  | true, true => .go [102] (.cut 4 19 (.go [132] (.done [1135] [([(0, 1)], [])])) (.go [131] (.done [1135] [([(0, 1)], [])])))

/-- Trees: `s = (e, K - 2)`, `t = (e, K)`. -/
def fanAboveFourTreeThreeOut : Bool → Bool → Bool → FanAboveFourTree
  | false, false, false => .go [175310] (.go [14235, 145] (.done [16] [([(0, 1)], []), ([(1, 1)], [])]))
  | false, false, true => .cut 2 11 (.go [17531024] (.done [164235, 16] [([(0, 1)], []), ([(1, 1)], [])])) (.go [175310] (.go [14235, 145] (.done [16] [([(0, 1)], []), ([(1, 1)], [])])))
  | false, true, false => .cut 2 8 (.go [17531024] (.done [164235, 16] [([(0, 1)], []), ([(1, 1)], [])])) (.go [175310] (.go [14235, 145] (.done [16] [([(0, 1)], []), ([(1, 1)], [])])))
  | false, true, true => .cut 2 15 (.go [17531024] (.done [164235, 1645, 16] [([(1, 1)], []), ([(2, 1)], [])])) (.go [175310] (.go [14235, 145] (.done [16] [([(1, 1)], [])])))
  | true, false, false => .go [175310] (.go [14235, 145] (.done [16] [([(0, 1)], []), ([(1, 1)], [])]))
  | true, false, true => .go [10] (.cut 2 11 (.go [175310242] (.done [164235, 1645, 16] [([(0, 1)], []), ([(1, 1)], []), ([(2, 1)], [])])) (.go [17531] (.go [14235, 145] (.done [16] [([(0, 1)], []), ([(1, 1)], [])]))))
  | true, true, false => .go [10] (.cut 2 8 (.go [175310242] (.done [164235, 1645, 16] [([(0, 1)], []), ([(1, 1)], []), ([(2, 1)], [])])) (.go [17531] (.go [14235, 145] (.done [16] [([(0, 1)], []), ([(1, 1)], [])]))))
  | true, true, true => .cut 6 19 (.go [10] (.split [2, 0, 4] 55 (.go [175310242] (.done [164235, 1645, 16] [([(0, 1)], []), ([(1, 2)], [1]), ([(2, 2)], [1])])) (.go [17531] (.go [14235, 145] (.done [16] [([(0, 1)], []), ([(0, 1)], [1]), ([(1, 1)], [])]))))) (.go [10] (.cut 2 15 (.go [175310242] (.done [164235, 1645, 16] [([(1, 1)], []), ([(2, 1)], [])])) (.go [17531] (.go [14235, 145] (.done [16] [([(1, 1)], [])])))))

/-- Trees: `s = (!e, K - 2)`, `t = (e, K)`. -/
def fanAboveFourTreeThreeOver : Bool → Bool → Bool → FanAboveFourTree
  | false, false, false => .split [0, 0, 0, 4, 0, 0, -2] 42 (.go [15] (.split [0, 0, 0, 0, 0, -4, 0, 4] 32 (.go [17542013] (.done [1645, 16] [([(0, 2)], [0, 1]), ([(1, 1)], [])])) (.go [14201357] (.done [16, 1675] [([(0, 1)], []), ([(1, 4)], [2, 1])])))) (.go [1201] (.split [0, 0, -2, 4] 55 (.go [1753] (.go [14235, 145] (.done [16] [([(0, 1)], [1]), ([(1, 1)], []), ([(0, 1)], [1, 1]), ([(1, 4)], [2, 3])]))) (.go [14] (.go [1532, 15] (.go [17] (.done [164235, 1645, 16] [([(0, 2), (4, 1)], [2]), ([(4, 1)], []), ([(2, 1)], [])]))))))
  | false, false, true => .go [11] (.split [0, 0, 0, -4, 0, 0, 4] 16 (.go [120] (.split [0, 0, -4, 0, 0, 0, 4] (-14) (.go [1753] (.go [14235, 145] (.done [16] [([(0, 2)], [1]), ([(0, 1)], [0, 1]), ([(1, 3)], [1]), ([(1, 2)], [0, 1])]))) (.go [14] (.go [1532, 15] (.go [17] (.done [164235, 1645, 16] [([(0, 2)], [1]), ([(4, 1)], []), ([(2, 1), (5, 1)], [1, 1])])))))) (.cut 6 19 (.go [15320] (.split [0, 0, -4, 0, 0, 4] 160 (.go [17] (.split [0, 0, 0, -4, 0, 4] 211 (.go [14235, 145] (.done [16] [([(0, 1)], []), ([(1, 3)], [1]), ([(0, 2)], [0, 0, 1])])) (.go [16] (.done [164] [([(0, 1)], [0, 0, 1]), ([(0, 3)], [0, 1, 2])])))) (.go [1423, 14] (.split [0, 0, 0, 0, 4, -2] (-39) (.go [16] (.done [16423575324, 1645754, 167] [([(0, 3)], [0, 1, 1]), ([(3, 1), (4, 1)], [0, 1, 1]), ([(2, 2)], [0, 1, 1]), ([(2, 1)], [])])) (.go [17532, 175] (.done [164235, 1645, 16] [([(0, 2)], [0, 1]), ([(10, 1)], [0, 1]), ([(2, 1)], []), ([(2, 1)], [0, 1, 1]), ([(11, 1)], []), ([(2, 2)], [0, 0, 1])])))))) (.go [153] (.split [0, 0, 0, -4, 0, 0, 0, 4] 4 (.go [17542013] (.done [1645, 16] [([(0, 1)], [0, 1]), ([(0, 1)], []), ([(1, 1)], []), ([(1, 2)], [1, 1]), ([(1, 2)], [0, 1])])) (.go [14201357] (.done [16] [([(0, 1)], []), ([(0, 2)], [0, 1])]))))))
  | false, true, false => .cut 3 21 (.go [142013575] (.done [16] [([(0, 1)], [])])) (.go [11] (.split [0, 4, 0, 4] 106 (.go [153] (.cut 7 21 (.go [17542013] (.done [1645, 16] [([(0, 3)], [1]), ([(1, 2)], [1])])) (.go [14201357] (.done [16] [([(0, 2)], [1])])))) (.go [1420] (.go [1532, 15] (.go [17] (.done [164235, 1645, 16] [([(0, 2), (4, 2)], [1]), ([(4, 1)], []), ([(2, 1)], [])]))))))
  | false, true, true => .go [15] (.split [0, 0, 0, -4, 0, 0, 0, 4] 24 (.go [142013] (.cut 4 3 (.go [16] (.done [1645754, 167] [([(0, 2)], [1]), ([(0, 1)], []), ([(1, 1)], [])])) (.go [175] (.done [1645, 16] [([(0, 2)], [1]), ([(0, 1)], []), ([(1, 1)], []), ([(1, 3)], [1])])))) (.go [14201357] (.done [16] [([(0, 1)], []), ([(0, 2)], [1])])))
  | true, false, false => .split [0, 0, 0, 4, 0, 0, -2] 42 (.go [15] (.split [0, 0, 0, 0, 0, -4, 0, 4] 32 (.go [17542013] (.done [1645, 16] [([(0, 2)], [0, 1]), ([(1, 1)], [])])) (.go [14201357] (.done [16, 1675] [([(0, 1)], []), ([(1, 4)], [2, 1])])))) (.go [1201] (.split [0, 0, -2, 4] 55 (.go [1753] (.go [14235, 145] (.done [16] [([(0, 1)], [1]), ([(1, 1)], []), ([(0, 1)], [1, 1]), ([(1, 4)], [2, 3])]))) (.go [14] (.go [1532, 15] (.go [17] (.done [164235, 1645, 16] [([(0, 2), (4, 1)], [2]), ([(4, 1)], []), ([(2, 1)], [])]))))))
  | true, false, true => .go [15] (.split [0, 0, 0, -4, 0, 0, 0, 4] 6 (.go [142013] (.cut 4 6 (.go [16] (.done [1645754, 167] [([(0, 2)], [1]), ([(0, 1)], []), ([(1, 1)], [])])) (.go [175] (.done [1645, 16] [([(0, 1)], [1]), ([(0, 1)], []), ([(1, 1)], [])])))) (.go [14201357] (.done [16] [([(0, 1)], []), ([(0, 2)], [1])])))
  | true, true, false => .split [0, 2, 0, 4] 107 (.go [15] (.split [0, 0, 0, 0, 0, -4, 0, 4] 58 (.go [142013] (.go [17532, 175] (.done [1645, 16] [([(2, 2)], [0, 1]), ([(2, 2)], [1, 1]), ([(3, 3)], [0, 1]), ([(3, 2)], [1]), ([(1, 1)], [])]))) (.go [14201357] (.done [16, 1675] [([(0, 1)], []), ([(1, 4)], [2, 1])])))) (.go [1201] (.split [0, 0, -4, 4] 46 (.go [153] (.split [0, 4, 0, 0, 0, 0, 0, 4] 136 (.cut 5 4 (.go [1457] (.done [16, 1675] [([(0, 2)], [2, 1, 1]), ([(0, 1)], []), ([(0, 2)], [2, 2, 1]), ([(1, 4)], [1, 2])])) (.go [1754] (.done [1645, 16] [([(0, 4)], [5, 2, 3]), ([(0, 3)], [1, 0, 1]), ([(0, 2)], [2, 2, 1]), ([(0, 2)], [0, 1]), ([(1, 2)], [2, 2, 1]), ([(1, 1)], [0, 0, 1]), ([(1, 3)], [1, 1])]))) (.go [17] (.go [14235, 145] (.done [16] [([(0, 2)], [1]), ([(1, 1)], []), ([(1, 3)], [4, 3]), ([(1, 4)], [1, 2, 1])]))))) (.go [14] (.go [1532, 15] (.go [17] (.done [164235, 1645, 16] [([(0, 4), (4, 2)], [3, 1]), ([(4, 1)], []), ([(2, 1)], [])]))))))
  | true, true, true => .go [15] (.split [0, 0, 0, -4, 0, 0, 0, 4] 24 (.go [142013] (.cut 4 3 (.go [16] (.done [1645754, 167] [([(0, 2)], [1]), ([(0, 1)], []), ([(1, 1)], [])])) (.go [175] (.done [1645, 16] [([(0, 2)], [1]), ([(0, 1)], []), ([(1, 1)], []), ([(1, 3)], [1])])))) (.go [14201357] (.done [16] [([(0, 1)], []), ([(0, 2)], [1])])))

/-- Trees: `s = (e, K)`, `t = (e, K - 2)`. -/
def fanAboveFourTreeThreeIn : Bool → Bool → Bool → FanAboveFourTree
  | false, false, false => .go [14] (.cut 7 21 (.go [1013575] (.done [12] [([(0, 1)], [])])) (.go [153102] (.done [12357, 12457] [([(0, 1)], []), ([(1, 1)], [])])))
  | false, false, true => .go [1531024] (.done [12357, 12457, 12467] [([(0, 1)], []), ([(1, 1)], []), ([(2, 1)], [])])
  | false, true, false => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] 12 (.go [1201357] (.done [124] [([(0, 2)], [1]), ([(0, 1)], [])])) (.go [14] (.cut 7 21 (.go [1013575] (.done [12] [([(0, 1)], []), ([(0, 2)], [1])])) (.go [153102] (.done [12357] [([(0, 1)], []), ([(0, 3)], [1])]))))
  | false, true, true => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] 44 (.go [1201357] (.done [124] [([(0, 2)], [1]), ([(0, 1)], [])])) (.go [1531024] (.done [12357, 12467] [([(0, 1)], []), ([(0, 2), (1, 1)], [1]), ([(1, 1)], [])]))
  | true, false, false => .go [14] (.cut 7 21 (.go [1013575] (.done [12] [([(0, 1)], [])])) (.go [153102] (.done [12357, 12457] [([(0, 1)], []), ([(1, 1)], [])])))
  | true, false, true => .go [1531024] (.done [12357, 12457, 12467] [([(0, 1)], []), ([(1, 1)], []), ([(2, 1)], [])])
  | true, true, false => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] 12 (.go [1201357] (.done [124] [([(0, 2)], [1]), ([(0, 1)], [])])) (.go [14] (.cut 7 21 (.go [1013575] (.done [12] [([(0, 1)], []), ([(0, 2)], [1])])) (.go [153102] (.done [12357] [([(0, 1)], []), ([(0, 3)], [1])]))))
  | true, true, true => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] 44 (.go [1201357] (.done [124] [([(0, 2)], [1]), ([(0, 1)], [])])) (.go [1531024] (.done [12357, 12467] [([(0, 1)], []), ([(0, 2), (1, 1)], [1]), ([(1, 1)], [])]))

/-- Trees: `s = (e, K)`, `t = (!e, K - 2)`. -/
def fanAboveFourTreeThreeBack : Bool → Bool → Bool → FanAboveFourTree
  | false, false, false => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] (-94) (.go [1102457] (.done [13] [([(0, 2)], [1])])) (.go [14] (.split [0, 0, 0, 0, -1, 0, 0, 4] 32 (.go [11024575] (.done [13] [([(0, 1)], [0, 1]), ([(0, 3)], [1, 2])])) (.go [153102] (.done [1357] [([(0, 1)], []), ([(0, 2)], [0, 1])]))))
  | false, false, true => .cut 4 54 (.go [14] (.split [0, 0, 0, 0, -2, 0, 0, 4] (-20) (.go [11024575] (.done [13] [([(0, 1)], [1])])) (.go [153102] (.done [1357] [([(0, 1)], []), ([(0, 2)], [1])])))) (.go [1201357] (.done [1324] [([(0, 1)], [])]))
  | false, true, false => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] (-24) (.go [1201357] (.done [1324] [([(0, 2)], [1]), ([(0, 1)], [])])) (.go [1531024] (.done [1357] [([(0, 1)], []), ([(0, 4)], [1])]))
  | false, true, true => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] (-4) (.go [1201357] (.done [1324] [([(0, 2)], [1]), ([(0, 1)], [])])) (.go [1531024] (.done [1357] [([(0, 1)], []), ([(0, 4)], [1])]))
  | true, false, false => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] (-94) (.go [1102457] (.done [13] [([(0, 2)], [1])])) (.cut 8 58 (.go [14] (.split [0, 0, 0, 0, -1, 0, 0, 4] 32 (.go [11024575] (.done [13] [([(0, 1)], [0, 1]), ([(0, 3)], [1, 2])])) (.go [153102] (.done [1357] [([(0, 1)], []), ([(0, 2)], [0, 1])])))) (.go [1531024] (.done [1357] [([(0, 1)], [])])))
  | true, false, true => .cut 4 54 (.go [14] (.split [0, 0, 0, 0, 0, 0, 0, 4, 4] 214 (.go [175] (.go [1245, 1246] (.go [110] (.done [13] [([(1, 2)], [1]), ([(0, 1)], [1])])))) (.go [153102] (.done [1357] [([(0, 1)], []), ([(0, 2)], [1])])))) (.go [1201357] (.done [1324] [([(0, 1)], [])]))
  | true, true, false => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] (-24) (.go [1201357] (.done [1324] [([(0, 2)], [1]), ([(0, 1)], [])])) (.go [1531024] (.done [1357] [([(0, 1)], []), ([(0, 4)], [1])]))
  | true, true, true => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] (-4) (.go [1201357] (.done [1324] [([(0, 2)], [1]), ([(0, 1)], [])])) (.go [1531024] (.done [1357] [([(0, 1)], []), ([(0, 4)], [1])]))

/-- Trees: `s = (e, K)`, `t` before the last three gaps. -/
def fanAboveFourTreeThreeHome : Bool → Bool → Bool → FanAboveFourTree
  | false, false, false => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] (-24) (.go [1201357] (.done [11324, 11354] [([(0, 2)], [1]), ([(1, 2)], [1]), ([(0, 1)], [])])) (.go [14] (.split [0, 0, 0, 0, -2, 0, 0, 4] 1 (.go [175] (.cut 3 15 (.go [135] (.go [1245, 12] (.done [110] [([(1, 2)], [0, 1]), ([(0, 2)], [1, 1]), ([(1, 3)], [1])]))) (.go [110245] (.done [113] [([(0, 1)], [0, 1]), ([(0, 1)], []), ([(0, 2)], [1, 1])])))) (.go [153102] (.done [11357] [([(0, 1)], []), ([(0, 2)], [0, 1])]))))
  | false, false, true => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] (-4) (.go [1201357] (.done [11324] [([(0, 2)], [1]), ([(0, 1)], [])])) (.go [1531024] (.done [11357, 113546764] [([(0, 1)], []), ([(0, 4)], [1]), ([(0, 1), (1, 1)], [])]))
  | false, true, false => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] (-10) (.go [1201357] (.done [11324, 11354] [([(0, 2)], [1]), ([(1, 2)], [1]), ([(0, 1)], [])])) (.go [124] (.split [0, 0, 1, 0, 0, 0, 0, 4] 73 (.go [1754] (.split [0, 0, 0, 2, 0, 0, 4] 70 (.go [135] (.done [1102] [([(0, 2)], [0, 1, 1]), ([(0, 3)], [0, 1]), ([(0, 2)], [0, 4, 1]), ([(0, 3)], [0, 0, 1]), ([(0, 1)], [0, 2]), ([(0, 4)], [1, 1, 1]), ([(0, 4)], [1, 1])])) (.go [110245] (.done [113] [([(0, 1)], [0, 1]), ([(0, 2)], [0, 2, 1]), ([(0, 1)], [0, 3]), ([(0, 1)], []), ([(0, 2)], [0, 6, 1]), ([(0, 4)], [1, 2]), ([(0, 4)], [1, 2, 2])])))) (.go [1310] (.go [15, 1542] (.done [11357, 1132457] [([(0, 1)], []), ([(0, 3)], [1]), ([(0, 4)], [1, 2]), ([(0, 8), (3, 4)], [3, 4])])))))
  | false, true, true => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] 44 (.go [1201357] (.done [11324] [([(0, 2)], [1]), ([(0, 1)], [])])) (.go [131024] (.go [15, 1542] (.done [11357, 1132457, 113546764] [([(0, 1)], []), ([(0, 3)], [1]), ([(0, 2), (4, 1)], [1]), ([(0, 1), (2, 1)], [])])))
  | true, false, false => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] (-38) (.go [12357] (.done [113545310, 11024] [([(1, 2)], [1]), ([(0, 1), (1, 1)], [1]), ([(1, 1)], [])])) (.go [124] (.split [-4, 0, 0, 0, 0, 0, 4] 8 (.go [153] (.done [1102357, 1102457] [([(0, 2)], [0, 1]), ([(0, 1)], []), ([(1, 3)], [1, 1]), ([(1, 4)], [1])])) (.go [10] (.split [1, 0, 0, 0, 0, 0, 4] 33 (.go [1532] (.done [1102357, 1102457] [([(0, 1)], [0, 0, 3]), ([(0, 2)], [0, 0, 1]), ([(1, 3)], [1, 0, 9]), ([(1, 3)], [1])])) (.go [1531] (.done [11357] [([(0, 1)], []), ([(0, 2)], [0, 0, 1]), ([(0, 4)], [1]), ([(0, 4)], [1, 1])]))))))
  | true, false, true => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] (-52) (.go [12357] (.done [11024] [([(0, 2)], [1]), ([(0, 1)], [])])) (.cut 8 58 (.cut 4 18 (.go [1531024] (.done [11357, 113546764] [([(0, 1)], []), ([(0, 1), (1, 1)], [])])) (.go [1357] (.split [0, 0, 0, 0, 0, 0, -4, 4] 54 (.go [1245] (.done [110] [([(0, 4)], [0, 1]), ([(0, 1)], [])])) (.go [12] (.done [113545310, 11024] [([(1, 1)], []), ([(0, 1), (1, 2)], [0, 1])]))))) (.go [1531024] (.done [11357] [([(0, 1)], [])])))
  | true, true, false => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] 12 (.go [1357] (.split [0, -4, 0, 0, 0, 0, 4] (-6) (.go [12] (.done [11024] [([(0, 2)], [1, 1]), ([(0, 2)], [1]), ([(0, 1)], [])])) (.go [1201] (.done [11324, 11354] [([(0, 2)], [1]), ([(1, 2)], [1]), ([(1, 2)], [1, 1]), ([(0, 1)], [])])))) (.go [1024] (.split [1, 0, 0, 0, 0, 0, 4] 33 (.go [1532] (.done [1102357, 1102457] [([(0, 1)], [0, 3]), ([(0, 2)], [0, 1]), ([(0, 2)], [1, 2]), ([(1, 2)], [1, 6])])) (.go [131] (.go [15, 1542] (.done [11357, 1132457] [([(0, 1)], []), ([(0, 2)], [0, 1]), ([(0, 3)], [1]), ([(0, 2), (3, 2)], [1])])))))
  | true, true, true => .split [0, 0, 0, 0, -4, 0, 0, 0, 4] 44 (.go [12357] (.done [11024] [([(0, 2)], [1]), ([(0, 1)], [])])) (.go [131024] (.go [15, 1542] (.done [11357, 1132457, 113546764] [([(0, 1)], []), ([(0, 2)], [1]), ([(0, 2), (4, 1)], [1]), ([(0, 1), (2, 1)], [])])))

/-- Trees: `s` before the last three gaps, `t = (e, K)`, if three gaps are enough. -/
def fanAboveFourTreeThreeLow : Bool → Bool → Bool → FanAboveFourTree
  | false, false, false => .go [13] (.split [0, 0, 0, 4, 0, 0, -1] 61 (.go [15] (.cut 5 46 (.split [0, 0, 0, 0, 0, -4, 0, 4] 34 (.cut 6 19 (.go [14201357] (.done [16] [([(0, 1)], []), ([(0, 2)], [1])])) (.go [17542013] (.done [1645, 16] [([(0, 2)], [0, 1]), ([(1, 2)], [0, 1]), ([(1, 2)], [1]), ([(1, 1)], [])]))) (.go [14201357] (.done [16, 1675] [([(0, 1)], []), ([(1, 4)], [2, 1])]))) (.go [12013] (.split [0, 0, 4, 0, 0, 0, 0, 4] 346 (.go [14] (.split [0, 0, 0, 0, 4, 0, 2] 89 (.go [16] (.done [16423575324, 1645754, 167] [([(0, 1)], [0, 0, 1]), ([(1, 2)], [0, 0, 1]), ([(2, 1)], [])])) (.go [17532, 175] (.done [1645, 16] [([(1, 1)], []), ([(3, 1)], [])])))) (.go [16753] (.done [164] [([(0, 1)], [0, 1])])))))) (.split [0, 2, 0, 4] 97 (.cut 6 17 (.go [1201] (.split [2, 0, 4] 79 (.go [14] (.go [1532, 15] (.go [17] (.done [164235, 1645, 16] [([(0, 4)], [2, 0, 1]), ([(4, 2)], [1, 0, 1]), ([(2, 1)], [])])))) (.go [1753] (.go [14235, 145] (.done [16] [([(0, 2)], [1]), ([(1, 1)], []), ([(0, 1)], [0, 0, 1]), ([(1, 4)], [0, 1, 2])]))))) (.go [15] (.split [0, 0, 0, 0, 0, -4, 0, 4] 39 (.go [17542013] (.done [1645, 16] [([(0, 2)], [0, 0, 1]), ([(1, 3)], [0, 0, 1]), ([(1, 2)], [0, 1]), ([(1, 1)], [])])) (.go [14201357] (.done [16, 1675] [([(0, 1)], []), ([(1, 4)], [0, 2, 1])]))))) (.go [1201] (.cut 2 19 (.go [14] (.go [1532, 15] (.go [17] (.done [164235, 1645, 16] [([(4, 1)], [0, 1]), ([(0, 2)], [1]), ([(4, 2)], [1]), ([(2, 1), (5, 1)], [1])])))) (.go [153] (.split [0, 0, 0, 0, 0, -4, 0, 4] 40 (.go [1423, 14] (.go [17532, 175] (.done [164235, 1645, 16] [([(10, 3), (11, 3)], [0, 4, 4]), ([(0, 1), (10, 1)], [1, 0, 1]), ([(10, 4)], [1, 0, 2]), ([(11, 3)], [1, 0, 1]), ([(11, 1)], []), ([(11, 1)], [0, 1])]))) (.go [1457] (.done [16, 1675] [([(0, 1)], [0, 1]), ([(0, 3)], [1]), ([(0, 4), (1, 4)], [0, 0, 1])]))))))))
  | false, false, true => .go [13] (.split [0, 0, 0, -4, 0, 0, 4] (-26) (.go [1201] (.split [0, 0, 4, 0, 0, 0, -2] 33 (.go [14] (.go [1532, 15] (.go [17] (.done [164235, 1645, 16] [([(0, 2)], [1]), ([(4, 2)], [1, 1]), ([(2, 1), (5, 1)], [1, 1]), ([(2, 2)], [0, 1])])))) (.go [153] (.split [0, 0, 0, -4, 0, 0, 0, 4] 8 (.go [14] (.cut 4 5 (.go [16] (.done [1645754, 167] [([(0, 3)], [0, 1, 2]), ([(0, 4)], [1, 0, 1]), ([(0, 4)], [0, 0, 1]), ([(0, 2)], [0, 1]), ([(1, 4)], [1, 0, 1]), ([(1, 3)], [0, 0, 1]), ([(1, 2)], [0, 1])])) (.go [175] (.done [1645, 16] [([(0, 1)], [0, 0, 1]), ([(0, 3)], [0, 0, 1]), ([(0, 1)], []), ([(1, 2)], [0, 0, 1]), ([(1, 1)], [])])))) (.go [17] (.go [14235, 145] (.done [16] [([(0, 2)], [1]), ([(1, 3)], [1]), ([(0, 2)], [0, 1]), ([(0, 1)], []), ([(1, 4)], [0, 2, 1])]))))))) (.go [15] (.split [0, 0, 0, -4, 0, 0, 0, 4] 6 (.go [1013] (.cut 6 24 (.go [12] (.split [-16, 5, 16, -16, 0, -16, -16, 2] (-326) (.go [14] (.cut 4 1 (.go [16] (.done [1645754, 167] [([(0, 2)], [0, 1]), ([(0, 1)], []), ([(0, 16)], [4, 0, 1]), ([(1, 1)], []), ([(0, 1), (1, 15)], [4, 0, 1])])) (.split [0, 0, 0, 0, 4, 0, 0, -1] (-16) (.go [16] (.done [1645754, 167] [([(0, 2)], [0, 1, 0, 1]), ([(0, 16)], [0, 1, 0, 4]), ([(0, 384)], [102, 13, 22, 96]), ([(0, 1)], [0, 0, 0, 2]), ([(1, 2)], [0, 0, 0, 1]), ([(1, 1)], []), ([(1, 16)], [4, 0, 1, 2])])) (.go [175] (.done [1645, 16] [([(0, 2)], [0, 1]), ([(0, 1)], []), ([(0, 16)], [4, 0, 1]), ([(1, 1)], []), ([(1, 1)], [0, 0, 0, 1]), ([(1, 3)], [1, 1]), ([(1, 16)], [4, 0, 1, 14])]))))) (.go [145753] (.done [16] [([(0, 6)], [1, 6, 1]), ([(0, 4)], [0, 3, 1]), ([(0, 24)], [4, 7, 2]), ([(0, 48)], [18, 13, 2]), ([(0, 8)], [2, 0, 1])])))) (.go [142] (.cut 4 3 (.go [16] (.done [1645754, 167] [([(0, 1)], [0, 1]), ([(0, 1)], []), ([(1, 1)], [])])) (.go [175] (.done [1645, 16] [([(0, 1)], [0, 1]), ([(0, 1)], []), ([(1, 1)], []), ([(1, 4)], [0, 1])])))))) (.cut 5 49 (.go [14201357] (.done [16] [([(0, 1)], []), ([(0, 2)], [0, 1])])) (.go [142013] (.cut 4 5 (.go [16] (.done [16423575324, 1645754, 167] [([(0, 1), (1, 1)], []), ([(1, 1)], []), ([(2, 1)], [])])) (.go [17532, 175] (.done [164235, 1645, 16] [([(5, 1)], []), ([(2, 4)], [1]), ([(2, 1)], [])]))))))))
  | false, true, true => .go [12] (.cut 2 8 (.go [17531024] (.done [164235, 1645, 16] [([(0, 1)], []), ([(1, 1)], []), ([(2, 1)], [])])) (.go [15310] (.split [0, 0, 0, -4, 0, 0, 0, 4] 24 (.go [14] (.cut 4 6 (.go [16] (.done [1645754, 167] [([(0, 4)], [3]), ([(0, 3)], [1]), ([(0, 1)], []), ([(1, 3)], [1]), ([(1, 1)], [])])) (.go [175] (.done [1645, 16] [([(0, 3)], [2]), ([(0, 2)], [1]), ([(0, 1)], []), ([(1, 2)], [1]), ([(1, 1)], [])])))) (.go [17] (.split [0, 0, 0, 0, 0, 4, 1] 255 (.go [14235, 145] (.done [16] [([(0, 1)], []), ([(1, 4)], [1]), ([(0, 2)], [0, 1])])) (.cut 7 21 (.go [145] (.done [16] [([(0, 1)], []), ([(0, 2)], [1])])) (.go [16] (.done [164] [([(0, 1)], [0, 1]), ([(0, 4)], [1, 1]), ([(0, 2)], [1, 4])]))))))))
  | true, false, true => .go [13] (.split [0, 0, 0, 4, 0, 0, -1] 61 (.go [15] (.cut 5 46 (.go [14201357] (.done [16] [([(0, 1)], []), ([(0, 2)], [1])])) (.go [12013] (.split [0, 0, 4, 0, 0, 0, 0, 4] 346 (.go [14] (.split [0, 0, 0, 0, 4, 0, 2] 89 (.go [16] (.done [16423575324, 1645754, 167] [([(0, 6), (1, 2)], [0, 1, 2]), ([(1, 2)], [0, 0, 1]), ([(2, 1)], [])])) (.go [17532, 175] (.done [164235, 1645, 16] [([(0, 1)], []), ([(4, 1)], []), ([(5, 1)], []), ([(5, 1)], [0, 0, 1]), ([(2, 1)], [])])))) (.go [16753] (.done [164] [([(0, 4)], [1, 4])])))))) (.go [1201] (.split [0, 0, -4, 0, 0, 0, 4] (-36) (.go [1753] (.split [0, 0, 4, 0, 0, 0, 0, 2] 206 (.go [14235, 145] (.done [16] [([(0, 1)], [0, 1]), ([(0, 4), (1, 8)], [2, 3, 4]), ([(0, 5), (1, 3)], [1, 0, 1]), ([(1, 2)], [0, 1]), ([(0, 2)], [1, 1]), ([(1, 3)], [1])])) (.go [16] (.done [164] [([(0, 4)], [3, 0, 2]), ([(0, 4)], [1, 1, 4]), ([(0, 3)], [1, 0, 3])])))) (.go [14] (.cut 4 6 (.go [16] (.cut 8 58 (.go [17] (.done [164235, 1675, 1645] [([(0, 1)], [1]), ([(2, 4)], [2, 1]), ([(1, 6)], [3, 1]), ([(0, 8), (1, 4)], [4, 5])])) (.go [15324, 154] (.done [1642357, 16457, 167] [([(0, 1), (4, 1)], [2]), ([(0, 2)], [1]), ([(4, 2)], [1]), ([(5, 2)], [1])])))) (.go [1532, 15] (.go [17] (.done [164235, 1645, 16] [([(0, 1), (4, 1)], [2]), ([(4, 2)], [1]), ([(5, 2)], [1]), ([(2, 1), (5, 1)], [1, 1])]))))))))
  | true, true, true => .go [12] (.cut 2 15 (.go [17531024] (.done [164235, 1645, 16] [([(0, 1)], []), ([(1, 1)], []), ([(2, 1)], [])])) (.go [175310] (.go [14235, 145] (.done [16] [([(0, 1)], []), ([(1, 1)], [])]))))
  | _, _, _ => .done [] []

/-- Trees: three gaps in all, `s = (e, 0)`, `t = (e, 3)`, the other patterns. -/
def fanAboveFourTreeWholeOut : Bool → Bool → Bool → FanAboveFourTree
  | false, true, false => .go [131] (.split [0, 0, 0, 4, 0, 0, -1] 56 (.cut 6 13 (.go [1201] (.split [0, 0, 4, 0, 0, 0, 4] 87 (.go [14] (.go [1532, 15] (.go [17] (.done [164235, 1645, 16] [([(0, 4)], [0, 1]), ([(4, 1)], []), ([(4, 3)], [0, 1]), ([(2, 1)], [])])))) (.go [1753] (.go [14235, 145] (.done [16] [([(0, 1)], []), ([(1, 1)], []), ([(0, 3)], [0, 2]), ([(1, 2)], [1, 1])]))))) (.go [15] (.split [0, 0, 0, 0, 0, -4, 0, 4] 32 (.go [17542013] (.done [1645, 16] [([(0, 2)], [0, 1]), ([(1, 3)], [0, 1]), ([(1, 2)], [1])])) (.go [14201357] (.done [16, 1675] [([(0, 1)], []), ([(1, 4)], [2, 1])]))))) (.split [0, 0, 0, 4, 0, 0, -2] 39 (.go [15] (.split [0, 0, 0, 4, 0, 4, 0, -2] 73 (.go [14201357] (.done [16, 1675] [([(0, 1)], []), ([(0, 1)], [2, 2]), ([(1, 4)], [0, 1, 1])])) (.go [142013] (.go [17532, 175] (.done [164235, 1645, 16] [([(0, 2), (4, 2)], [0, 1, 2]), ([(4, 2)], [0, 1, 1]), ([(2, 2), (5, 2)], [0, 2, 1]), ([(5, 2)], [0, 1])]))))) (.go [1201] (.split [0, 0, -4, 4] 26 (.go [1753] (.go [14235, 145] (.done [16] [([(0, 1), (1, 1)], [0, 2, 1]), ([(1, 1)], []), ([(0, 3), (1, 1)], [0, 3, 3]), ([(0, 3)], [2, 0, 2]), ([(1, 4)], [0, 1, 2])]))) (.go [14] (.go [1532, 15] (.go [17] (.done [164235, 1645, 16] [([(0, 10), (4, 6)], [0, 10, 1]), ([(0, 2)], [0, 0, 1]), ([(4, 2)], [0, 0, 1]), ([(2, 1)], [])]))))))))
  | true, false, false => .go [153102] (.split [0, 0, 0, -4, 0, 0, 0, 4] (-36) (.go [1754] (.done [1645, 16] [([(0, 1)], [1]), ([(0, 1)], []), ([(1, 1)], [])])) (.go [17] (.go [14235, 145] (.done [16] [([(0, 1)], []), ([(1, 4)], [1])]))))
  | true, true, false => .go [12] (.cut 2 8 (.go [17531024] (.done [164235, 1645, 16] [([(0, 1)], []), ([(1, 1)], []), ([(2, 1)], [])])) (.go [15310] (.split [0, 0, 0, -4, 0, 0, 0, 4] (-20) (.go [1754] (.done [1645, 16] [([(0, 1)], [1]), ([(0, 1)], []), ([(1, 1)], [1]), ([(1, 1)], [])])) (.go [17] (.go [14235, 145] (.done [16] [([(0, 1)], []), ([(1, 4)], [1])]))))))
  | _, _, _ => .done [] []

/-- Trees: three gaps in all, `s = (!e, 0)`, `t = (e, 3)`, the other patterns. -/
def fanAboveFourTreeWholeOver : Bool → Bool → Bool → FanAboveFourTree
  | false, true, false => .go [13] (.split [0, 0, 0, 4, 0, 0, -1] 56 (.cut 6 13 (.go [1201] (.split [0, 0, 4, 0, 0, 0, 4] 87 (.go [14] (.go [1532, 15] (.go [17] (.done [164235, 1645, 16] [([(0, 4)], [0, 1]), ([(4, 3)], [0, 1]), ([(2, 1)], [])])))) (.go [1753] (.go [14235, 145] (.done [16] [([(0, 1)], []), ([(1, 1)], []), ([(0, 3)], [0, 2]), ([(1, 2)], [1, 1])]))))) (.go [15] (.split [0, 0, 0, 0, 0, -4, 0, 4] 32 (.go [17542013] (.done [1645, 16] [([(0, 2)], [0, 1]), ([(1, 3)], [0, 1]), ([(1, 2)], [1])])) (.go [14201357] (.done [16, 1675] [([(0, 1)], []), ([(1, 4)], [2, 1])]))))) (.split [0, 0, 0, 4, 0, 0, -2] 39 (.go [15] (.split [0, 0, 0, 4, 0, 4, 0, -2] 73 (.go [14201357] (.done [16, 1675] [([(0, 1)], [2, 2]), ([(1, 4)], [0, 1, 1])])) (.go [142013] (.go [17532, 175] (.done [164235, 1645, 16] [([(0, 2), (4, 2)], [0, 1, 2]), ([(4, 2)], [0, 1, 1]), ([(4, 2)], [0, 2, 1]), ([(2, 2), (5, 2)], [0, 2, 1]), ([(5, 2)], [0, 1]), ([(2, 1)], [])]))))) (.go [1201] (.split [0, 0, -4, 4] 26 (.go [1753] (.go [14235, 145] (.done [16] [([(0, 1), (1, 1)], [0, 2, 1]), ([(1, 1)], []), ([(0, 3)], [2, 0, 2]), ([(1, 4)], [0, 1, 2])]))) (.go [14] (.go [1532, 15] (.go [17] (.done [164235, 1645, 16] [([(0, 10), (4, 6)], [0, 10, 1]), ([(4, 2)], [0, 0, 1]), ([(2, 1)], [])]))))))))
  | true, false, false => .go [1531020] (.split [0, 0, 0, -4, 0, 0, 0, 4] (-36) (.go [1754] (.done [1645, 16] [([(0, 1)], [1]), ([(0, 1)], []), ([(1, 2)], [1]), ([(1, 1)], [])])) (.go [17] (.go [14235, 145] (.done [16] [([(0, 1)], []), ([(1, 1)], []), ([(1, 4)], [1])]))))
  | true, true, false => .go [120] (.cut 2 8 (.go [17531024] (.done [164235, 1645, 16] [([(0, 1)], []), ([(1, 1)], []), ([(2, 1)], [])])) (.go [15310] (.split [0, 0, 0, -4, 0, 0, 0, 4] (-20) (.go [1754] (.done [1645, 16] [([(0, 1)], [1]), ([(0, 2)], [1]), ([(0, 1)], []), ([(1, 1)], [1]), ([(1, 1)], [])])) (.go [17] (.go [14235, 145] (.done [16] [([(0, 1)], []), ([(1, 4)], [1])]))))))
  | _, _, _ => .done [] []

/-- Trees: `s` before the last four gaps, `t = (e, K)`, the other patterns of the last three. -/
def fanAboveFourTreeFourLow : Bool → Bool → Bool → Bool → FanAboveFourTree
  | false, false, true, false => .go [153] (.split [0, 0, 0, 0, 0, 4, 0, 0, 0, -2] 44 (.cut 9 27 (.go [142013] (.split [0, 0, 0, -1, 4] 45 (.go [16] (.go [175324, 1754, 17] (.go [19] (.done [18642357, 186457, 1867, 18] [([(0, 1), (5, 2)], [0, 1]), ([(5, 4)], [0, 1]), ([(10, 1)], []), ([(10, 3)], [0, 1]), ([(7, 1)], [])])))) (.go [17532, 175] (.go [19] (.go [1642357, 16457, 167] (.done [18] [([(4, 1)], []), ([(5, 1)], []), ([(0, 1), (4, 2)], [0, 2]), ([(4, 4)], [0, 3]), ([(5, 3)], [1, 1])])))))) (.go [17] (.split [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, -2] (-15) (.go [1642013579] (.done [18, 1897] [([(0, 1)], []), ([(1, 4)], [2, 1])])) (.go [1420135] (.split [0, 0, 0, 0, -4, 0, 0, 0, 0, 4] (-66) (.go [197532, 1975] (.go [1642357, 16457, 167] (.done [18] [([(5, 2)], [1, 1, 1]), ([(5, 2)], [1, 1]), ([(4, 3)], [2, 0, 2]), ([(2, 1), (5, 1)], [2, 0, 1]), ([(0, 1), (4, 1)], [0, 0, 1]), ([(4, 1)], []), ([(5, 3)], [1, 0, 1]), ([(5, 2)], [1])]))) (.go [16] (.go [1975324, 19754, 197] (.done [18642357, 186457, 1867, 18] [([(0, 1), (10, 1)], [0, 1]), ([(5, 1), (10, 1)], [0, 1]), ([(10, 2)], [0, 1]), ([(10, 4)], [0, 2, 1]), ([(7, 2), (11, 2)], [1, 1]), ([(11, 2)], [1]), ([(3, 1)], [])])))))))) (.go [12013] (.go [14, 1453] (.split [0, 0, 0, 0, 4, -2] 52 (.split [0, 0, 0, -4, 4] 60 (.go [16] (.go [175324, 1754, 17] (.go [19] (.done [18642357, 186457, 1867, 18] [([(0, 2), (5, 2)], [2, 0, 1]), ([(5, 4)], [1, 1]), ([(10, 1)], []), ([(10, 3)], [1, 1]), ([(7, 1)], [])])))) (.cut 5 49 (.go [17532, 175] (.split [0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 4] 88 (.go [1976] (.done [1867, 18] [([(0, 2), (2, 6)], [3, 0, 4, 6]), ([(6, 2)], [0, 0, 1, 3]), ([(0, 4)], [0, 1, 1, 1]), ([(0, 6), (2, 2)], [1, 0, 8, 2]), ([(2, 2)], [0, 0, 0, 1]), ([(2, 4)], [0, 2, 2, 1]), ([(0, 2)], [0, 0, 1]), ([(6, 2)], [0, 0, 1]), ([(1, 2)], [0, 0, 2, 1]), ([(1, 2)], [0, 0, 1]), ([(7, 2)], [0, 0, 1])])) (.go [19] (.go [1642357, 16457, 167] (.done [18] [([(0, 1), (4, 1)], [1]), ([(4, 1)], []), ([(5, 1)], []), ([(0, 4)], [0, 0, 3]), ([(4, 2)], [0, 0, 1]), ([(2, 4)], [0, 0, 2, 1]), ([(11, 4)], [0, 0, 2, 1])]))))) (.go [16] (.go [175324, 1754, 17] (.go [19] (.done [18642357, 186457, 1867, 18] [([(0, 1), (10, 1)], []), ([(5, 1)], []), ([(10, 1)], []), ([(3, 1)], []), ([(23, 1)], [])])))))) (.go [17532, 175] (.go [19] (.go [1642357, 16457, 167] (.done [18] [([(0, 1), (4, 1)], [1]), ([(4, 2)], [1]), ([(5, 1)], []), ([(0, 2), (4, 1)], [1, 2]), ([(4, 3)], [1, 2]), ([(5, 2)], [0, 1])]))))))))
  | false, true, false, false => .go [153] (.split [0, 0, 0, 0, 0, 4, 0, 0, 0, -2] 44 (.go [197] (.split [0, 0, 0, -4, 0, 0, 0, 0, 0, 4] (-12) (.go [102457] (.go [167531, 164531, 164231] (.done [18] [([(1, 1)], []), ([(0, 4)], [1]), ([(2, 1)], []), ([(2, 1)], [1, 1]), ([(2, 4)], [0, 1]), ([(1, 3), (2, 3)], [3, 1])]))) (.go [164201357] (.done [18] [([(0, 1)], []), ([(0, 2)], [0, 1]), ([(0, 2)], [1])])))) (.go [142013] (.split [0, 0, 0, 0, 4, -2] 52 (.go [16] (.go [175324, 1754, 17] (.go [19] (.done [18642357, 186457, 1867, 18] [([(0, 191), (5, 165), (10, 28)], [165, 82]), ([(5, 3)], [1, 1]), ([(10, 3)], [1, 1]), ([(3, 1)], []), ([(7, 1)], [])])))) (.go [17532, 175] (.go [19] (.go [1642357, 16457, 167] (.done [18] [([(4, 2)], [1]), ([(2, 1)], []), ([(5, 1)], []), ([(4, 14), (5, 34)], [31, 45]), ([(0, 5), (4, 3)], [3, 6]), ([(4, 3)], [1, 2]), ([(5, 1)], [1]), ([(5, 2)], [0, 1])])))))))
  | false, true, true, false => .go [142] (.cut 4 15 (.go [1975310246] (.done [18642357, 186457, 1867, 18] [([(1, 1)], []), ([(0, 1)], []), ([(2, 1)], []), ([(3, 1)], [])])) (.go [1753102] (.split [0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4] (-10) (.go [1976] (.done [1867, 18] [([(0, 1)], [1]), ([(0, 3)], [1]), ([(0, 1)], []), ([(1, 1)], [1]), ([(1, 1)], [])])) (.go [19] (.go [1642357, 16457, 167] (.done [18] [([(1, 1)], []), ([(0, 1)], []), ([(2, 4)], [1])]))))))
  | true, false, true, false => .go [153] (.split [0, 0, 0, 0, 0, 4, 0, 0, 0, -2] 44 (.cut 9 27 (.go [142013] (.split [0, 0, 0, -1, 4] 45 (.split [0, 0, 1, 0, 4] 86 (.go [16] (.go [175324, 1754, 17] (.go [19] (.done [18642357, 186457, 1867, 18] [([(0, 1), (5, 2)], [0, 1]), ([(5, 4)], [0, 0, 1]), ([(10, 1)], []), ([(10, 3)], [0, 1]), ([(7, 1)], [])])))) (.go [1975] (.go [16457, 167] (.done [18] [([(0, 1)], []), ([(1, 1)], []), ([(0, 3)], [0, 1, 3]), ([(1, 2)], [1, 0, 1])])))) (.go [17532, 175] (.go [19] (.go [1642357, 16457, 167] (.done [18] [([(4, 1)], []), ([(5, 1)], []), ([(4, 4)], [0, 3]), ([(0, 3), (4, 5)], [0, 6]), ([(5, 3)], [1, 1])])))))) (.go [17] (.split [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, -2] (-15) (.go [1642013579] (.done [18, 1897] [([(0, 1)], []), ([(1, 4)], [2, 1])])) (.go [1420135] (.split [0, 0, 0, 0, -4, 0, 0, 0, 0, 4] (-66) (.go [197532, 1975] (.go [1642357, 16457, 167] (.done [18] [([(5, 2)], [1, 1, 1]), ([(5, 2)], [1, 1]), ([(4, 1)], [1, 0, 1]), ([(4, 3)], [2, 0, 2]), ([(5, 4)], [3, 0, 2]), ([(4, 3)], [0, 0, 1]), ([(5, 4)], [1, 0, 2]), ([(5, 2)], [1])]))) (.go [16] (.go [1975324, 19754, 197] (.done [18642357, 186457, 1867, 18] [([(0, 1), (10, 1)], [0, 1]), ([(5, 1), (10, 1)], [0, 1]), ([(10, 2)], [0, 1]), ([(10, 4)], [0, 2, 1]), ([(7, 2), (11, 2)], [1, 1]), ([(11, 2)], [1]), ([(3, 1)], [])])))))))) (.go [12013] (.go [14, 1453] (.split [0, 0, 0, 0, 4, -2] 52 (.split [0, 0, 0, -4, 4] 60 (.split [0, 0, 4, 0, 4] 181 (.go [16] (.go [175324, 1754, 17] (.go [19] (.done [18642357, 186457, 1867, 18] [([(0, 2), (5, 2)], [2, 0, 1]), ([(5, 4)], [2, 0, 0, 1]), ([(10, 1)], []), ([(10, 3)], [1, 1]), ([(7, 1)], [])])))) (.cut 5 28 (.go [1975] (.go [16457, 167] (.done [18] [([(0, 1)], []), ([(1, 1)], []), ([(0, 1)], [1, 0, 0, 1]), ([(0, 2)], [0, 0, 0, 1]), ([(1, 2)], [1, 0, 1, 2]), ([(1, 2)], [0, 0, 0, 1])]))) (.go [16] (.go [1754, 17] (.go [19] (.done [186457, 1867, 18] [([(0, 4)], [2, 0, 2, 1]), ([(0, 3)], [0, 1]), ([(4, 2)], [0, 1]), ([(4, 1)], []), ([(2, 1)], [0, 0, 0, 1]), ([(5, 1)], [])])))))) (.cut 5 49 (.split [0, 0, 2, 0, 4] 115 (.go [16] (.go [175324, 1754, 17] (.go [19] (.done [18642357, 186457, 1867, 18] [([(0, 2), (5, 2)], [2, 0, 0, 1]), ([(5, 3), (17, 1)], [2, 0, 0, 1]), ([(10, 1)], []), ([(10, 1)], [0, 1, 1]), ([(3, 1)], []), ([(7, 1)], [0, 0, 1]), ([(23, 1)], [])])))) (.go [17532, 175] (.split [0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 4] 117 (.go [1976] (.done [1867, 18] [([(2, 2)], [1, 0, 0, 1, 2]), ([(6, 2)], [1, 0, 1, 0, 2]), ([(0, 4), (2, 2)], [1, 1, 1, 0, 6]), ([(0, 2), (2, 2)], [1, 0, 4, 0, 4]), ([(2, 2)], [0, 1, 1, 0, 2]), ([(0, 1)], [0, 0, 0, 0, 1]), ([(6, 2)], [0, 0, 1, 0, 2]), ([(1, 2)], [0, 0, 1, 0, 1]), ([(3, 2)], [0, 0, 1, 0, 1]), ([(1, 1)], [])])) (.go [19] (.go [1642357, 16457, 167] (.done [18, 1897] [([(0, 1), (8, 1)], [1]), ([(8, 1)], []), ([(4, 1)], []), ([(4, 1)], [0, 0, 1]), ([(10, 1)], [0, 1, 1]), ([(0, 4)], [0, 0, 2, 1]), ([(8, 2)], [0, 0, 1, 1]), ([(20, 2)], [0, 0, 1]), ([(4, 4), (5, 2)], [0, 0, 3, 0, 1]), ([(10, 4), (11, 2)], [0, 0, 3, 0, 1]), ([(22, 4), (23, 2)], [0, 0, 3, 0, 1])])))))) (.go [16] (.go [175324, 1754, 17] (.go [19] (.done [18642357, 186457, 1867, 18] [([(0, 1), (10, 1)], []), ([(5, 1)], []), ([(10, 1)], []), ([(3, 1)], []), ([(23, 1)], [])])))))) (.go [17532, 175] (.go [19] (.go [1642357, 16457, 167] (.done [18] [([(0, 1), (4, 1)], [1]), ([(4, 2)], [1]), ([(5, 1)], []), ([(4, 1), (5, 2)], [2, 3]), ([(0, 2), (4, 1)], [1, 2]), ([(4, 3)], [1, 2]), ([(5, 2)], [0, 1])]))))))))
  | true, true, false, false => .go [175310242] (.split [0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4] (-36) (.go [1976] (.done [1867, 18] [([(0, 1)], [1]), ([(0, 2)], [1]), ([(0, 1)], []), ([(1, 2)], [1]), ([(1, 1)], [])])) (.go [19] (.go [1642357, 16457, 167] (.done [18] [([(1, 1)], []), ([(0, 1)], []), ([(2, 1)], []), ([(2, 4)], [1])]))))
  | true, true, true, false => .go [142] (.cut 4 15 (.go [1975310246] (.done [18642357, 186457, 1867, 18] [([(1, 1)], []), ([(0, 1)], []), ([(2, 1)], []), ([(3, 1)], [])])) (.go [1753102] (.split [0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4] 34 (.go [1976] (.done [1867, 18] [([(0, 4)], [3]), ([(0, 4)], [1]), ([(0, 1)], []), ([(1, 2)], [1]), ([(1, 1)], [])])) (.go [19] (.go [1642357, 16457, 167] (.done [18] [([(1, 1)], []), ([(0, 1)], []), ([(2, 4)], [1])]))))))
  | _, _, _, _ => .done [] []

/-- Trees: `s = (e, K - 3)`, `t = (e, K)`, the same patterns. -/
def fanAboveFourTreeFourOut : Bool → Bool → Bool → Bool → FanAboveFourTree
  | false, false, true, false => .go [1975310] (.split [0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4] 20 (.go [167] (.done [1864] [([(0, 4)], [1]), ([(0, 1)], [])])) (.go [142357, 1457] (.go [16] (.done [18] [([(0, 1)], []), ([(1, 1)], []), ([(0, 2)], [1]), ([(1, 2)], [1])]))))
  | false, true, false, false => .go [1975310] (.split [0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4] (-52) (.go [167] (.done [1864] [([(0, 4)], [1])])) (.go [142357, 1457] (.go [16] (.done [18] [([(0, 1)], []), ([(0, 2)], [1]), ([(1, 2)], [1])]))))
  | false, true, true, false => .go [10] (.cut 2 15 (.go [142] (.cut 4 15 (.go [1975310246] (.done [18642357, 186457, 18] [([(0, 1)], []), ([(1, 1)], []), ([(2, 1)], [])])) (.go [19753102] (.go [1642357, 16457, 167] (.done [18] [([(0, 1)], []), ([(2, 1)], []), ([(1, 1)], [])]))))) (.go [197531] (.split [0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4] 20 (.go [167] (.done [1864] [([(0, 1)], []), ([(0, 2)], [1])])) (.go [142357, 1457] (.go [16] (.done [18] [([(1, 1)], []), ([(1, 2)], [1])]))))))
  | true, false, true, false => .go [1975310] (.split [0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4] 20 (.go [167] (.done [1864] [([(0, 4)], [1]), ([(0, 1)], [])])) (.go [142357, 1457] (.go [16] (.done [18] [([(0, 1)], []), ([(1, 1)], []), ([(0, 2)], [1]), ([(1, 2)], [1])]))))
  | true, true, false, false => .go [1975310] (.split [0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4] (-52) (.go [167] (.done [1864] [([(0, 4)], [1])])) (.go [142357, 1457] (.go [16] (.done [18] [([(0, 1)], []), ([(0, 2)], [1]), ([(1, 2)], [1])]))))
  | true, true, true, false => .go [1420] (.cut 4 15 (.go [1975310246] (.done [186457, 1867, 18] [([(0, 1)], []), ([(1, 1)], []), ([(2, 1)], [])])) (.go [1753102] (.split [0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4] 20 (.go [1976] (.done [1867, 18] [([(0, 4)], [3]), ([(0, 3)], [1]), ([(0, 1)], []), ([(1, 2)], [1]), ([(1, 1)], [])])) (.go [19] (.go [1642357, 16457, 167] (.done [18] [([(1, 1)], []), ([(0, 1)], []), ([(2, 4)], [1])]))))))
  | _, _, _, _ => .done [] []

/-- Trees: `s = (!e, K - 3)`, `t = (e, K)`, the same patterns. -/
def fanAboveFourTreeFourOver : Bool → Bool → Bool → Bool → FanAboveFourTree
  | false, false, true, false => .go [15] (.split [0, 0, 0, 0, 0, 4, 0, 0, 0, -2] 44 (.cut 9 27 (.go [142013] (.split [0, 0, 0, -1, 4] 45 (.go [16] (.go [1754, 17] (.go [19] (.done [186457, 1867, 18] [([(0, 2)], [0, 1]), ([(4, 2)], [0, 1]), ([(2, 1)], [])])))) (.go [1975] (.go [16457, 167] (.done [18] [([(0, 1)], []), ([(1, 1)], []), ([(0, 2)], [0, 1]), ([(1, 3)], [1, 1])]))))) (.go [17] (.split [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, -2] (-15) (.go [1642013579] (.done [18, 1897] [([(0, 1)], []), ([(1, 2)], [1, 1])])) (.go [1420135] (.split [0, 0, 0, 0, -4, 0, 0, 0, 0, 4] (-66) (.go [197532, 1975] (.go [1642357, 16457, 167] (.done [18] [([(5, 2)], [1, 1]), ([(4, 1)], [1, 0, 1]), ([(5, 1)], []), ([(2, 1), (5, 1)], [2, 0, 1]), ([(0, 1), (4, 1)], [0, 0, 1])]))) (.go [16] (.go [1975324, 19754, 197] (.done [18642357, 186457, 1867, 18] [([(0, 1), (10, 1)], [0, 1]), ([(5, 1), (10, 1)], [0, 1]), ([(10, 2)], [0, 1]), ([(7, 2), (11, 2)], [1, 1]), ([(11, 2)], [1])])))))))) (.go [142013] (.split [0, 0, 0, 0, 4, -2] 52 (.split [0, 0, 0, -4, 4] 60 (.go [16] (.go [175324, 1754, 17] (.go [19] (.done [18642357, 186457, 1867, 18] [([(0, 2), (5, 2)], [2, 0, 1]), ([(5, 3)], [1, 1]), ([(10, 1)], []), ([(10, 3)], [1, 1]), ([(7, 1)], [])])))) (.cut 5 49 (.go [17532, 175] (.split [0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 4] 88 (.go [1976] (.done [1867, 18] [([(0, 1), (2, 3)], [1, 0, 2, 3]), ([(0, 3)], [0, 1, 1, 1]), ([(0, 2)], [0, 0, 2, 1]), ([(2, 2)], [0, 1, 1, 1]), ([(0, 2)], [0, 0, 1]), ([(1, 2)], [0, 0, 2, 1]), ([(1, 2)], [0, 0, 1])])) (.go [19] (.go [1642357, 16457, 167] (.done [18] [([(0, 1), (4, 1)], [1]), ([(4, 1)], []), ([(5, 1)], []), ([(0, 2)], [0, 0, 1]), ([(4, 1)], [0, 0, 1]), ([(2, 4)], [0, 0, 2, 1])]))))) (.go [16] (.go [175324, 17] (.go [19] (.done [1867, 18] [([(2, 1)], []), ([(1, 1)], [])])))))) (.go [17532, 175] (.go [19] (.go [1642357, 16457, 167] (.done [18] [([(4, 2)], [1]), ([(5, 1)], []), ([(4, 3)], [1, 2]), ([(2, 2)], [0, 1])])))))))
  | false, true, false, false => .go [15] (.split [0, 0, 0, 0, 0, -4, 0, 0, 0, 4] 32 (.go [142013] (.cut 4 27 (.go [16] (.go [1754, 17] (.go [19] (.done [186457, 1867, 18] [([(0, 2)], [1]), ([(4, 2)], [1]), ([(2, 1)], [])])))) (.go [17532, 175] (.go [19] (.go [16457, 167] (.done [18] [([(2, 2)], [1]), ([(3, 1)], []), ([(3, 4)], [1]), ([(2, 1)], []), ([(1, 1)], [])])))))) (.go [16420135797] (.done [18] [([(0, 1)], []), ([(0, 2)], [1])])))
  | false, true, true, false => .go [14201] (.split [0, 0, 4, 0, 4] 102 (.go [16] (.go [15324, 154] (.go [197] (.done [18642357, 186457, 1867, 18] [([(0, 4)], [1]), ([(5, 1)], []), ([(2, 2)], [1]), ([(3, 1)], [])])))) (.go [1532, 15] (.go [17] (.split [0, 0, 0, 0, 0, 4, 0, 4, 0, 0, -4] 76 (.go [19] (.go [16457, 167] (.done [18, 1897] [([(4, 4)], [1]), ([(2, 1)], []), ([(4, 4)], [3]), ([(6, 4), (7, 4)], [2, 1])]))) (.go [164235, 16] (.go [1975324, 197] (.done [186457, 1867, 18] [([(21, 4)], [1, 2]), ([(22, 4)], [0, 1]), ([(22, 3)], [1]), ([(23, 4)], [3, 1]), ([(11, 3)], [0, 1]), ([(23, 3)], [1]), ([(14, 1)], [])])))))))
  | true, false, true, false => .go [15] (.split [0, 0, 0, 0, 0, 4, 0, 0, 0, -2] 44 (.cut 9 27 (.go [142013] (.split [0, 0, 0, -1, 4] 45 (.go [16] (.go [1754, 17] (.go [19] (.done [186457, 1867, 18] [([(0, 2)], [0, 1]), ([(4, 2)], [0, 1]), ([(2, 1)], [])])))) (.go [1975] (.go [16457, 167] (.done [18] [([(0, 1)], []), ([(1, 1)], []), ([(0, 2)], [0, 1]), ([(1, 3)], [1, 1])]))))) (.go [17] (.split [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, -2] (-15) (.go [1642013579] (.done [18, 1897] [([(0, 1)], []), ([(1, 2)], [1, 1])])) (.go [1420135] (.split [0, 0, 0, 0, -4, 0, 0, 0, 0, 4] (-66) (.go [197532, 1975] (.go [1642357, 16457, 167] (.done [18] [([(5, 2)], [1, 1]), ([(4, 1)], [1, 0, 1]), ([(5, 1)], []), ([(2, 1), (5, 1)], [2, 0, 1]), ([(0, 1), (4, 1)], [0, 0, 1])]))) (.go [16] (.go [1975324, 19754, 197] (.done [18642357, 186457, 1867, 18] [([(0, 1), (10, 1)], [0, 1]), ([(5, 1), (10, 1)], [0, 1]), ([(10, 2)], [0, 1]), ([(7, 2), (11, 2)], [1, 1]), ([(11, 2)], [1])])))))))) (.go [142013] (.split [0, 0, 0, 0, 4, -2] 52 (.split [0, 0, 0, -4, 4] 60 (.go [16] (.go [175324, 1754, 17] (.go [19] (.done [18642357, 186457, 1867, 18] [([(0, 2), (5, 2)], [2, 0, 1]), ([(5, 3)], [1, 1]), ([(10, 1)], []), ([(10, 3)], [1, 1]), ([(7, 1)], [])])))) (.cut 5 49 (.go [17532, 175] (.split [0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 4] 88 (.go [1976] (.done [1867, 18] [([(0, 1), (2, 3)], [1, 0, 2, 3]), ([(0, 3)], [0, 1, 1, 1]), ([(0, 2)], [0, 0, 2, 1]), ([(2, 2)], [0, 1, 1, 1]), ([(0, 2)], [0, 0, 1]), ([(1, 2)], [0, 0, 2, 1]), ([(1, 2)], [0, 0, 1])])) (.go [19] (.go [1642357, 16457, 167] (.done [18] [([(0, 1), (4, 1)], [1]), ([(4, 1)], []), ([(5, 1)], []), ([(0, 2)], [0, 0, 1]), ([(4, 1)], [0, 0, 1]), ([(2, 4)], [0, 0, 2, 1])]))))) (.go [16] (.go [175324, 17] (.go [19] (.done [1867, 18] [([(2, 1)], []), ([(1, 1)], [])])))))) (.go [17532, 175] (.go [19] (.go [1642357, 16457, 167] (.done [18] [([(4, 2)], [1]), ([(5, 1)], []), ([(4, 3)], [1, 2]), ([(2, 2)], [0, 1])])))))))
  | true, true, false, false => .go [15] (.split [0, 0, 0, 0, 0, -4, 0, 0, 0, 4] 32 (.go [142013] (.cut 4 27 (.go [16] (.go [1754, 17] (.go [19] (.done [186457, 1867, 18] [([(0, 2)], [1]), ([(4, 2)], [1]), ([(2, 1)], [])])))) (.go [17532, 175] (.go [19] (.go [16457, 167] (.done [18] [([(2, 2)], [1]), ([(3, 1)], []), ([(3, 4)], [1]), ([(2, 1)], []), ([(1, 1)], [])])))))) (.go [16420135797] (.done [18] [([(0, 1)], []), ([(0, 2)], [1])])))
  | true, true, true, false => .go [14201] (.split [0, 0, 4, 0, 4] 102 (.go [16] (.go [15324, 154] (.go [197] (.done [18642357, 186457, 1867, 18] [([(0, 4)], [1]), ([(5, 1)], []), ([(2, 2)], [1]), ([(3, 1)], [])])))) (.go [1532, 15] (.go [17] (.split [0, 0, 0, 0, 0, 4, 0, 4, 0, 0, -4] 76 (.go [19] (.go [16457, 167] (.done [18, 1897] [([(4, 4)], [1]), ([(2, 1)], []), ([(4, 4)], [3]), ([(6, 4), (7, 4)], [2, 1])]))) (.go [164235, 16] (.go [1975324, 197] (.done [186457, 1867, 18] [([(21, 4)], [1, 2]), ([(22, 4)], [0, 1]), ([(22, 3)], [1]), ([(23, 4)], [3, 1]), ([(11, 3)], [0, 1]), ([(23, 3)], [1]), ([(14, 1)], [])])))))))
  | _, _, _, _ => .done [] []

/-- In these cases the robot looks at the last three gaps: it climbs the side `!e`. -/
def fanAboveFourNear (a b c : Bool) : Bool := !b && (!a || c)

/-- In these cases it climbs the side `e`. -/
def fanAboveFourOwn (b c : Bool) : Bool := b && c

/-- Here it looks at the last four gaps; if this holds too it climbs the side `e`. -/
def fanAboveFourFar (z a b : Bool) : Bool := a && (b || z)

/-! Each of these theorems is one run of the test in the kernel. -/

theorem fanAboveFour_good_twoLow : ∀ a b : Bool, fanAboveFourGood ⟨2, false, 99, 2, 1, 2, false, 1⟩ [a, b] (fanAboveFourTreeTwoLow a b) = true := by decide +kernel

theorem fanAboveFour_good_twoBack : ∀ a b : Bool, fanAboveFourGood ⟨2, false, 2, 99, 2, 1, false, 1⟩ [a, b] (fanAboveFourTreeTwoBack a b) = true := by decide +kernel

theorem fanAboveFour_good_twoOut : ∀ a b : Bool, fanAboveFourGood ⟨2, false, 2, 4, 2, 4, true, 1⟩ [a, b] (fanAboveFourTreeTwoOut a b) = true := by decide +kernel

theorem fanAboveFour_good_twoIn : ∀ a b : Bool, fanAboveFourGood ⟨2, false, 4, 2, 4, 2, true, 1⟩ [a, b] (fanAboveFourTreeTwoIn a b) = true := by decide +kernel

theorem fanAboveFour_good_shortOut : ∀ a b : Bool, fanAboveFourGood ⟨2, true, 0, 4, 0, 4, false, 0⟩ [a, b] (fanAboveFourTreeShortOut a b) = true := by decide +kernel

theorem fanAboveFour_good_shortOver : ∀ a b : Bool, fanAboveFourGood ⟨2, true, 1, 4, 1, 4, false, 0⟩ [a, b] (fanAboveFourTreeShortOver a b) = true := by decide +kernel

theorem fanAboveFour_good_shortIn : ∀ a b : Bool, fanAboveFourGood ⟨2, true, 4, 0, 4, 0, false, 0⟩ [a, b] (fanAboveFourTreeShortIn a b) = true := by decide +kernel

theorem fanAboveFour_good_shortBack : ∀ a b : Bool, fanAboveFourGood ⟨2, true, 4, 1, 4, 1, false, 0⟩ [a, b] (fanAboveFourTreeShortBack a b) = true := by decide +kernel

theorem fanAboveFour_good_threeOut : ∀ a b c : Bool, fanAboveFourGood ⟨3, false, 2, 6, 2, 6, true, 1⟩ [a, b, c] (fanAboveFourTreeThreeOut a b c) = true := by decide +kernel

theorem fanAboveFour_good_threeOver : ∀ a b c : Bool, fanAboveFourGood ⟨3, false, 3, 6, 3, 6, true, 1⟩ [a, b, c] (fanAboveFourTreeThreeOver a b c) = true := by decide +kernel

theorem fanAboveFour_good_threeIn : ∀ a b c : Bool, fanAboveFourGood ⟨3, false, 6, 2, 6, 2, true, 1⟩ [a, b, c] (fanAboveFourTreeThreeIn a b c) = true := by decide +kernel

theorem fanAboveFour_good_threeBack : ∀ a b c : Bool, fanAboveFourGood ⟨3, false, 6, 3, 6, 3, true, 1⟩ [a, b, c] (fanAboveFourTreeThreeBack a b c) = true := by decide +kernel

theorem fanAboveFour_good_threeHome : ∀ a b c : Bool, fanAboveFourGood ⟨3, false, 6, 99, 6, 1, false, 1⟩ [a, b, c] (fanAboveFourTreeThreeHome a b c) = true := by decide +kernel

theorem fanAboveFour_good_threeLow_near : ∀ a b c : Bool, fanAboveFourNear a b c = true → fanAboveFourGood ⟨3, false, 99, 6, 1, 6, false, 1⟩ [a, b, c] (fanAboveFourTreeThreeLow a b c) = true := by decide +kernel

theorem fanAboveFour_good_threeLow_own : ∀ a b c : Bool, fanAboveFourOwn b c = true → fanAboveFourGood ⟨3, false, 99, 6, 0, 6, false, 2⟩ [a, b, c] (fanAboveFourTreeThreeLow a b c) = true := by decide +kernel

theorem fanAboveFour_good_wholeOut : ∀ a b c : Bool, (!fanAboveFourNear a b c && !fanAboveFourOwn b c) = true → fanAboveFourGood ⟨3, true, 0, 6, 0, 6, false, 0⟩ [a, b, c] (fanAboveFourTreeWholeOut a b c) = true := by decide +kernel

theorem fanAboveFour_good_wholeOver : ∀ a b c : Bool, (!fanAboveFourNear a b c && !fanAboveFourOwn b c) = true → fanAboveFourGood ⟨3, true, 1, 6, 1, 6, false, 0⟩ [a, b, c] (fanAboveFourTreeWholeOver a b c) = true := by decide +kernel

theorem fanAboveFour_good_fourLow_near : ∀ z a b c : Bool, (!fanAboveFourNear a b c && !fanAboveFourOwn b c && !fanAboveFourFar z a b) = true → fanAboveFourGood ⟨4, false, 99, 8, 1, 8, false, 1⟩ [z, a, b, c] (fanAboveFourTreeFourLow z a b c) = true := by decide +kernel

theorem fanAboveFour_good_fourLow_far : ∀ z a b c : Bool, (!fanAboveFourNear a b c && !fanAboveFourOwn b c && fanAboveFourFar z a b) = true → fanAboveFourGood ⟨4, false, 99, 8, 0, 8, false, 2⟩ [z, a, b, c] (fanAboveFourTreeFourLow z a b c) = true := by decide +kernel

theorem fanAboveFour_good_fourOut : ∀ z a b c : Bool, (!fanAboveFourNear a b c && !fanAboveFourOwn b c) = true → fanAboveFourGood ⟨4, false, 2, 8, 2, 8, true, 1⟩ [z, a, b, c] (fanAboveFourTreeFourOut z a b c) = true := by decide +kernel

theorem fanAboveFour_good_fourOver : ∀ z a b c : Bool, (!fanAboveFourNear a b c && !fanAboveFourOwn b c) = true → fanAboveFourGood ⟨4, false, 3, 8, 3, 8, true, 1⟩ [z, a, b, c] (fanAboveFourTreeFourOver z a b c) = true := by decide +kernel

end Trees

/-! ## The plan for every two nodes -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K h x y : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g : ℕ → Bool} {e b b' : Bool} {Ok : (Sym2 V → ℝ) → Prop} {T : (Sym2 V → ℝ) → ℝ}

/-- An online plan for the greatest price that every tour allows is a plan with ratio `1999/1000`. -/
theorem fanAboveFour_goal (H : RungsLadder G B K c) (W : ∀ w, ChordsOk G B lo θ w → FanAboveFourWeights c w g K) (hx : x ≤ K) (hy : y ≤ K)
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

/-- **`t` in the last column**, `s` before the last two gaps. -/
theorem fanAboveFour_plan_out (H : RungsLadder G B (h + 2) c) (W : ∀ w, Ok w → FanAboveFourWeights c w g (h + 2)) (hx : x ≤ h) (hT : FanAboveThreeGoal G B Ok (c b x) (c e (h + 2)) T) : FanAboveEndPlan G B Ok (c b x) (c e (h + 2)) (· ∈ B) T := by
  cases h with
  | zero =>
    obtain rfl : x = 0 := by omega
    rcases Bool.eq_or_eq_not b e with rfl | rfl
    · exact fanAboveFour_run_whole b 0 4 rfl (by norm_num) (by norm_num) H W (by norm_num) (fanAboveFour_good_shortOut (g (0 + 0) == !b) (g (0 + 1) == !b)) hT
    · exact fanAboveFour_run_whole e 1 4 rfl (by norm_num) (by norm_num) H W (by norm_num) (fanAboveFour_good_shortOver (g (0 + 0) == !e) (g (0 + 1) == !e)) hT
  | succ h =>
    obtain x1 | rfl : x ≤ h ∨ x = h + 1 := by omega
    · by_cases n1 : fanAboveFourNear (g (h + 0) == !e) (g (h + 1) == !e) (g (h + 2) == !e) = true
      · exact fanAboveFour_run_low (N := 3) e 1 6 rfl (by norm_num) (by norm_num) (by norm_num) H W (by norm_num) x1 (fanAboveFour_good_threeLow_near _ _ _ n1) hT
      by_cases n2 : fanAboveFourOwn (g (h + 1) == !e) (g (h + 2) == !e) = true
      · exact fanAboveFour_run_low (N := 3) e 0 6 rfl (by norm_num) (by norm_num) (by norm_num) H W (by norm_num) x1 (fanAboveFour_good_threeLow_own (g (h + 0) == !e) _ _ n2) hT
      have n3 : (!fanAboveFourNear (g (h + 0) == !e) (g (h + 1) == !e) (g (h + 2) == !e) && !fanAboveFourOwn (g (h + 1) == !e) (g (h + 2) == !e)) = true := by
        rw [Bool.not_eq_true] at n1 n2
        rw [n1, n2]; rfl
      cases h with
      | zero =>
        obtain rfl : x = 0 := by omega
        rcases Bool.eq_or_eq_not b e with rfl | rfl
        · exact fanAboveFour_run_whole (N := 3) b 0 6 rfl (by norm_num) (by norm_num) H W (by norm_num) (fanAboveFour_good_wholeOut _ _ _ n3) hT
        · exact fanAboveFour_run_whole (N := 3) e 1 6 rfl (by norm_num) (by norm_num) H W (by norm_num) (fanAboveFour_good_wholeOver _ _ _ n3) hT
      | succ h =>
        obtain x2 | rfl : x ≤ h ∨ x = h + 1 := by omega
        · cases n4 : fanAboveFourFar (g (h + 0) == !e) (g (h + 1) == !e) (g (h + 2) == !e)
          · exact fanAboveFour_run_low (N := 4) e 1 8 rfl (by norm_num) (by norm_num) (by norm_num) H W (by norm_num) x2 (fanAboveFour_good_fourLow_near (g (h + 0) == !e) (g (h + 1) == !e) (g (h + 2) == !e) (g (h + 3) == !e) (by rw [n4, Bool.not_false, Bool.and_true]; exact n3)) hT
          · exact fanAboveFour_run_low (N := 4) e 0 8 rfl (by norm_num) (by norm_num) (by norm_num) H W (by norm_num) x2 (fanAboveFour_good_fourLow_far (g (h + 0) == !e) (g (h + 1) == !e) (g (h + 2) == !e) (g (h + 3) == !e) (by rw [n4, Bool.and_true]; exact n3)) hT
        · rcases Bool.eq_or_eq_not b e with rfl | rfl
          · exact fanAboveFour_run_top (N := 4) (h := h) b 2 8 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) H W (by norm_num) (fanAboveFour_good_fourOut (g (h + 0) == !b) (g (h + 1) == !b) (g (h + 2) == !b) (g (h + 3) == !b) n3) hT
          · exact fanAboveFour_run_top (N := 4) (h := h) e 3 8 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) H W (by norm_num) (fanAboveFour_good_fourOver (g (h + 0) == !e) (g (h + 1) == !e) (g (h + 2) == !e) (g (h + 3) == !e) n3) hT
    · rcases Bool.eq_or_eq_not b e with rfl | rfl
      · exact fanAboveFour_run_top (N := 3) (h := h) b 2 6 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) H W (by norm_num) (fanAboveFour_good_threeOut (g (h + 0) == !b) (g (h + 1) == !b) (g (h + 2) == !b)) hT
      · exact fanAboveFour_run_top (N := 3) (h := h) e 3 6 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) H W (by norm_num) (fanAboveFour_good_threeOver (g (h + 0) == !e) (g (h + 1) == !e) (g (h + 2) == !e)) hT

/-- **`s` in the last column**, `t` before the last two gaps. -/
theorem fanAboveFour_plan_in (H : RungsLadder G B (h + 2) c) (W : ∀ w, Ok w → FanAboveFourWeights c w g (h + 2)) (hy : y ≤ h) (hT : FanAboveThreeGoal G B Ok (c e (h + 2)) (c b y) T) : FanAboveEndPlan G B Ok (c e (h + 2)) (c b y) (· ∈ B) T := by
  cases h with
  | zero =>
    obtain rfl : y = 0 := by omega
    rcases Bool.eq_or_eq_not b e with rfl | rfl
    · exact fanAboveFour_run_whole b 4 0 rfl (by norm_num) (by norm_num) H W (by norm_num) (fanAboveFour_good_shortIn (g (0 + 0) == !b) (g (0 + 1) == !b)) hT
    · exact fanAboveFour_run_whole e 4 1 rfl (by norm_num) (by norm_num) H W (by norm_num) (fanAboveFour_good_shortBack (g (0 + 0) == !e) (g (0 + 1) == !e)) hT
  | succ h =>
    obtain y1 | rfl : y ≤ h ∨ y = h + 1 := by omega
    · exact fanAboveFour_run_back (N := 3) e 1 6 rfl (by norm_num) (by norm_num) (by norm_num) H W (by norm_num) y1 (fanAboveFour_good_threeHome (g (h + 0) == !e) (g (h + 1) == !e) (g (h + 2) == !e)) hT
    · rcases Bool.eq_or_eq_not b e with rfl | rfl
      · exact fanAboveFour_run_top (N := 3) (h := h) b 6 2 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) H W (by norm_num) (fanAboveFour_good_threeIn (g (h + 0) == !b) (g (h + 1) == !b) (g (h + 2) == !b)) hT
      · exact fanAboveFour_run_top (N := 3) (h := h) e 6 3 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) H W (by norm_num) (fanAboveFour_good_threeBack (g (h + 0) == !e) (g (h + 1) == !e) (g (h + 2) == !e)) hT

/-- **The plan for at least two gaps**, for `s` and `t` any two nodes. -/
theorem fanAboveFour_plan (H : RungsLadder G B (h + 2) c) (W : ∀ w, ChordsOk G B lo θ w → FanAboveFourWeights c w g (h + 2)) (hx : x ≤ h + 2) (hy : y ≤ h + 2) (hne : (b, x) ≠ (b', y)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (1999 / 1000) W := by
  have fix : (∀ w, ChordsOk G B lo θ w → ∀ Q, ModesTour G B (c b x) (c b' y) Q → fanAboveLastPrice (h + 2) c w b x b' y ≤ 1999 / 1000 * walkWeight w Q) → ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (1999 / 1000) W := fun hC => by
    obtain ⟨L, l1, l2⟩ := fanAboveLast_walk H hx hy b b'
    exact fanAboveThree_finish (fanAboveEnd_fixed (looks_way l1) (fun v hv => (l1.mem v).2 hv) fun w _ => (l2 w).le) hC
  have good := fanAboveFour_goal H W hx hy (b := b) (b' := b')
  obtain x1 | x1 : x ≤ h ∨ x = h + 1 ∨ x = h + 2 := by omega
  · obtain y1 | rfl | rfl : y ≤ h ∨ y = h + 1 ∨ y = h + 2 := by omega
    · exact fix fun w hw Q hQ => fanAboveFour_fixed_low H (W w hw) x1 y1 hQ
    · exact good fun T hT => fanAboveFour_run_low (N := 2) b' 1 2 rfl (by norm_num) (by norm_num) (by norm_num) H W (by norm_num) x1 (fanAboveFour_good_twoLow (g (h + 0) == !b') (g (h + 1) == !b')) hT
    · exact good fun T hT => fanAboveFour_plan_out H W x1 hT
  obtain y1 | y1 : y ≤ h ∨ y = h + 1 ∨ y = h + 2 := by omega
  · rcases x1 with rfl | rfl
    · exact good fun T hT => fanAboveFour_run_back (N := 2) b 1 2 rfl (by norm_num) (by norm_num) (by norm_num) H W (by norm_num) y1 (fanAboveFour_good_twoBack (g (h + 0) == !b) (g (h + 1) == !b)) hT
    · exact good fun T hT => fanAboveFour_plan_in H W y1 hT
  rcases Bool.eq_or_eq_not b b' with rfl | rfl
  · rcases x1 with rfl | rfl <;> rcases y1 with rfl | rfl
    · exact absurd rfl hne
    · exact good fun T hT => fanAboveFour_run_top (N := 2) (h := h) b 2 4 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) H W (by norm_num) (fanAboveFour_good_twoOut (g (h + 0) == !b) (g (h + 1) == !b)) hT
    · exact good fun T hT => fanAboveFour_run_top (N := 2) (h := h) b 4 2 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) H W (by norm_num) (fanAboveFour_good_twoIn (g (h + 0) == !b) (g (h + 1) == !b)) hT
    · exact absurd rfl hne
  · rcases x1 with rfl | rfl <;> rcases y1 with rfl | rfl
    · exact fix fun w hw Q hQ => fanAboveFour_fixed_top H (W w hw) b' 0 0 hQ
    · exact fix fun w hw Q hQ => fanAboveFour_fixed_top H (W w hw) b' 0 1 hQ
    · exact fix fun w hw Q hQ => fanAboveFour_fixed_top H (W w hw) b' 1 0 hQ
    · exact fix fun w hw Q hQ => fanAboveFour_fixed_top H (W w hw) b' 1 1 hQ

/-- **One gap**: the fixed walk. -/
theorem fanAboveFour_plan_short (H : RungsLadder G B 1 c) (W : ∀ w, ChordsOk G B lo θ w → FanAboveFourWeights c w g 1) (hx : x ≤ 1) (hy : y ≤ 1) (hne : (b, x) ≠ (b', y)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (1999 / 1000) W := by
  obtain ⟨L, l1, l2⟩ := fanAboveLast_walk H hx hy b b'
  exact fanAboveThree_finish (fanAboveEnd_fixed (looks_way l1) (fun v hv => (l1.mem v).2 hv) fun w _ => (l2 w).le) fun w hw Q hQ => fanAboveFour_fixed_short H (W w hw) hx hy hne hQ

end Plan

/-! ## The instances -/

section Instances

/-- **Links and rungs `2 ^ i`, `1 ≤ ϑ ≤ 15/4`, `s` and `t` any two different nodes, any length**: ratio at most `1999/1000`, by one rule.  The other link of a gap may have any lower end in `(0, 2 ^ j]`, on either side. -/
theorem fanAboveFour_ratio {n : ℕ} {θ : ℝ} {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 2 ^ j) (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n + 1) (hy : y ≤ n + 1) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (n + 1) c ∧ I.vartheta = θ ∧ (∀ i ≤ n + 1, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n + 1, rungsSide c I.lo true j = if f j then σ j else 2 ^ j) ∧ (∀ j < n + 1, rungsSide c I.lo false j = if f j then 2 ^ j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ 1999 / 1000 := by
  have p : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n + 1) (r := fun i => 2 ^ i) (α := fun j => if f j then 2 ^ j else σ j) (β := fun j => if f j then σ j else 2 ^ j) p
    (fun j => by split_ifs; exacts [p j, (hσ j).1]) (fun j => by split_ifs; exacts [(hσ j).1, p j]) h1 hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  have W : ∀ w, ChordsOk I'.G Finset.univ I'.lo I'.vartheta w → FanAboveFourWeights c w (fun j => !f j) (n + 1) := fun w hw => by
    obtain ⟨k1, k2⟩ := H.ok pos hw
    rw [hv] at k1 k2
    have up : ∀ (z : ℝ) (j : ℕ), 0 < z → z ≤ 2 ^ j → θ * z ≤ 15 / 4 * 2 ^ j := fun z j z0 hz => mul_le_mul h2 hz z0.le (by norm_num)
    refine ⟨fun a j hj => ?_, fun a j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · linarith [(k1 a j hj).1, (k1 a j hj).2.1]
    · obtain ⟨q1, -, q3⟩ := k1 a j hj
      refine q3.trans (up _ j q1 ?_)
      cases a
      · rw [e3 j hj]; split_ifs; exacts [le_rfl, (hσ j).2]
      · rw [e2 j hj]; split_ifs; exacts [(hσ j).2, le_rfl]
    · have q1 := (k1 false j hj).2.1
      have q2 := (k1 true j hj).2.1
      rw [e3 j hj] at q1
      rw [e2 j hj] at q2
      cases hf : f j <;> simp only [hf, Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true] at q1 q2 ⊢ <;> assumption
    · have := (k2 j hj).2.1
      rwa [e1 j hj] at this
    · have := (k2 j hj).2.2
      rw [e1 j hj] at this
      exact this.trans (up _ j (p j) le_rfl)
  have plan : ∃ W, ModesPlan I'.G (ChordsOk I'.G Finset.univ I'.lo I'.vartheta) Finset.univ (c b x) (c b' y) (1999 / 1000) W := by
    cases n with
    | zero => exact fanAboveFour_plan_short H W hx hy hne
    | succ h => exact fanAboveFour_plan H W hx hy hne
  obtain ⟨W, hW⟩ := plan
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by norm_num) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I' hab.1)⟩⟩

/-- **The same as `min(ϑ, 2) - 1/1000`**, for `2 < ϑ ≤ 15/4`. -/
theorem fanAboveFour_two_ratio {n : ℕ} {θ : ℝ} {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 2 ^ j) (h1 : 2 < θ) (h2 : θ ≤ 15 / 4) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n + 1) (hy : y ≤ n + 1) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (n + 1) c ∧ I.vartheta = θ ∧ (∀ i ≤ n + 1, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n + 1, rungsSide c I.lo true j = if f j then σ j else 2 ^ j) ∧ (∀ j < n + 1, rungsSide c I.lo false j = if f j then 2 ^ j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ min θ 2 - 1 / 1000 := by
  rw [min_eq_right h1.le, show (2 : ℝ) - 1 / 1000 = 1999 / 1000 by norm_num]
  exact fanAboveFour_ratio hσ (by linarith) h2 f b b' hx hy hne

/-- **Item (1) of the task**: `17/5 < ϑ < 941/251`, `t` in one of the columns `n - 11, …, n + 1`, `s` anywhere: ratio at most `min(ϑ, 2) - 1/1000 = 1999/1000`, for every length.  (The place of `t` is not used.) -/
theorem fanAboveFour_last_columns {n : ℕ} {θ : ℝ} {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 2 ^ j) (h1 : 17 / 5 < θ) (h2 : θ < 941 / 251) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n + 1) (hy : y ≤ n + 1) (_ : n ≤ y + 11) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (n + 1) c ∧ I.vartheta = θ ∧ (∀ i ≤ n + 1, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n + 1, rungsSide c I.lo true j = if f j then σ j else 2 ^ j) ∧ (∀ j < n + 1, rungsSide c I.lo false j = if f j then 2 ^ j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ min θ 2 - 1 / 1000 := by
  rw [min_eq_right (by linarith), show (2 : ℝ) - 1 / 1000 = 1999 / 1000 by norm_num]
  exact fanAboveFour_ratio hσ (by linarith) (h2.le.trans (by norm_num)) f b b' hx hy hne

end Instances

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveFour
