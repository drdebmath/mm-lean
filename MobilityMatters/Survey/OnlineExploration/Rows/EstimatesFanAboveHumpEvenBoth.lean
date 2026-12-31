module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpEvenFar
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ min(j, n - j)`, even `n ≥ 4`: `s` and `t` in different halves, both away from the middle; with the earlier files all pairs `s ≠ t` for even `n ≥ 4`, ratio `39/20` for all `ϑ ≤ 15/4`

Hub task #8055 (continues `EstimatesFanAboveHumpEvenFar`, #8035), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task** (even `n ≥ 6`, neither end in the middle column or beside it) **and item (2)** (`n = 4`, ends in the columns `0` and `4`) **are proved in full**, with one constant, `39/20`, for all `n`.
**Item (3)** (another rule in place of `fanAboveLastRule`, or a family that forces `2`) is not needed for these instances, and no such family is given.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  The size of column `i` and of gap `i` is `2 ^ min(i, n - i)`.  All lower ends are equal to the sizes, upper ends are `ϑ` times the lower ends, `1 ≤ ϑ ≤ 15/4`.

* `fanAboveHumpEvenBoth_start`: `n` even, one of `s`, `t` in a column `≤ n/2 - 2`, the other in a column `≥ n/2 + 2`, on any sides: ratio at most `39/20`.
* `fanAboveHumpEvenBoth_halves`: with `EstimatesFanAboveHumpEven` and `EstimatesFanAboveHumpEvenFar`, all pairs in different halves, even `n ≥ 4`.
* `fanAboveHumpEvenBoth_all_pairs`: with `fanAboveHumpCross_half` (same half), all pairs `s ≠ t`, even `n ≥ 4`.
* `fanAboveHumpEvenBoth_all_pairs_below`: for `2 < ϑ < 941/251` this bound is `min(ϑ, 2) - 1/20`.

## The rule

Write `n = 2 M` and read the ladder so that `s` is to the left of `t` (from its other end if `s` is in the right half; then gap `j` has the size of column `j + 1`).  In the column of `s`, the *left loop* from `s` around column `0` to the other node of this column takes the place of the rung when the robot first goes to the other side.

*Trees* (`FanAboveHumpEvenBothTree`).  For a window of a few columns the rule is a decision tree.  Its nodes: walk the cheapest of some known ways to the next node (`go`); compare a link that was seen with a threshold, in twentieths of its size (`ask`); when all nodes of the window are visited, go to the next column on one of the two sides, by a comparison of the cheapest known ways with an offset (`pick`); at `t` (`stop`).  In a window the robot does not finish each column before the next one: it may go one or two columns ahead on one side and come back.

* *Before the middle*: column by column (`fanAboveHumpEvenFarRun`), up to column `M - 2`, or up to column `M` if the ladder is read from its other end.
* *At the middle* (only if read as given): one window with the columns `M - 2, M - 1, M` (`fanAboveHumpEvenBothMid`; if `s` is in column `M - 2 ≥ 1`, `fanAboveHumpEvenBothNear`, where the other node of this column is first reached over the rung, so that the left loop can take its place).
* *Behind the middle* (`fanAboveHumpEvenBothRule`): windows of two columns (`fanAboveHumpEvenBothTwo`) while `t` is at least three columns ahead; then one tree for the last one or two columns, the column of `t` and the round trip behind `t` (`fanAboveHumpEvenBothLastOne`, `…LastTwo`; they also depend on the side of `t` and on whether `t` is in the last column).

## Proof

The excess of a walk over a tour (walk minus `39/20` times tour) is counted link by link in units of `1/400` of the sizes, and a tour is read column by column with a state: the parity of its passages, and whether its part so far joins the two sides (`EstimatesFanAboveHumpAll`).
* *The past.*  Behind the middle the excess at the first column of a window stays below a fixed vector (`fanAboveHumpEvenBothPhi`) times the size of this column.  The two-column window reproduces the vector, so the number of columns does not matter.
* *The check* (`fanAboveHumpEvenBothCheck`) goes through a tree and keeps the bounds for the links after the tests and the list of all walks known to be no cheaper than the one taken, up to an offset.  At a leaf it uses the check `fanAboveHumpEvenFarGood` over all ways in which a tour can pass the window.  `fanAboveHumpEvenBoth_tree_le` turns the check into a bound.
* *Online* (`fanAboveHumpEvenBothOnline`): a second check, that each test and each way uses only links at visited nodes, and that all nodes are visited at the end.  `fanAboveHumpEvenBoth_tree_plan` turns it into an online plan.
* *The end.*  The links behind `t` are bounded by `fanAboveHumpEven_right`; if `t` is in the last column, the tour has no passages behind, and joins the two sides.

All finite checks are proofs by the kernel (`decide +kernel`); they do not depend on `n`.

## By computation (no theorem rests on this)

Local C++ searches, about 25 CPU-minutes in total (the task allows 30).
* They found the trees and the vectors.  The theorems use only the kernel checks of the result.
* Small exact games with the weights `1` and `15/4` times the size, ratio `39/20`: for `n = 4`, columns `0` and `4`, the value is about `-2.8 · 2 ^ 2`; for `n = 6` with one column of look-ahead about `-2.6 · 2 ^ 3`.  If each column has to be finished before the next one, the value is about `-0.23` for `n = 6` and `+0.04` for `n = 8`: this is why the rules of the earlier files did not suffice.

## Status

"Ladder" means `RungsLadder`; "passages" means `FanAboveHumpUse`, with at most two passages of each link; "near" means `FanAboveHumpAllNear`: weights between the size and `15/4` times the size; "plan" means `ModesPlan`; "past" means `FanAboveHumpEvenFarPast`; "far" means one end in a column `≤ n/2 - 2`, the other in a column `≥ n/2 + 2`; "weights" means `FanAboveHumpEvenBothWeights`.

| source | Lean | status |
|---|---|---|
| (none) trees, steps, ways and their prices | `FanAboveHumpEvenBothStep`, `FanAboveHumpEvenBothTree`, `fanAboveHumpEvenBothNext`, `…Side`, `…Link`, `…End`, `…Cost`, `…Add`, `…In`, `…Best`, `…Pay` | DEFINED |
| (none) the check of a tree | `fanAboveHumpEvenBothMore`, `…Check`, `…Leaf`, `…Close`, `…Last`, `…Window`, `…Ending`, `FanAboveHumpEvenBothNear`, `FanAboveHumpEvenBothBelow` | DEFINED |
| (none) prices of ways | `fanAboveHumpEvenBoth_pay_modify`, `…_add`, `…_best_le`, `…_best_mem`, `…_best_congr`, `…_pay_zero`, `…_pay_append` | PROVED (hypotheses: lists of the same length and links in the list for `…_pay_modify`, `…_add`, `…_pay_append`; the way is in the list; the list is not empty; the same price of each way for `…_best_congr`) |
| (none) bounds after a test; the compared walks after a way | `fanAboveHumpEvenBoth_near_ask`, `…_below_more` | PROVED (hypotheses: the bounds before; the comparison before, and the price of the new way against the others) |
| (none) **the price of a tree** | `fanAboveHumpEvenBoth_tree_le` | PROVED (CONDITIONAL: the check, a bound at each leaf; also bounds for the links, and the comparison at the root) |
| (none) the online check | `fanAboveHumpEvenBothWay`, `…Seen`, `…All`, `…Online` | DEFINED |
| (none) the tables | `fanAboveHumpEvenBothMid`, the tree `fanAboveHumpEvenBothNear`, `…Two`, `…LastOne`, `…LastTwo`, `…Phi`, `…Begin`, `…Full`, `…SizeMid`, `…SizeTwo`, `…SizeOne` | DEFINED |
| (none) the finite checks | `fanAboveHumpEvenBoth_good_near`, `…_good_two`, `…_good_one`, `…_good_last_two`, `…_good_mid`, `…_good_begin`, `…_good_turn` | PROVED (finite checks by the kernel) |
| (none) nodes of a window, its links, nodes not yet visited | `fanAboveHumpEvenBothNode`, `FanAboveHumpEvenBothWeights`, `FanAboveHumpEvenBothRest` | DEFINED |
| (none) ways are walks and use known links | `fanAboveHumpEvenBoth_hop`, `…_way_walk`, `…_way_known`, `…_seen`, `…_end_append`, `…_cost_append`, `…_way_append`, `…_all` | PROVED (hypotheses: ladder, weights, the columns exist, the online check of the way; the same weights at visited nodes for `…_way_known`, `…_seen`; none for `…_end_append`, `…_cost_append`; only the check for `…_way_append`, `…_all`) |
| (none) **a tree is an online plan** | `fanAboveHumpEvenBoth_tree_plan`, `…_tree_start`, `…_tree_alone` | PROVED (CONDITIONAL: the online check, plans for the rest after a window; also ladder, weights, the columns exist, a walk that takes the place of the first rung, known weights at visited nodes for the first; `t` is the last node of an ending) |
| (none) bounds in two forms; lengths; places of the links | `fanAboveHumpEvenBoth_near_full`, `…_near_far`, `…_links_length`, `…_links_get`, `…_weights_window`, `…_weights_ending` | PROVED (hypotheses: the bounds in the other form for the first two; `l ≤ L` for `…_links_get`; none for the others) |
| (none) **a window against a tour** | `fanAboveHumpEvenBoth_window_le` | PROVED (CONDITIONAL: the check, the past, a bound for the rest; also passages, bounds for the links, `x ≤ j`, `j + L + 1 < y ≤ K`) |
| (none) the bound for the rung of `t` | `fanAboveHumpEvenBoth_foldr_ge`, `…_close_ge` | PROVED (hypotheses: an entry of a list; at most two passages; even parity and joined sides if `t` is in the last column) |
| (none) **an ending against a tour** | `fanAboveHumpEvenBoth_ending_le` | PROVED (CONDITIONAL: the check, the past; also near, passages, bounds for the links, `x ≤ j`, `y = j + L + 1 ≤ K ≤ 2 y`, the size of the last rung is the unit) |
| (none) sizes | `fanAboveHumpEvenBoth_near_rung`, `…_near_side`, `…_near_two`, `…_near_one`, `…_near_last_two`, `…_near_mid` | PROVED (hypotheses: near, columns behind the middle that exist; for `…_near_mid`: near with the ladder read as given, `K = 2 (i + 2)`) |
| (none) what the rule pays | `fanAboveHumpEvenBothRule`, `…First` | DEFINED |
| (none) **the rule against a tour** | `fanAboveHumpEvenBoth_past_scale`, `…_rule_le`, `…_first_le` | PROVED (hypotheses: near, passages, the past; `K ≤ 2 j`, `x ≤ j`, `1 ≤ d`, `j + d = y ≤ K` for `…_rule_le`; `K = 2 (i + 2)`, `x ≤ i`, `y = i + r + 4 ≤ K` and the check of the window for `…_first_le`; the past in another unit and a larger vector for `…_past_scale`) |
| (none) the past at `s` | `fanAboveHumpEvenBoth_start_past` | PROVED (hypotheses: near, passages, `s` in a column `i + 1 < y` with `2 (i + 1) ≤ K`) |
| (none) **the rule is online** | `fanAboveHumpEvenBoth_rule_plan`, `…_rule_after`, `…_first_plan`, `…_near_plan` | PROVED (hypotheses: ladder, the columns exist, `1 ≤ d` for the first) |
| (none) `s` in the first column | `fanAboveHumpEvenBoth_from_corner` | PROVED (hypotheses: ladder, a plan from column `0`) |
| (none) **the plan** | `fanAboveHumpEvenBoth_plan` | PROVED (hypotheses: ladder, weights `≥ 0` and near, `K = 2 M`, `x, y ≤ K`, far) |
| (none) **items (1) and (2)** | `fanAboveHumpEvenBoth_start` | PROVED (hypotheses: `n` even, `1 ≤ θ ≤ 15/4`, `x, y ≤ n`, far, which forces `n ≥ 4`) |
| (none) different halves | `fanAboveHumpEvenBoth_halves` | PROVED (hypotheses: `4 ≤ n` even, `1 ≤ θ ≤ 15/4`, `x, y ≤ n`, different halves) |
| (none) **all pairs, even `n`** | `fanAboveHumpEvenBoth_all_pairs` | PROVED (hypotheses: `4 ≤ n` even, `1 ≤ θ ≤ 15/4`, `x, y ≤ n`, two different nodes) |
| (none) the same as `min θ 2 - 1/20` | `fanAboveHumpEvenBoth_all_pairs_below` | PROVED (hypotheses: `4 ≤ n` even, `2 < θ < 941/251`, `x, y ≤ n`, two different nodes) |
| (none) item (3) | none | NOT STATED: `fanAboveLastRule` does not fail on these instances; no family that forces `2` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Full-size links, odd `n ≥ 5`, `s` and `t` in different halves, neither of them in column `(n - 1)/2` or `(n + 1)/2`**: not treated in this file (hub task #8056).
2. **A lower bound for every rule** at some `ϑ < 941/251`, or a family that forces ratios near `2`.
3. **Side links shorter than the size** for `n ≥ 3`, below `1990/5997 ϑ` times the size, or at all for `ϑ > 5997/1990`; for `n = 2` the configuration left out in `EstimatesFanAboveHumpLong`; two short side links in the same gap; rungs with other lower ends than the sizes.
4. `ϑ > 15/4`.
5. **Factors other than `2`** (`q ^ min(j, n - j)`, `q ≠ 2`).
6. The case `s = t`, and the ladder with one column (`n = 0`).
7. The constant `39/20`, the thresholds, the vectors and the offsets are not optimised.
8. The growing ladder; graphs that are not ladders; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEvenBoth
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

local notation "Sz" => fanAboveHumpAllSize
local notation "Od" => fanAboveHumpAllOdd
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEvenFar

local notation "Jn" => fanAboveHumpAllJoin
local notation "St" => fanAboveHumpAllState
local notation "Rc" => fanAboveHumpCrossRight
local notation "Sz" => fanAboveHumpAllSize
local notation "Bef" => fanAboveHumpTwoBefore
local notation "Beh" => fanAboveHumpTwoBehind
local notation "Py" => fanAboveHumpEvenFarPay
local notation "Ph" => fanAboveHumpEvenFarPhi

/-! ### Trees: what the robot does on a few columns -/

/-- One step: over the rung (`r`), forward (`f`), back (`b`), or the round trip behind the last of the columns (`l`). -/
inductive FanAboveHumpEvenBothStep | r | f | b | l
  deriving DecidableEq

/-- **A rule for a few columns.**  `go A T`: walk the cheapest of the known ways in `A` (all to the same node), then `T`.  `ask i q T T'`: `T` if link `i` weighs at most `q/20` times its size, otherwise `T'`.  `pick d A B`: all nodes are visited; leave by the cheapest way of `A` (on the side where the robot came) or of `B`, compared with offset `d/400`.  `stop`: the robot is at `t`. -/
inductive FanAboveHumpEvenBothTree
  | go (A : List (List FanAboveHumpEvenBothStep)) (T : FanAboveHumpEvenBothTree)
  | ask (i : ℕ) (q : ℤ) (T T' : FanAboveHumpEvenBothTree)
  | pick (d : ℤ) (A B : List (List FanAboveHumpEvenBothStep))
  | stop

/-- Nodes are pairs: other side than at the start or not, column. -/
def fanAboveHumpEvenBothNext : FanAboveHumpEvenBothStep → Bool × ℕ → Bool × ℕ
  | .r, p => (!p.1, p.2)
  | .f, p => (p.1, p.2 + 1)
  | .b, p => (p.1, p.2 - 1)
  | .l, p => (!p.1, p.2)
/-- Place of a side link in the list of the links of a gap and the column before it. -/
def fanAboveHumpEvenBothSide (s : Bool) : ℕ := if s then 2 else 1
/-- Number of the link of a step; `N` is the number of the round trip. -/
def fanAboveHumpEvenBothLink (N : ℕ) : FanAboveHumpEvenBothStep → Bool × ℕ → ℕ
  | .r, p => 3 * p.2
  | .f, p => 3 * p.2 + fanAboveHumpEvenBothSide p.1
  | .b, p => 3 * (p.2 - 1) + fanAboveHumpEvenBothSide p.1
  | .l, _ => N
/-- End of a way. -/
def fanAboveHumpEvenBothEnd : List FanAboveHumpEvenBothStep → Bool × ℕ → Bool × ℕ
  | [], p => p
  | s :: r, p => fanAboveHumpEvenBothEnd r (fanAboveHumpEvenBothNext s p)
/-- Price of a way. -/
noncomputable def fanAboveHumpEvenBothCost (N : ℕ) (W : List ℝ) : List FanAboveHumpEvenBothStep → Bool × ℕ → ℝ
  | [], _ => 0
  | s :: r, p => W.getD (fanAboveHumpEvenBothLink N s p) 0 + fanAboveHumpEvenBothCost N W r (fanAboveHumpEvenBothNext s p)
/-- Add the passages of a way. -/
def fanAboveHumpEvenBothAdd (N : ℕ) : List FanAboveHumpEvenBothStep → Bool × ℕ → List ℕ → List ℕ
  | [], _, P => P
  | s :: r, p, P => fanAboveHumpEvenBothAdd N r (fanAboveHumpEvenBothNext s p) (P.modify (fanAboveHumpEvenBothLink N s p) (· + 1))
/-- All links of the way are in the list. -/
def fanAboveHumpEvenBothIn (N len : ℕ) : List FanAboveHumpEvenBothStep → Bool × ℕ → Bool
  | [], _ => true
  | s :: r, p => decide (fanAboveHumpEvenBothLink N s p < len) && fanAboveHumpEvenBothIn N len r (fanAboveHumpEvenBothNext s p)
/-- Price of the cheapest way. -/
noncomputable def fanAboveHumpEvenBothBest (N : ℕ) (W : List ℝ) (p : Bool × ℕ) : List (List FanAboveHumpEvenBothStep) → ℝ
  | [] => 0
  | [r] => fanAboveHumpEvenBothCost N W r p
  | r :: r' :: A => min (fanAboveHumpEvenBothCost N W r p) (fanAboveHumpEvenBothBest N W p (r' :: A))

/-- **What the rule pays**, with `F` for the future; `Z` are the sizes of the links in units of `S`. -/
noncomputable def fanAboveHumpEvenBothPay (N : ℕ) (Z : List ℤ) (S : ℝ) (F : Bool → ℝ) (W : List ℝ) : FanAboveHumpEvenBothTree → Bool × ℕ → ℝ
  | .go A T, p => fanAboveHumpEvenBothBest N W p A + fanAboveHumpEvenBothPay N Z S F W T (fanAboveHumpEvenBothEnd (A.headD []) p)
  | .ask i q T T', p => if W.getD i 0 ≤ (Z.getD i 0 : ℝ) * q / 20 * S then fanAboveHumpEvenBothPay N Z S F W T p else fanAboveHumpEvenBothPay N Z S F W T' p
  | .pick d A B, p => if fanAboveHumpEvenBothBest N W p A ≤ fanAboveHumpEvenBothBest N W p B + (d : ℝ) * S / 400 then fanAboveHumpEvenBothBest N W p A + F false else fanAboveHumpEvenBothBest N W p B + F true
  | .stop, _ => 0

/-- The compared walks after one more way. -/
def fanAboveHumpEvenBothMore (N : ℕ) (p : Bool × ℕ) (Q : List (List ℕ × ℤ)) (A : List (List FanAboveHumpEvenBothStep)) (d : ℤ) : List (List ℕ × ℤ) :=
  Q.flatMap fun q => A.map fun r => (fanAboveHumpEvenBothAdd N r p q.1, q.2 + d)
/-- **The check of a tree**: `R` are the bounds for the links, `Q` the compared walks; `lp` checks a leaf `pick` (for each side), `ls` a leaf `stop`. -/
def fanAboveHumpEvenBothCheck (N len : ℕ) (lp : List (ℤ × ℤ × ℤ) → Bool → List (List ℕ × ℤ) → Bool) (ls : List (ℤ × ℤ × ℤ) → List (List ℕ × ℤ) → Bool) : FanAboveHumpEvenBothTree → Bool × ℕ → List (ℤ × ℤ × ℤ) → List (List ℕ × ℤ) → Bool
  | .go A T, p, R, Q => (!A.isEmpty && A.all fun r => fanAboveHumpEvenBothIn N len r p) && fanAboveHumpEvenBothCheck N len lp ls T (fanAboveHumpEvenBothEnd (A.headD []) p) R (fanAboveHumpEvenBothMore N p Q A 0)
  | .ask i q T T', p, R, Q => decide (i < R.length) && (fanAboveHumpEvenBothCheck N len lp ls T p (R.modify i fun r => (r.1, r.2.1, q)) Q && fanAboveHumpEvenBothCheck N len lp ls T' p (R.modify i fun r => (r.1, q, r.2.2)) Q)
  | .pick d A B, p, R, Q => ((!A.isEmpty && A.all fun r => fanAboveHumpEvenBothIn N len r p) && (!B.isEmpty && B.all fun r => fanAboveHumpEvenBothIn N len r p)) &&
      (lp R false (fanAboveHumpEvenBothMore N p Q A 0 ++ fanAboveHumpEvenBothMore N p Q B d) && lp R true (fanAboveHumpEvenBothMore N p Q B 0 ++ fanAboveHumpEvenBothMore N p Q A (-d)))
  | .stop, _, R, Q => ls R Q

/-! ### The price of a tree -/

theorem fanAboveHumpEvenBoth_pay_modify : ∀ (W : List ℝ) (P : List ℕ) (i : ℕ), P.length = W.length → i < W.length → Py W (P.modify i (· + 1)) = Py W P + W.getD i 0
  | [], _, i, _, h => by simp at h
  | w :: W, [], _, h, _ => by simp at h
  | w :: W, p :: P, 0, _, _ => by
    simp only [List.modify_zero_cons, fanAboveHumpEvenFarPay, List.getD_cons_zero]
    push_cast; ring
  | w :: W, p :: P, i + 1, h, h' => by
    simp only [List.modify_succ_cons, fanAboveHumpEvenFarPay, List.getD_cons_succ]
    rw [fanAboveHumpEvenBoth_pay_modify W P i (by simpa using h) (by simpa using h')]; ring

theorem fanAboveHumpEvenBoth_add (N : ℕ) (W : List ℝ) : ∀ (r : List FanAboveHumpEvenBothStep) (p : Bool × ℕ) (P : List ℕ), P.length = W.length → fanAboveHumpEvenBothIn N W.length r p = true →
    (fanAboveHumpEvenBothAdd N r p P).length = W.length ∧ Py W (fanAboveHumpEvenBothAdd N r p P) = Py W P + fanAboveHumpEvenBothCost N W r p
  | [], _, P, h, _ => ⟨h, by simp [fanAboveHumpEvenBothAdd, fanAboveHumpEvenBothCost]⟩
  | s :: r, p, P, h, h' => by
    simp only [fanAboveHumpEvenBothIn, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨a, b⟩ := fanAboveHumpEvenBoth_add N W r (fanAboveHumpEvenBothNext s p) (P.modify (fanAboveHumpEvenBothLink N s p) (· + 1)) (by simpa using h) h'.2
    refine ⟨a, ?_⟩
    rw [fanAboveHumpEvenBothAdd, b, fanAboveHumpEvenBoth_pay_modify W P _ h h'.1, fanAboveHumpEvenBothCost]; ring

theorem fanAboveHumpEvenBoth_best_le (N : ℕ) (W : List ℝ) (p : Bool × ℕ) : ∀ (A : List (List FanAboveHumpEvenBothStep)), ∀ r ∈ A, fanAboveHumpEvenBothBest N W p A ≤ fanAboveHumpEvenBothCost N W r p
  | [], r, h => by simp at h
  | [r'], r, h => by rw [List.mem_singleton.1 h]; exact le_rfl
  | r' :: r'' :: A, r, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (fanAboveHumpEvenBoth_best_le N W p (r'' :: A) r h)

theorem fanAboveHumpEvenBoth_best_mem (N : ℕ) (W : List ℝ) (p : Bool × ℕ) : ∀ (A : List (List FanAboveHumpEvenBothStep)), A.isEmpty = false → ∃ r ∈ A, fanAboveHumpEvenBothBest N W p A = fanAboveHumpEvenBothCost N W r p
  | [], h => by simp at h
  | [r'], _ => ⟨r', by simp, rfl⟩
  | r' :: r'' :: A, _ => by
    obtain ⟨r, h1, h2⟩ := fanAboveHumpEvenBoth_best_mem N W p (r'' :: A) rfl
    rcases min_choice (fanAboveHumpEvenBothCost N W r' p) (fanAboveHumpEvenBothBest N W p (r'' :: A)) with h | h
    · exact ⟨r', by simp, h⟩
    · exact ⟨r, List.mem_cons_of_mem _ h1, h.trans h2⟩

theorem fanAboveHumpEvenBoth_best_congr (N : ℕ) (W W' : List ℝ) (p : Bool × ℕ) : ∀ (A : List (List FanAboveHumpEvenBothStep)), (∀ r ∈ A, fanAboveHumpEvenBothCost N W r p = fanAboveHumpEvenBothCost N W' r p) → fanAboveHumpEvenBothBest N W p A = fanAboveHumpEvenBothBest N W' p A
  | [], _ => rfl
  | [r'], h => h r' (by simp)
  | r' :: r'' :: A, h => by
    rw [fanAboveHumpEvenBothBest, fanAboveHumpEvenBothBest, h r' (by simp), fanAboveHumpEvenBoth_best_congr N W W' p (r'' :: A) fun r hr => h r (List.mem_cons_of_mem _ hr)]

/-- The bounds `R` hold for the weights `W`, and the sizes in `R` are `Z`. -/
def FanAboveHumpEvenBothNear (S : ℝ) (Z : List ℤ) (R : List (ℤ × ℤ × ℤ)) (W : List ℝ) : Prop :=
  ∀ i r, R[i]? = some r → r.1 = Z.getD i 0 ∧ (r.1 : ℝ) * r.2.1 / 20 * S ≤ W.getD i 0 ∧ W.getD i 0 ≤ (r.1 : ℝ) * r.2.2 / 20 * S

/-- `V` is at most the price of each compared walk. -/
def FanAboveHumpEvenBothBelow (S : ℝ) (W : List ℝ) (V₀ : ℝ) (Q : List (List ℕ × ℤ)) (V : ℝ) : Prop := ∀ q ∈ Q, q.1.length = W.length ∧ V ≤ V₀ + Py W q.1 + (q.2 : ℝ) * S / 400

theorem fanAboveHumpEvenBoth_near_ask {S : ℝ} {Z : List ℤ} {R : List (ℤ × ℤ × ℤ)} {W : List ℝ} (h : FanAboveHumpEvenBothNear S Z R W) (i : ℕ) (q : ℤ) :
    (W.getD i 0 ≤ (Z.getD i 0 : ℝ) * q / 20 * S → FanAboveHumpEvenBothNear S Z (R.modify i fun r => (r.1, r.2.1, q)) W) ∧
    (¬W.getD i 0 ≤ (Z.getD i 0 : ℝ) * q / 20 * S → FanAboveHumpEvenBothNear S Z (R.modify i fun r => (r.1, q, r.2.2)) W) := by
  constructor <;> intro hq k r hr <;> rw [List.getElem?_modify] at hr <;> obtain ⟨r', h1, rfl⟩ := Option.map_eq_some_iff.1 hr <;> obtain ⟨a, b, c⟩ := h k r' h1 <;>
    by_cases hk : i = k
  · subst hk; simp only [ite_true]; exact ⟨a, b, by rw [a]; exact hq⟩
  · simp only [hk, ite_false]; exact ⟨a, b, c⟩
  · subst hk; simp only [ite_true]; exact ⟨a, by rw [a]; exact (not_le.1 hq).le, c⟩
  · simp only [hk, ite_false]; exact ⟨a, b, c⟩

theorem fanAboveHumpEvenBoth_below_more {S : ℝ} {W : List ℝ} {V₀ V : ℝ} {N : ℕ} {p : Bool × ℕ} {Q : List (List ℕ × ℤ)} {A : List (List FanAboveHumpEvenBothStep)} (h : FanAboveHumpEvenBothBelow S W V₀ Q V) (hA : A.all (fun r => fanAboveHumpEvenBothIn N W.length r p) = true) (d : ℤ) {x : ℝ} (hx : ∀ r ∈ A, x ≤ fanAboveHumpEvenBothCost N W r p + (d : ℝ) * S / 400) :
    FanAboveHumpEvenBothBelow S W V₀ (fanAboveHumpEvenBothMore N p Q A d) (V + x) := by
  intro q hq
  obtain ⟨q', h1, h2⟩ := List.mem_flatMap.1 hq
  obtain ⟨r, h3, rfl⟩ := List.mem_map.1 h2
  obtain ⟨a, b⟩ := h q' h1
  obtain ⟨a', b'⟩ := fanAboveHumpEvenBoth_add N W r p q'.1 a (List.all_eq_true.1 hA r h3)
  refine ⟨a', ?_⟩
  have := hx r h3
  dsimp only
  rw [b']; push_cast
  linear_combination b + this

/-- **A tree that passes the check is good against each tour**, if each leaf is. -/
theorem fanAboveHumpEvenBoth_tree_le {N : ℕ} {Z : List ℤ} {S : ℝ} {F : Bool → ℝ} {W : List ℝ} {V₀ X : ℝ} {lp : List (ℤ × ℤ × ℤ) → Bool → List (List ℕ × ℤ) → Bool} {ls : List (ℤ × ℤ × ℤ) → List (List ℕ × ℤ) → Bool}
    (h1 : ∀ R e Q V, R.length = Z.length → FanAboveHumpEvenBothNear S Z R W → lp R e Q = true → FanAboveHumpEvenBothBelow S W V₀ Q V → V + F e ≤ X) (h2 : ∀ R Q V, R.length = Z.length → FanAboveHumpEvenBothNear S Z R W → ls R Q = true → FanAboveHumpEvenBothBelow S W V₀ Q V → V ≤ X) :
    ∀ T p R Q V, R.length = Z.length → FanAboveHumpEvenBothNear S Z R W → fanAboveHumpEvenBothCheck N W.length lp ls T p R Q = true → FanAboveHumpEvenBothBelow S W V₀ Q V → V + fanAboveHumpEvenBothPay N Z S F W T p ≤ X := by
  intro T
  induction T with
  | go A T ih =>
    intro p R Q V hl hR hC hV
    simp only [fanAboveHumpEvenBothCheck, Bool.and_eq_true] at hC
    have := ih _ R _ _ hl hR hC.2 (fanAboveHumpEvenBoth_below_more hV hC.1.2 0 (x := fanAboveHumpEvenBothBest N W p A) fun r hr => by simpa using fanAboveHumpEvenBoth_best_le N W p A r hr)
    simp only [fanAboveHumpEvenBothPay]; linarith
  | ask i q T T' ih ih' =>
    intro p R Q V hl hR hC hV
    simp only [fanAboveHumpEvenBothCheck, Bool.and_eq_true] at hC
    simp only [fanAboveHumpEvenBothPay]
    split_ifs with c
    · exact ih p _ Q V (by simpa using hl) ((fanAboveHumpEvenBoth_near_ask hR i q).1 c) hC.2.1 hV
    · exact ih' p _ Q V (by simpa using hl) ((fanAboveHumpEvenBoth_near_ask hR i q).2 c) hC.2.2 hV
  | pick d A B =>
    intro p R Q V hl hR hC hV
    simp only [fanAboveHumpEvenBothCheck, Bool.and_eq_true] at hC
    obtain ⟨⟨hA, hB⟩, c1, c2⟩ := hC
    have app : ∀ {Q₁ Q₂ : List (List ℕ × ℤ)} {V}, FanAboveHumpEvenBothBelow S W V₀ Q₁ V → FanAboveHumpEvenBothBelow S W V₀ Q₂ V → FanAboveHumpEvenBothBelow S W V₀ (Q₁ ++ Q₂) V := fun a b q hq => (List.mem_append.1 hq).elim (a q) (b q)
    simp only [fanAboveHumpEvenBothPay]
    split_ifs with c
    · have := h1 R false _ (V + fanAboveHumpEvenBothBest N W p A) hl hR c1 (app (fanAboveHumpEvenBoth_below_more hV hA.2 0 fun r hr => by simpa using fanAboveHumpEvenBoth_best_le N W p A r hr) (fanAboveHumpEvenBoth_below_more hV hB.2 d fun r hr => by linarith [fanAboveHumpEvenBoth_best_le N W p B r hr]))
      linarith
    · have := h1 R true _ (V + fanAboveHumpEvenBothBest N W p B) hl hR c2 (app (fanAboveHumpEvenBoth_below_more hV hB.2 0 fun r hr => by simpa using fanAboveHumpEvenBoth_best_le N W p B r hr) (fanAboveHumpEvenBoth_below_more hV hA.2 (-d) fun r hr => by push_cast; linarith [fanAboveHumpEvenBoth_best_le N W p A r hr]))
      linarith
  | stop =>
    intro p R Q V hl hR hC hV
    simp only [fanAboveHumpEvenBothPay, add_zero]
    exact h2 R Q V hl hR hC hV


/-! ### Trees are online -/

/-- A way that uses known links only: each step begins at a node of `V`; `L` gaps and `M` columns. -/
def fanAboveHumpEvenBothWay (L M : ℕ) (V : List (Bool × ℕ)) : List FanAboveHumpEvenBothStep → Bool × ℕ → Bool
  | [], _ => true
  | s :: r, p => (V.contains p && match s with
      | .r => decide (p.2 < M)
      | .f => decide (p.2 < L)
      | .b => decide (0 < p.2 ∧ p.2 ≤ L)
      | .l => false) && fanAboveHumpEvenBothWay L M V r (fanAboveHumpEvenBothNext s p)
/-- Link `i` is at a visited node. -/
def fanAboveHumpEvenBothSeen (L M : ℕ) (V : List (Bool × ℕ)) (i : ℕ) : Bool :=
  V.any fun v => (decide (i = 3 * v.2 ∧ v.2 < M) || decide (i = 3 * v.2 + fanAboveHumpEvenBothSide v.1 ∧ v.2 < L)) || decide (i = 3 * (v.2 - 1) + fanAboveHumpEvenBothSide v.1 ∧ 0 < v.2 ∧ v.2 ≤ L)
/-- The first `M` columns are visited. -/
def fanAboveHumpEvenBothAll (M : ℕ) (V : List (Bool × ℕ)) : Bool := (List.range M).all fun l => V.contains (false, l) && V.contains (true, l)
/-- **The check that a tree is online**: `V` are the visited nodes, `z`: the round trip is done; `e` is the last node.  `strict`: the other node of the first column is first reached over its rung. -/
def fanAboveHumpEvenBothOnline (L M : ℕ) (strict : Bool) (e : Bool × ℕ) : FanAboveHumpEvenBothTree → Bool × ℕ → List (Bool × ℕ) → Bool → Bool
  | .go A T, p, V, z =>
    if A = [[.l]] then ((decide (p.2 = L ∧ M = L + 1) && !strict) && V.contains p) && fanAboveHumpEvenBothOnline L M strict e T (!p.1, p.2) ((!p.1, p.2) :: V) true
    else ((!A.isEmpty && A.all fun r => (fanAboveHumpEvenBothWay L M V r p && fanAboveHumpEvenBothEnd r p == fanAboveHumpEvenBothEnd (A.headD []) p) && ((!strict || V.contains (true, 0)) || (fanAboveHumpEvenBothEnd r p != (true, 0) || r.getLast? == some .r))) &&
      decide ((fanAboveHumpEvenBothEnd (A.headD []) p).2 < M)) && fanAboveHumpEvenBothOnline L M strict e T (fanAboveHumpEvenBothEnd (A.headD []) p) (fanAboveHumpEvenBothEnd (A.headD []) p :: V) z
  | .ask i _ T T', p, V, z => fanAboveHumpEvenBothSeen L M V i && (fanAboveHumpEvenBothOnline L M strict e T p V z && fanAboveHumpEvenBothOnline L M strict e T' p V z)
  | .pick _ A B, p, V, _ => (decide (0 < L ∧ M = L) && fanAboveHumpEvenBothAll L V) && ((!A.isEmpty && A.all fun r => fanAboveHumpEvenBothWay L M V r p && fanAboveHumpEvenBothEnd r p == (false, L)) && (!B.isEmpty && B.all fun r => fanAboveHumpEvenBothWay L M V r p && fanAboveHumpEvenBothEnd r p == (true, L)))
  | .stop, p, V, z => ((p == e && z) && decide (M = L + 1)) && fanAboveHumpEvenBothAll M V


/-! ### The tables -/

/-- The three columns up to the middle (largest gap behind the middle column). -/
def fanAboveHumpEvenBothMid : FanAboveHumpEvenBothTree :=
  .go [[.f]] (.ask 4 36 (.ask 0 26 (.go [[.f]] (.ask 3 70 (.ask 1 40 (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick 484 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))) (.ask 3 50 (.ask 6 26 (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick (-60) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))) (.go [[.b, .r]] (.ask 5 36 (.go [[.r, .f, .r], [.f]] (.go [[.b, .b], [.b, .r, .b, .r], [.r, .b, .b, .r], [.r, .b, .r, .b]] (.pick 97 [[.r, .f, .r, .f, .r, .f], [.r, .f, .f, .f], [.f, .r, .f, .f], [.f, .f, .r, .f]] [[.r, .f, .r, .f, .f], [.r, .f, .f, .r, .f], [.f, .r, .f, .r, .f], [.f, .f, .f]]))) (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r, .f], [.r, .f, .f, .r], [.f, .r, .f, .r], [.f, .f]] (.pick 592 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))))) (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))))) (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick 296 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))))) (.ask 3 23 (.go [[.f]] (.ask 1 45 (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick 420 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))) (.go [[.b, .r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r, .f], [.r, .f, .f, .r], [.f, .r, .f, .r], [.f, .f]] (.pick 609 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))))) (.ask 0 29 (.go [[.f]] (.ask 1 26 (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick 757 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))) (.ask 3 70 (.ask 1 29 (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick 698 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))) (.ask 3 65 (.ask 1 40 (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick 484 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))) (.ask 3 55 (.ask 6 26 (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick (-60) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))) (.go [[.b, .r]] (.ask 5 40 (.go [[.r, .f, .r], [.f]] (.go [[.b, .b], [.b, .r, .b, .r], [.r, .b, .b, .r], [.r, .b, .r, .b]] (.pick 75 [[.r, .f, .r, .f, .r, .f], [.r, .f, .f, .f], [.f, .r, .f, .f], [.f, .f, .r, .f]] [[.r, .f, .r, .f, .f], [.r, .f, .f, .r, .f], [.f, .r, .f, .r, .f], [.f, .f, .f]]))) (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r, .f], [.r, .f, .f, .r], [.f, .r, .f, .r], [.f, .f]] (.pick 516 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))))) (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))))) (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))))) (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]))))))) (.go [[.f]] (.ask 3 50 (.ask 1 45 (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick (-528) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))) (.go [[.b, .r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r, .f], [.r, .f, .f, .r], [.f, .r, .f, .r], [.f, .f]] (.pick (-612) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]))))) (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick (-1082) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]))))))))) (.ask 4 65 (.ask 3 45 (.go [[.b, .r]] (.go [[.r, .f, .r], [.f]] (.ask 5 55 (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 477 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]]))) (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-996) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]])))))) (.go [[.f]] (.ask 6 50 (.ask 7 36 (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.b], [.r, .b, .r], [.f, .r, .b, .b, .r]] (.ask 6 26 (.pick 670 [[.r, .f, .r, .f, .r, .f], [.r, .f, .f, .f], [.f, .r, .f, .f], [.f, .f, .r, .f]] [[.r, .f, .r, .f, .f], [.r, .f, .f, .r, .f], [.f, .r, .f, .r, .f], [.f, .f, .f]]) (.pick 0 [[.r, .f, .r, .f, .r, .f], [.r, .f, .f, .f], [.f, .r, .f, .f], [.f, .f, .r, .f]] [[.r, .f, .r, .f, .f], [.r, .f, .f, .r, .f], [.f, .r, .f, .r, .f], [.f, .f, .f]]))))) (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick 722 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]))))) (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick (-492) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]))))))) (.go [[.b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-270) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]])))))))
/-- The same, if `s` is in the first of the three columns: the other node of this column is first reached over its rung. -/
def fanAboveHumpEvenBothNear : FanAboveHumpEvenBothTree :=
  .ask 1 60 (.go [[.f]] (.ask 4 36 (.go [[.f]] (.go [[.b, .b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick 420 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]]))))) (.go [[.b, .r]] (.go [[.r, .f, .r], [.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 597 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]]))))))) (.go [[.r]] (.go [[.f]] (.go [[.f]] (.ask 6 65 (.go [[.r]] (.go [[.b], [.r, .b, .b, .r, .f], [.r, .b, .r]] (.ask 8 65 (.ask 8 55 (.ask 8 45 (.ask 6 36 (.pick 0 [[.b, .r, .f, .f, .r, .f], [.r, .f, .r, .f], [.f, .f]] [[.b, .r, .f, .f, .f], [.r, .f, .f], [.f, .r, .f]]) (.ask 4 70 (.ask 8 36 (.ask 4 65 (.ask 6 40 (.pick 0 [[.b, .r, .f, .f, .r, .f], [.r, .f, .r, .f], [.f, .f]] [[.b, .r, .f, .f, .f], [.r, .f, .f], [.f, .r, .f]]) (.pick 5 [[.b, .r, .f, .f, .r, .f], [.r, .f, .r, .f], [.f, .f]] [[.b, .r, .f, .f, .f], [.r, .f, .f], [.f, .r, .f]])) (.pick 0 [[.b, .r, .f, .f, .r, .f], [.r, .f, .r, .f], [.f, .f]] [[.b, .r, .f, .f, .f], [.r, .f, .f], [.f, .r, .f]])) (.pick 0 [[.b, .r, .f, .f, .r, .f], [.r, .f, .r, .f], [.f, .f]] [[.b, .r, .f, .f, .f], [.r, .f, .f], [.f, .r, .f]])) (.pick 0 [[.b, .r, .f, .f, .r, .f], [.r, .f, .r, .f], [.f, .f]] [[.b, .r, .f, .f, .f], [.r, .f, .f], [.f, .r, .f]]))) (.pick 0 [[.b, .r, .f, .f, .r, .f], [.r, .f, .r, .f], [.f, .f]] [[.b, .r, .f, .f, .f], [.r, .f, .f], [.f, .r, .f]])) (.pick 0 [[.b, .r, .f, .f, .r, .f], [.r, .f, .r, .f], [.f, .f]] [[.b, .r, .f, .f, .f], [.r, .f, .f], [.f, .r, .f]])) (.pick 0 [[.b, .r, .f, .f, .r, .f], [.r, .f, .r, .f], [.f, .f]] [[.b, .r, .f, .f, .f], [.r, .f, .f], [.f, .r, .f]])))) (.go [[.b, .b, .r, .f], [.b, .r]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]])))))))
/-- Two columns behind the middle. -/
def fanAboveHumpEvenBothTwo : Bool → FanAboveHumpEvenBothTree
  | false => .go [[.r]] (.ask 1 45 (.ask 0 36 (.ask 2 32 (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .r, .f, .f], [.r, .f]]))) (.go [[.r, .f]] (.go [[.b, .r, .f], [.r]] (.pick 0 [[.b, .r, .f, .f], [.r, .f]] [[.f]])))) (.ask 2 65 (.ask 1 36 (.ask 2 60 (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.ask 3 50 (.pick (-610) [[.f]] [[.b, .r, .f, .f], [.r, .f]]) (.pick 152 [[.f]] [[.b, .r, .f, .f], [.r, .f]])))) (.go [[.r, .f]] (.go [[.b, .r, .f], [.r]] (.pick 75 [[.b, .r, .f, .f], [.r, .f]] [[.f]])))) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .r, .f, .f], [.r, .f]])))) (.go [[.r, .f]] (.go [[.b, .r, .f], [.r]] (.pick 45 [[.b, .r, .f, .f], [.r, .f]] [[.f]]))))) (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .r, .f, .f], [.r, .f]]))))
  | true => .ask 0 29 (.ask 1 32 (.go [[.f]] (.go [[.b, .r]] (.go [[.r, .f, .r], [.f]] (.pick 224 [[.b, .r, .f, .f], [.r, .f]] [[.f]])))) (.go [[.r]] (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .r, .f, .f], [.r, .f]]))))) (.ask 0 45 (.ask 1 45 (.go [[.f]] (.ask 0 40 (.ask 3 26 (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.pick 0 [[.r, .f, .f], [.f, .r, .f]] [[.r, .f, .r, .f], [.f, .f]]))) (.go [[.b, .r]] (.go [[.r, .f, .r], [.f]] (.pick 233 [[.b, .r, .f, .f], [.r, .f]] [[.f]])))) (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.pick 0 [[.r, .f, .f], [.f, .r, .f]] [[.r, .f, .r, .f], [.f, .f]]))))) (.go [[.r]] (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .r, .f, .f], [.r, .f]]))))) (.go [[.f]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.pick 0 [[.r, .f, .f], [.f, .r, .f]] [[.r, .f, .r, .f], [.f, .f]])))))
/-- The last column before `t`, the column of `t` and the round trip behind it; arguments: way to read the ladder, `t` in the last column, `t` on the side where the robot arrives. -/
def fanAboveHumpEvenBothLastOne : Bool → Bool → Bool → FanAboveHumpEvenBothTree
  | false, false, false => .ask 0 70 (.go [[.r]] (.ask 2 45 (.ask 0 36 (.ask 1 50 (.go [[.r, .f]] (.go [[.l]] (.stop))) (.go [[.f]] (.go [[.r]] (.go [[.l]] (.stop))))) (.ask 1 50 (.ask 0 45 (.go [[.r, .f]] (.go [[.l]] (.stop))) (.ask 1 45 (.ask 1 40 (.ask 1 36 (.ask 0 50 (.go [[.r, .f]] (.go [[.l]] (.stop))) (.go [[.f]] (.go [[.r]] (.go [[.l]] (.stop))))) (.go [[.f]] (.go [[.r]] (.go [[.l]] (.stop))))) (.go [[.f]] (.go [[.r]] (.go [[.l]] (.stop))))) (.go [[.f]] (.go [[.r]] (.go [[.l]] (.stop)))))) (.go [[.f]] (.go [[.r]] (.go [[.l]] (.stop)))))) (.ask 1 50 (.go [[.r, .f]] (.go [[.l]] (.stop))) (.go [[.f]] (.go [[.r]] (.go [[.l]] (.stop))))))) (.go [[.f]] (.go [[.l]] (.go [[.b]] (.go [[.f]] (.stop)))))
  | false, false, true => .go [[.r]] (.go [[.f]] (.go [[.l]] (.stop)))
  | false, true, false => .go [[.r]] (.ask 0 38 (.ask 1 48 (.go [[.r, .f]] (.go [[.r]] (.stop))) (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop))))) (.ask 2 62 (.ask 1 38 (.ask 2 54 (.ask 0 43 (.go [[.r, .f]] (.go [[.r]] (.stop))) (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop))))) (.go [[.r, .f]] (.go [[.r]] (.stop)))) (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop))))) (.ask 1 54 (.go [[.r, .f]] (.go [[.r]] (.stop))) (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop)))))))
  | false, true, true => .ask 0 50 (.go [[.r]] (.ask 2 60 (.go [[.f]] (.go [[.r]] (.stop))) (.ask 1 60 (.go [[.r, .f]] (.go [[.r]] (.go [[.r]] (.stop)))) (.go [[.f]] (.go [[.r]] (.stop)))))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.stop))))
  | true, false, false => .ask 0 26 (.go [[.r]] (.go [[.r, .f]] (.go [[.l]] (.stop)))) (.go [[.f]] (.go [[.l]] (.go [[.b]] (.go [[.f]] (.stop)))))
  | true, false, true => .ask 0 40 (.go [[.r]] (.go [[.f]] (.go [[.l]] (.stop)))) (.go [[.f]] (.go [[.r]] (.go [[.b]] (.go [[.f]] (.go [[.l]] (.stop))))))
  | true, true, false => .go [[.f]] (.ask 0 43 (.ask 1 54 (.ask 0 33 (.go [[.b, .r]] (.go [[.f]] (.stop))) (.go [[.r]] (.go [[.b]] (.go [[.f]] (.stop))))) (.go [[.r]] (.go [[.b]] (.go [[.f]] (.stop))))) (.go [[.r]] (.go [[.b]] (.go [[.f]] (.stop)))))
  | true, true, true => .ask 0 36 (.go [[.r]] (.go [[.f]] (.go [[.r]] (.stop)))) (.go [[.f]] (.go [[.r]] (.go [[.b]] (.go [[.f, .r]] (.stop)))))
/-- The same with the last two columns before `t`. -/
def fanAboveHumpEvenBothLastTwo : Bool → Bool → Bool → FanAboveHumpEvenBothTree
  | false, false, false => .ask 1 33 (.go [[.r]] (.ask 2 54 (.ask 0 33 (.go [[.r, .f]] (.ask 3 68 (.go [[.r]] (.ask 5 28 (.go [[.f]] (.go [[.r]] (.go [[.l]] (.stop)))) (.go [[.r, .f]] (.go [[.l]] (.stop))))) (.go [[.f]] (.go [[.l]] (.go [[.b]] (.go [[.f]] (.stop))))))) (.go [[.f]] (.go [[.r]] (.go [[.f]] (.go [[.l]] (.stop)))))) (.ask 0 62 (.go [[.r, .f]] (.ask 3 54 (.go [[.r]] (.ask 5 43 (.go [[.f]] (.go [[.r]] (.go [[.l]] (.stop)))) (.go [[.r, .f]] (.go [[.l]] (.stop))))) (.go [[.f]] (.go [[.l]] (.go [[.b]] (.go [[.f]] (.stop))))))) (.go [[.f]] (.go [[.r]] (.go [[.f]] (.go [[.l]] (.stop)))))))) (.go [[.r]] (.ask 0 48 (.ask 2 62 (.go [[.f]] (.go [[.r]] (.go [[.f]] (.go [[.l]] (.stop))))) (.go [[.r, .f]] (.go [[.r]] (.ask 5 43 (.go [[.f]] (.go [[.r]] (.go [[.l]] (.stop)))) (.go [[.r, .f]] (.go [[.l]] (.stop))))))) (.go [[.f]] (.go [[.r]] (.go [[.f]] (.go [[.l]] (.stop)))))))
  | false, false, true => .ask 1 33 (.go [[.r]] (.ask 0 43 (.ask 2 33 (.go [[.f]] (.go [[.r]] (.ask 4 33 (.go [[.f]] (.go [[.r]] (.go [[.l]] (.stop)))) (.go [[.r, .f]] (.go [[.l]] (.stop)))))) (.go [[.r, .f]] (.go [[.r]] (.go [[.f]] (.go [[.l]] (.stop)))))) (.ask 2 62 (.go [[.f]] (.go [[.r]] (.ask 4 33 (.go [[.f]] (.go [[.r]] (.go [[.l]] (.stop)))) (.go [[.r, .f]] (.go [[.l]] (.stop)))))) (.go [[.r, .f]] (.go [[.r]] (.go [[.f]] (.go [[.l]] (.stop)))))))) (.go [[.r]] (.ask 0 54 (.ask 2 62 (.go [[.f]] (.go [[.r]] (.ask 4 33 (.go [[.f]] (.go [[.r]] (.go [[.l]] (.stop)))) (.go [[.r, .f]] (.go [[.l]] (.stop)))))) (.go [[.r, .f]] (.go [[.r]] (.go [[.f]] (.go [[.l]] (.stop)))))) (.go [[.f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.go [[.l]] (.stop))))))))
  | false, true, false => .go [[.r]] (.ask 1 62 (.ask 2 62 (.ask 1 43 (.ask 0 33 (.ask 2 33 (.go [[.f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.stop))))) (.go [[.r, .f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop))))))) (.ask 1 33 (.ask 0 62 (.ask 2 54 (.go [[.f]] (.go [[.r]] (.ask 4 62 (.go [[.f]] (.go [[.r]] (.stop))) (.go [[.r, .f]] (.go [[.r]] (.go [[.r]] (.stop))))))) (.go [[.r, .f]] (.go [[.r]] (.ask 5 62 (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop)))) (.go [[.r, .f]] (.go [[.r]] (.stop))))))) (.go [[.f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.stop)))))) (.go [[.f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.stop))))))) (.go [[.f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.stop)))))) (.ask 0 54 (.go [[.r, .f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop)))))) (.go [[.f]] (.go [[.r]] (.ask 1 54 (.ask 4 62 (.go [[.f]] (.go [[.r]] (.stop))) (.go [[.r, .f]] (.go [[.r]] (.go [[.r]] (.stop))))) (.go [[.f]] (.go [[.r]] (.stop)))))))) (.go [[.f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.stop))))))
  | false, true, true => .ask 1 33 (.go [[.r]] (.ask 0 43 (.ask 2 33 (.go [[.f]] (.go [[.r]] (.ask 4 43 (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop)))) (.go [[.r, .f]] (.go [[.r]] (.stop)))))) (.go [[.r, .f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.stop)))))) (.ask 2 62 (.go [[.f]] (.go [[.r]] (.ask 4 43 (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop)))) (.go [[.r, .f]] (.go [[.r]] (.stop)))))) (.go [[.r, .f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.stop)))))))) (.go [[.r]] (.ask 0 54 (.ask 2 62 (.go [[.f]] (.go [[.r]] (.ask 4 43 (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop)))) (.go [[.r, .f]] (.go [[.r]] (.stop)))))) (.go [[.r, .f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.stop)))))) (.go [[.f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop))))))))
  | true, false, false => .ask 0 29 (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.l]] (.go [[.b]] (.ask 3 40 (.go [[.r, .f]] (.stop)) (.go [[.f, .r]] (.stop)))))))) (.go [[.f]] (.go [[.f]] (.go [[.l]] (.go [[.b]] (.go [[.b]] (.go [[.f, .f]] (.stop)))))))
  | true, false, true => .ask 0 32 (.go [[.r]] (.go [[.f]] (.ask 3 36 (.go [[.r]] (.go [[.r, .f]] (.go [[.l]] (.stop)))) (.go [[.f]] (.go [[.l]] (.go [[.b]] (.go [[.f]] (.stop)))))))) (.go [[.f]] (.go [[.r]] (.go [[.b]] (.go [[.f, .f]] (.go [[.l]] (.stop))))))
  | true, true, false => .ask 0 32 (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.r]] (.go [[.b]] (.ask 3 40 (.go [[.r, .f]] (.stop)) (.go [[.f, .r]] (.stop)))))))) (.go [[.f]] (.go [[.f]] (.go [[.r]] (.go [[.b]] (.go [[.b]] (.go [[.f, .f]] (.stop)))))))
  | true, true, true => .ask 0 32 (.go [[.r]] (.go [[.f]] (.go [[.f]] (.ask 3 65 (.go [[.b, .r]] (.go [[.f]] (.stop))) (.go [[.r]] (.go [[.b]] (.go [[.f]] (.stop)))))))) (.go [[.f]] (.go [[.r]] (.go [[.b]] (.go [[.f, .f]] (.go [[.r]] (.stop))))))

/-- Bound for the past behind the middle, in units of `1/400` of the size of the column where the robot arrives, for each way to read the ladder: parity of the last gap on this side, and whether the sides are joined. -/
def fanAboveHumpEvenBothPhi : Bool → Bool → Bool → ℤ
  | false, false, false => 463
  | false, false, true => -1182
  | false, true, false => 184
  | false, true, true => -2613
  | true, false, false => -40
  | true, false, true => -1350
  | true, true, false => 188
  | true, true, true => -1692
/-- Bound for the past at `s`, if `s` is not in the first column (largest gap behind the middle column). -/
def fanAboveHumpEvenBothBegin : Bool → Bool → ℤ
  | false, false => -1160
  | false, true => -970
  | true, false => -810
  | true, true => -2140

/-- All bounds before a test: weights between the size and `15/4` times the size. -/
def fanAboveHumpEvenBothFull (Z : List ℤ) : List (ℤ × ℤ × ℤ) := Z.map fun z => (z, 20, 75)
/-- Sizes of the links of the three columns up to the middle. -/
def fanAboveHumpEvenBothSizeMid : List ℤ := [1, 1, 1, 2, 2, 2, 4, 4, 4]
/-- Sizes of the links of two columns behind the middle. -/
def fanAboveHumpEvenBothSizeTwo (t : Bool) : List ℤ := if t then [4, 2, 2, 2, 1, 1] else [4, 4, 4, 2, 2, 2]
/-- Sizes of the links of the last column before `t` and of the rung of `t`. -/
def fanAboveHumpEvenBothSizeOne (t : Bool) : List ℤ := if t then [2, 1, 1, 1] else [2, 2, 2, 1]

/-- Leaf of a window: the walk goes on on the side `e`, where the past must be within `D`, `k` times. -/
def fanAboveHumpEvenBothLeaf (Φ : Bool → Bool → ℤ) (L : ℕ) (k : ℤ) (D : Bool → Bool → ℤ) (R : List (ℤ × ℤ × ℤ)) (e : Bool) (Q : List (List ℕ × ℤ)) : Bool :=
  fanAboveHumpEvenFarGood Φ L R (fun f g J => -(k * D (if e then g else f) J)) Q
/-- Bound for the rung of `t` (used `p` times) and all links behind it; `z`: `t` is in the last column, `o`: `t` is on the side where the robot started. -/
def fanAboveHumpEvenBothClose (t z o : Bool) (l h : ℤ) (p : ℕ) : Bool → Bool → Bool → ℤ := fun f _ J =>
  [0, 1, 2].foldr (fun k x => if z && (fanAboveHumpAllOdd (f.toNat + k + o.toNat) || !(decide (0 < k) || J)) then x
    else max (fanAboveHumpEvenFarEx l h p k + if z then 0 else 5 * Rc t (fanAboveHumpAllOdd (f.toNat + k + o.toNat)) (decide (0 < k) || J)) x) (-1000000)
/-- Leaf at `t`: the round trip is used once (not at all if `t` is in the last column). -/
def fanAboveHumpEvenBothLast (t z o : Bool) (Φ : Bool → Bool → ℤ) (L : ℕ) (R : List (ℤ × ℤ × ℤ)) (Q : List (List ℕ × ℤ)) : Bool :=
  Q.any fun p => (decide (p.1.length = 3 * (L + 1) + 2 ∧ p.1.getD (3 * (L + 1) + 1) 0 = if z then 0 else 1)) &&
    fanAboveHumpEvenFarGood Φ L (R.take (3 * (L + 1))) (fanAboveHumpEvenBothClose t z o (R.getD (3 * (L + 1)) 0).2.1 (R.getD (3 * (L + 1)) 0).2.2 (p.1.getD (3 * (L + 1)) 0)) [(p.1.take (3 * (L + 1)), p.2)]

local notation "Dv" => fanAboveHumpEvenBothPhi

/-- The check of a window of `L + 1` columns. -/
def fanAboveHumpEvenBothWindow (Φ : Bool → Bool → ℤ) (L : ℕ) (k : ℤ) (D : Bool → Bool → ℤ) (Z : List ℤ) (strict : Bool) (T : FanAboveHumpEvenBothTree) : Bool :=
  fanAboveHumpEvenBothCheck 0 (3 * (L + 1)) (fanAboveHumpEvenBothLeaf Φ L k D) (fun _ _ => false) T (false, 0) (fanAboveHumpEvenBothFull Z) [(List.replicate (3 * (L + 1)) 0, 0)] &&
    fanAboveHumpEvenBothOnline (L + 1) (L + 1) strict (false, 0) T (false, 0) [(false, 0)] false
/-- The check of the end: `L + 1` columns, the column of `t` and the round trip. -/
def fanAboveHumpEvenBothEnding (t z o : Bool) (Φ : Bool → Bool → ℤ) (L : ℕ) (Z : List ℤ) (T : FanAboveHumpEvenBothTree) : Bool :=
  fanAboveHumpEvenBothCheck (3 * (L + 1) + 1) (3 * (L + 1) + 2) (fun _ _ _ => false) (fanAboveHumpEvenBothLast t z o Φ L) T (false, 0) (fanAboveHumpEvenBothFull Z) [(List.replicate (3 * (L + 1) + 2) 0, 0)] &&
    fanAboveHumpEvenBothOnline (L + 1) (L + 2) false (!o, L + 1) T (false, 0) [(false, 0)] z

theorem fanAboveHumpEvenBoth_good_near : fanAboveHumpEvenBothWindow fanAboveHumpEvenBothBegin 2 2 (Dv false) fanAboveHumpEvenBothSizeMid true fanAboveHumpEvenBothNear = true := by decide +kernel
theorem fanAboveHumpEvenBoth_good_two : ∀ t, fanAboveHumpEvenBothWindow (fun o J => 4 * Dv t o J) 1 1 (Dv t) (fanAboveHumpEvenBothSizeTwo t) false (fanAboveHumpEvenBothTwo t) = true := by decide +kernel
theorem fanAboveHumpEvenBoth_good_one : ∀ t z o, fanAboveHumpEvenBothEnding t z o (fun o J => 2 * Dv t o J) 0 (fanAboveHumpEvenBothSizeOne t) (fanAboveHumpEvenBothLastOne t z o) = true := by decide +kernel

theorem fanAboveHumpEvenBoth_good_mid : fanAboveHumpEvenBothWindow (Ph false) 2 2 (Dv false) fanAboveHumpEvenBothSizeMid false fanAboveHumpEvenBothMid = true := by decide +kernel

theorem fanAboveHumpEvenBoth_good_last_two : ∀ t z o, fanAboveHumpEvenBothEnding t z o (fun o J => 4 * Dv t o J) 1 (fanAboveHumpEvenBothSizeTwo t ++ [1]) (fanAboveHumpEvenBothLastTwo t z o) = true := by decide +kernel

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {K : ℕ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} {b b' : Bool} {x y : ℕ} {t : Bool} {q : V}

/-- The node of a pair, if the robot started at the side `a` of column `j`. -/
def fanAboveHumpEvenBothNode (c : Bool → ℕ → V) (a : Bool) (j : ℕ) (p : Bool × ℕ) : V := c (xor p.1 a) (j + p.2)
/-- The list `W w` holds the weights of the links of these columns, and of the round trip. -/
structure FanAboveHumpEvenBothWeights (c : Bool → ℕ → V) (K : ℕ) (a : Bool) (j L M N : ℕ) (W : (Sym2 V → ℝ) → List ℝ) : Prop where
  rung : ∀ w l, l < M → (W w).getD (3 * l) 0 = rungsRung c w (j + l)
  side : ∀ w l s, l < L → (W w).getD (3 * l + fanAboveHumpEvenBothSide s) 0 = rungsSide c w (xor s a) (j + l)
  round : M = L + 1 → ∀ w, (W w).getD N 0 = Beh K (rungsRung c w) (rungsSide c w) (j + L)

section
variable {a : Bool} {j L M N : ℕ} {W : (Sym2 V → ℝ) → List ℝ}
local notation "Nd" => fanAboveHumpEvenBothNode c a j

theorem fanAboveHumpEvenBoth_hop (H : RungsLadder G B K c) (I : FanAboveHumpEvenBothWeights c K a j L M N W) (hL : j + L ≤ K) (hM : j + M ≤ K + 1) {s : FanAboveHumpEvenBothStep} {p : Bool × ℕ} (hp : (match s with
      | .r => decide (p.2 < M)
      | .f => decide (p.2 < L)
      | .b => decide (0 < p.2 ∧ p.2 ≤ L)
      | .l => false) = true) :
    BranchLink G B (Nd p) (Nd (fanAboveHumpEvenBothNext s p)) ∧ (∀ w, (W w).getD (fanAboveHumpEvenBothLink N s p) 0 = w s(Nd p, Nd (fanAboveHumpEvenBothNext s p))) ∧ j + (fanAboveHumpEvenBothNext s p).2 ≤ K := by
  obtain ⟨e, l⟩ := p
  cases s with
  | r =>
    have hp : l < M := by simpa using hp
    have k : Nd (fanAboveHumpEvenBothNext .r (e, l)) = c (!(xor e a)) (j + l) := by simp [fanAboveHumpEvenBothNode, fanAboveHumpEvenBothNext]
    rw [k]
    exact ⟨H.rung _ (by omega), fun w => (I.rung w l hp).trans (rungs_rung (c := c) w _ _).symm, by simp only [fanAboveHumpEvenBothNext]; omega⟩
  | f =>
    have hp : l < L := by simpa using hp
    exact ⟨H.side _ (by omega), fun w => I.side w l e hp, by simp only [fanAboveHumpEvenBothNext]; omega⟩
  | b =>
    have hp : 0 < l ∧ l ≤ L := by simpa using hp
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    exact ⟨looks_symm (H.side _ (show j + l < K by omega)), fun w => (I.side w l e (by omega)).trans (fanAboveHumpEvenFar_side_back w _ _).symm, by simp only [fanAboveHumpEvenBothNext]; omega⟩
  | l => simp at hp

theorem fanAboveHumpEvenBoth_way_walk (H : RungsLadder G B K c) (I : FanAboveHumpEvenBothWeights c K a j L M N W) (hL : j + L ≤ K) (hM : j + M ≤ K + 1) {S : List (Bool × ℕ)} : ∀ (r : List FanAboveHumpEvenBothStep) (p : Bool × ℕ), j + p.2 ≤ K → fanAboveHumpEvenBothWay L M S r p = true →
    ∃ l, LooksWay G B (Nd p) (Nd (fanAboveHumpEvenBothEnd r p)) l ∧ ∀ w, walkWeight w l = fanAboveHumpEvenBothCost N (W w) r p
  | [], p, hp, _ => ⟨[Nd p], ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node _ hp⟩, fun w => by simp [walkWeight, fanAboveHumpEvenBothCost]⟩
  | s :: r, p, _, h => by
    simp only [fanAboveHumpEvenBothWay, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := fanAboveHumpEvenBoth_hop H I hL hM h.1.2
    obtain ⟨l, l1, l2⟩ := fanAboveHumpEvenBoth_way_walk H I hL hM r _ h3 h.2
    obtain ⟨l', k1, k2, -, -⟩ := fanAboveHumpEvenFar_cons h1 l1
    exact ⟨l', k1, fun w => by rw [k2, l2, fanAboveHumpEvenBothCost, h2 w]⟩

theorem fanAboveHumpEvenBoth_way_known (H : RungsLadder G B K c) (I : FanAboveHumpEvenBothWeights c K a j L M N W) (hL : j + L ≤ K) (hM : j + M ≤ K + 1) {S : List (Bool × ℕ)} {w ν : Sym2 V → ℝ} (hw : ∀ e, (∃ z ∈ S, Nd z ∈ e) → w e = ν e) : ∀ (r : List FanAboveHumpEvenBothStep) (p : Bool × ℕ), fanAboveHumpEvenBothWay L M S r p = true →
    fanAboveHumpEvenBothCost N (W w) r p = fanAboveHumpEvenBothCost N (W ν) r p
  | [], _, _ => rfl
  | s :: r, p, h => by
    simp only [fanAboveHumpEvenBothWay, Bool.and_eq_true] at h
    obtain ⟨-, h2, -⟩ := fanAboveHumpEvenBoth_hop H I hL hM h.1.2
    rw [fanAboveHumpEvenBothCost, fanAboveHumpEvenBothCost, h2, h2, fanAboveHumpEvenBoth_way_known H I hL hM hw r _ h.2, hw _ ⟨p, by simpa using h.1.1, by simp⟩]

theorem fanAboveHumpEvenBoth_seen (H : RungsLadder G B K c) (I : FanAboveHumpEvenBothWeights c K a j L M N W) (hL : j + L ≤ K) (hM : j + M ≤ K + 1) {S : List (Bool × ℕ)} {w ν : Sym2 V → ℝ} (hw : ∀ e, (∃ z ∈ S, Nd z ∈ e) → w e = ν e) {i : ℕ} (hi : fanAboveHumpEvenBothSeen L M S i = true) :
    (W w).getD i 0 = (W ν).getD i 0 := by
  obtain ⟨p, hp, h⟩ := List.any_eq_true.1 hi
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  have key : ∀ s : FanAboveHumpEvenBothStep, (match s with
      | .r => decide (p.2 < M)
      | .f => decide (p.2 < L)
      | .b => decide (0 < p.2 ∧ p.2 ≤ L)
      | .l => false) = true → (W w).getD (fanAboveHumpEvenBothLink N s p) 0 = (W ν).getD (fanAboveHumpEvenBothLink N s p) 0 := fun s hs => by
    obtain ⟨-, h2, -⟩ := fanAboveHumpEvenBoth_hop H I hL hM hs
    rw [h2, h2, hw _ ⟨p, hp, by simp⟩]
  rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩
  · exact key .r (by simpa using h)
  · exact key .f (by simpa using h)
  · exact key .b (by simpa using h)

theorem fanAboveHumpEvenBoth_end_append : ∀ (r r' : List FanAboveHumpEvenBothStep) (p : Bool × ℕ), fanAboveHumpEvenBothEnd (r ++ r') p = fanAboveHumpEvenBothEnd r' (fanAboveHumpEvenBothEnd r p)
  | [], _, _ => rfl
  | s :: r, r', p => by simp only [List.cons_append, fanAboveHumpEvenBothEnd, fanAboveHumpEvenBoth_end_append r r']
theorem fanAboveHumpEvenBoth_cost_append (N : ℕ) (W : List ℝ) : ∀ (r r' : List FanAboveHumpEvenBothStep) (p : Bool × ℕ), fanAboveHumpEvenBothCost N W (r ++ r') p = fanAboveHumpEvenBothCost N W r p + fanAboveHumpEvenBothCost N W r' (fanAboveHumpEvenBothEnd r p)
  | [], _, _ => by simp [fanAboveHumpEvenBothCost, fanAboveHumpEvenBothEnd]
  | s :: r, r', p => by simp only [List.cons_append, fanAboveHumpEvenBothCost, fanAboveHumpEvenBothEnd, fanAboveHumpEvenBoth_cost_append N W r r']; ring
theorem fanAboveHumpEvenBoth_way_append (L M : ℕ) (S : List (Bool × ℕ)) : ∀ (r r' : List FanAboveHumpEvenBothStep) (p : Bool × ℕ), fanAboveHumpEvenBothWay L M S (r ++ r') p = true → fanAboveHumpEvenBothWay L M S r p = true ∧ fanAboveHumpEvenBothWay L M S r' (fanAboveHumpEvenBothEnd r p) = true
  | [], _, _, h => ⟨rfl, h⟩
  | s :: r, r', p, h => by
    simp only [List.cons_append, fanAboveHumpEvenBothWay, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := fanAboveHumpEvenBoth_way_append L M S r r' _ h.2
    exact ⟨by simp only [fanAboveHumpEvenBothWay, Bool.and_eq_true]; exact ⟨h.1, h1⟩, h2⟩

/-- The nodes that are still to be visited; `l` is the walk that takes the place of the first rung. -/
def FanAboveHumpEvenBothRest (c : Bool → ℕ → V) (K : ℕ) (a : Bool) (j M : ℕ) (strict : Bool) (l : List V) (S : List (Bool × ℕ)) (z : Bool) (v : V) : Prop :=
  (∃ p : Bool × ℕ, p.2 < M ∧ p ∉ S ∧ v = fanAboveHumpEvenBothNode c a j p) ∨ (strict = true ∧ (true, 0) ∉ S ∧ v ∈ l) ∨ (z = false ∧ FanAboveHumpEvenFrom c K (j + M) v)

theorem fanAboveHumpEvenBoth_all {S : List (Bool × ℕ)} (h : fanAboveHumpEvenBothAll M S = true) (p : Bool × ℕ) (hp : p.2 < M) : p ∈ S := by
  have := List.all_eq_true.1 h p.2 (List.mem_range.2 hp)
  simp only [Bool.and_eq_true, List.contains_iff_mem] at this
  obtain ⟨e, l⟩ := p
  cases e
  exacts [this.1, this.2]

open Classical in
/-- **A tree that passes the check is an online plan.** -/
theorem fanAboveHumpEvenBoth_tree_plan (H : RungsLadder G B K c) (I : FanAboveHumpEvenBothWeights c K a j L M N W) (hL : j + L ≤ K) (hM : j + M ≤ K + 1) {strict : Bool} {l : List V} {C : (Sym2 V → ℝ) → ℝ} (l1 : LooksWay G B (c a j) (c (!a) j) l) (l2 : ∀ w, walkWeight w l = C w)
    {e : Bool × ℕ} {Z : List ℤ} {S : ℝ} {F : Bool → (Sym2 V → ℝ) → ℝ} (hF : M = L → ∀ s, FanAboveHumpEvenFarAlone G B K c q (j + L) (xor s a) (F s)) (he : M = L + 1 → q = Nd e) :
    ∀ T p U z (Kn : (Sym2 V → ℝ) → Prop) (ν : Sym2 V → ℝ), j + p.2 ≤ K → (∀ w, Kn w → ∀ e, (∃ z ∈ U, Nd z ∈ e) → w e = ν e) → fanAboveHumpEvenBothOnline L M strict e T p U z = true →
      FanAboveEndPlan G B Kn (Nd p) q (FanAboveHumpEvenBothRest c K a j M strict l U z) fun w => fanAboveHumpEvenBothPay N Z S (fun s => F s w) (W w) T p + if strict = true ∧ (true, 0) ∉ U then C w - rungsRung c w j else 0 := by
  -- what is known after a walk
  have know : ∀ {U : List (Bool × ℕ)} {Kn : (Sym2 V → ℝ) → Prop} {ν μ : Sym2 V → ℝ} {k : List V} {p : Bool × ℕ}, (∀ w, Kn w → ∀ e, (∃ z ∈ U, Nd z ∈ e) → w e = ν e) → Nd p ∈ k →
      ∃ ν' : Sym2 V → ℝ, ∀ w, (Kn w ∧ ∀ e, (∃ x ∈ k, x ∈ e) → w e = μ e) → ∀ e, (∃ z ∈ p :: U, Nd z ∈ e) → w e = ν' e := by
    intro U Kn ν μ k p hν hk
    by_cases h : ∃ w₀, Kn w₀ ∧ ∀ e, (∃ x ∈ k, x ∈ e) → w₀ e = μ e
    · obtain ⟨w₀, a1, a2⟩ := h
      refine ⟨w₀, fun w hw e ⟨z, hz, hze⟩ => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact (hw.2 e ⟨_, hk, hze⟩).trans (a2 e ⟨_, hk, hze⟩).symm
      · exact (hν w hw.1 e ⟨z, hz, hze⟩).trans (hν w₀ a1 e ⟨z, hz, hze⟩).symm
    · exact ⟨ν, fun w hw => absurd ⟨w, hw⟩ h⟩
  intro T
  induction T with
  | go A T ih =>
    intro p U z Kn ν hp hν hC
    unfold fanAboveHumpEvenBothOnline at hC
    split_ifs at hC with hA
    · subst hA
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hC
      obtain ⟨⟨⟨⟨hpL, hM'⟩, hs⟩, hpU⟩, hT⟩ := hC
      subst hs
      obtain ⟨k, k1, k2, k3⟩ := fanAboveHumpTwo_round_walk H hL (xor p.1 a)
      have e1 : Nd p = c (xor p.1 a) (j + L) := by simp only [fanAboveHumpEvenBothNode, hpL]
      have e2 : Nd (!p.1, p.2) = c (!(xor p.1 a)) (j + L) := by simp [fanAboveHumpEvenBothNode, hpL]
      rw [← e1, ← e2] at k1
      refine fanAboveEnd_after k1 (fun μ => ?_) (U₁ := FanAboveHumpEvenBothRest c K a j M false l ((!p.1, p.2) :: U) true) fun v hv => ?_
      · obtain ⟨ν', hν'⟩ := know (μ := μ) hν (fanAboveHumpEvenFar_ends k1).2
        refine (ih (!p.1, p.2) _ _ _ ν' hp hν' hT).mono (fun _ h => h) (fun _ h => h) fun w _ => ?_
        simp only [fanAboveHumpEvenBothPay, fanAboveHumpEvenBothBest, fanAboveHumpEvenBothCost, fanAboveHumpEvenBothLink, fanAboveHumpEvenBothEnd, fanAboveHumpEvenBothNext, List.headD_cons, Bool.false_eq_true, false_and, ite_false]
        rw [k2, I.round hM' w]; linarith
      · rcases hv with ⟨p', h1, h2, rfl⟩ | ⟨h, -⟩ | ⟨-, e', i, h1, h2, rfl⟩
        · by_cases hh : p' = (!p.1, p.2)
          · subst hh; exact Or.inl (fanAboveHumpEvenFar_ends k1).2
          · exact Or.inr (Or.inl ⟨p', h1, by simp [hh, h2], rfl⟩)
        · simp at h
        · exact Or.inl (k3 e' i (by omega) h2)
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hC
      obtain ⟨⟨⟨hA0, hA1⟩, hEM⟩, hT⟩ := hC
      have hA1 := List.all_eq_true.1 hA1
      simp only [Bool.and_eq_true, beq_iff_eq] at hA1
      set g := fanAboveHumpEvenBothEnd (A.headD []) p with hg
      have hgK : j + g.2 ≤ K := by omega
      obtain ⟨r, hr, hb⟩ := fanAboveHumpEvenBoth_best_mem N (W ν) p A hA0
      obtain ⟨⟨w1, w2⟩, w3⟩ := hA1 r hr
      have cost : ∀ w, Kn w → fanAboveHumpEvenBothBest N (W w) p A = fanAboveHumpEvenBothCost N (W w) r p := fun w hw => by
        rw [fanAboveHumpEvenBoth_best_congr N (W w) (W ν) p A fun r' hr' => fanAboveHumpEvenBoth_way_known H I hL hM (hν w hw) r' p (hA1 r' hr').1.1, hb, fanAboveHumpEvenBoth_way_known H I hL hM (hν w hw) r p w1]
      by_cases sp : strict = true ∧ (true, 0) ∉ U ∧ g = (true, 0)
      · obtain ⟨s1, s2, s3⟩ := sp
        subst s1
        have last : r.getLast? = some .r := by
          simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq, beq_iff_eq] at w3
          rcases w3 with w3 | w3 | w3
          exacts [absurd w3 s2, absurd (w2.trans s3) w3, w3]
        obtain ⟨r', rfl⟩ : ∃ r', r = r' ++ [.r] := by
          obtain ⟨h1, h2⟩ := List.getLast?_eq_some_iff.1 last
          exact ⟨h1, h2⟩
        have e0 : fanAboveHumpEvenBothEnd r' p = (false, 0) := by
          rw [fanAboveHumpEvenBoth_end_append, s3] at w2
          simp only [fanAboveHumpEvenBothEnd, fanAboveHumpEvenBothNext, Prod.mk.injEq, Bool.not_eq_true'] at w2
          exact Prod.ext w2.1 w2.2
        obtain ⟨k, k1, k2⟩ := fanAboveHumpEvenBoth_way_walk H I hL hM r' p hp (fanAboveHumpEvenBoth_way_append L M U r' [.r] p w1).1
        rw [e0] at k1
        have n0 : Nd (false, 0) = c a j := by simp [fanAboveHumpEvenBothNode]
        have n1 : Nd g = c (!a) j := by rw [s3]; simp [fanAboveHumpEvenBothNode]
        rw [n0] at k1
        obtain ⟨k', o1, o2, o3⟩ := longRungs_glue k1 l1
        rw [← n1] at o1
        refine fanAboveEnd_after o1 (fun μ => ?_) (U₁ := FanAboveHumpEvenBothRest c K a j M true l (g :: U) z) fun v hv => ?_
        · obtain ⟨ν', hν'⟩ := know (μ := μ) hν (fanAboveHumpEvenFar_ends o1).2
          refine (ih g _ _ _ ν' hgK hν' hT).mono (fun _ h => h) (fun _ h => h) fun w hw => ?_
          simp only [fanAboveHumpEvenBothPay, ← hg]
          rw [cost w hw.1, o2, k2, l2, fanAboveHumpEvenBoth_cost_append, e0, ite_eq_right (by simp [s3]), ite_eq_left (by simp [s2])]
          simp only [fanAboveHumpEvenBothCost, fanAboveHumpEvenBothLink]
          rw [I.rung w 0 (by omega)]; simp only [add_zero]; linarith
        · rcases hv with ⟨p', h1, h2, rfl⟩ | ⟨-, h1, h2⟩ | h
          · by_cases hh : p' = g
            · subst hh; exact Or.inl (fanAboveHumpEvenFar_ends o1).2
            · exact Or.inr (Or.inl ⟨p', h1, by simp [hh, h2], rfl⟩)
          · exact Or.inl ((o3 _).2 (Or.inr h2))
          · exact Or.inr (Or.inr (Or.inr h))
      · obtain ⟨k, k1, k2⟩ := fanAboveHumpEvenBoth_way_walk H I hL hM r p hp w1
        rw [w2] at k1
        have same : (strict = true ∧ (true, 0) ∉ g :: U) ↔ (strict = true ∧ (true, 0) ∉ U) := by
          constructor
          · exact fun h => ⟨h.1, fun h' => h.2 (List.mem_cons_of_mem _ h')⟩
          · exact fun h => ⟨h.1, fun h' => (List.mem_cons.1 h').elim (fun h' => sp ⟨h.1, h.2, h'.symm⟩) h.2⟩
        refine fanAboveEnd_after k1 (fun μ => ?_) (U₁ := FanAboveHumpEvenBothRest c K a j M strict l (g :: U) z) fun v hv => ?_
        · obtain ⟨ν', hν'⟩ := know (μ := μ) hν (fanAboveHumpEvenFar_ends k1).2
          refine (ih g _ _ _ ν' hgK hν' hT).mono (fun _ h => h) (fun _ h => h) fun w hw => ?_
          simp only [fanAboveHumpEvenBothPay, ← hg, same]
          rw [cost w hw.1, k2]; linarith
        · rcases hv with ⟨p', h1, h2, rfl⟩ | ⟨h0, h1, h2⟩ | h
          · by_cases hh : p' = g
            · subst hh; exact Or.inl (fanAboveHumpEvenFar_ends k1).2
            · exact Or.inr (Or.inl ⟨p', h1, by simp [hh, h2], rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h0, (same.2 ⟨h0, h1⟩).2, h2⟩))
          · exact Or.inr (Or.inr (Or.inr h))
  | ask i q' T T' ih ih' =>
    intro p U z Kn ν hp hν hC
    simp only [fanAboveHumpEvenBothOnline, Bool.and_eq_true] at hC
    have s := fun w hw => fanAboveHumpEvenBoth_seen H I hL hM (hν w hw) hC.1
    by_cases hi : (W ν).getD i 0 ≤ (Z.getD i 0 : ℝ) * q' / 20 * S
    · refine (ih p U z Kn ν hp hν hC.2.1).mono (fun _ h => h) (fun _ h => h) fun w hw => ?_
      simp only [fanAboveHumpEvenBothPay]
      rw [ite_eq_left (show (W w).getD i 0 ≤ _ by rw [s w hw]; exact hi)]
    · refine (ih' p U z Kn ν hp hν hC.2.2).mono (fun _ h => h) (fun _ h => h) fun w hw => ?_
      simp only [fanAboveHumpEvenBothPay]
      rw [ite_eq_right (show ¬(W w).getD i 0 ≤ _ by rw [s w hw]; exact hi)]
  | pick d A B' =>
    intro p U z Kn ν hp hν hC
    simp only [fanAboveHumpEvenBothOnline, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hC
    obtain ⟨⟨⟨L0, rfl⟩, hall⟩, ⟨a0, a1⟩, b0, b1⟩ := hC
    have a1 := List.all_eq_true.1 a1
    have b1 := List.all_eq_true.1 b1
    simp only [Bool.and_eq_true, beq_iff_eq] at a1 b1
    have t0 : (true, 0) ∈ U := fanAboveHumpEvenBoth_all hall _ L0
    have cA := fun w hw => fanAboveHumpEvenBoth_best_congr N (W w) (W ν) p A fun r' hr' => fanAboveHumpEvenBoth_way_known H I hL hM (hν w hw) r' p (a1 r' hr').1
    have cB := fun w hw => fanAboveHumpEvenBoth_best_congr N (W w) (W ν) p B' fun r' hr' => fanAboveHumpEvenBoth_way_known H I hL hM (hν w hw) r' p (b1 r' hr').1
    have go : ∀ (s : Bool) (r : List FanAboveHumpEvenBothStep), fanAboveHumpEvenBothWay M M U r p = true → fanAboveHumpEvenBothEnd r p = (s, M) → FanAboveEndPlan G B Kn (Nd p) q (FanAboveHumpEvenBothRest c K a j M strict l U z) fun w => fanAboveHumpEvenBothCost N (W w) r p + F s w := by
      intro s r r1 r2
      obtain ⟨k, k1, k2⟩ := fanAboveHumpEvenBoth_way_walk H I hL hM r p hp r1
      rw [r2] at k1
      refine fanAboveEnd_after k1 (fun μ => ((hF rfl s).mono (fun _ _ => trivial) (fun _ h => h) fun w _ => ?_)) fun v hv => ?_
      · rw [k2]; linarith
      · rcases hv with ⟨p', h1, h2, -⟩ | ⟨-, h1, -⟩ | ⟨-, h⟩
        · exact absurd (fanAboveHumpEvenBoth_all hall _ h1) h2
        · exact absurd t0 h1
        · rcases fanAboveHumpEvenFar_split (xor s a) h with rfl | h
          exacts [Or.inl (fanAboveHumpEvenFar_ends k1).2, Or.inr h]
    by_cases hi : fanAboveHumpEvenBothBest N (W ν) p A ≤ fanAboveHumpEvenBothBest N (W ν) p B' + (d : ℝ) * S / 400
    · obtain ⟨r, hr, hb⟩ := fanAboveHumpEvenBoth_best_mem N (W ν) p A a0
      refine (go false r (a1 r hr).1 (a1 r hr).2).mono (fun _ h => h) (fun _ h => h) fun w hw => ?_
      simp only [fanAboveHumpEvenBothPay]
      rw [cA w hw, cB w hw, ite_eq_left hi, hb, ite_eq_right (by simp [t0]), fanAboveHumpEvenBoth_way_known H I hL hM (hν w hw) r p (a1 r hr).1]; linarith
    · obtain ⟨r, hr, hb⟩ := fanAboveHumpEvenBoth_best_mem N (W ν) p B' b0
      refine (go true r (b1 r hr).1 (b1 r hr).2).mono (fun _ h => h) (fun _ h => h) fun w hw => ?_
      simp only [fanAboveHumpEvenBothPay]
      rw [cA w hw, cB w hw, ite_eq_right hi, hb, ite_eq_right (by simp [t0]), fanAboveHumpEvenBoth_way_known H I hL hM (hν w hw) r p (b1 r hr).1]; linarith
  | stop =>
    intro p U z Kn ν hp hν hC
    simp only [fanAboveHumpEvenBothOnline, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hC
    obtain ⟨⟨⟨rfl, rfl⟩, M0⟩, hall⟩ := hC
    subst M0
    have t0 : (true, 0) ∈ U := fanAboveHumpEvenBoth_all hall _ (Nat.succ_pos L)
    rw [he rfl]
    refine fanAboveEnd_fixed (L := [Nd p]) ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node _ hp⟩ (fun v hv => ?_) fun w _ => ?_
    · rcases hv with ⟨p', h1, h2, -⟩ | ⟨-, h1, -⟩ | ⟨h, -⟩
      · exact absurd (fanAboveHumpEvenBoth_all hall _ h1) h2
      · exact absurd t0 h1
      · simp at h
    · simp [fanAboveHumpEvenBothPay, t0, walkWeight]

end


/-! ### Windows and ends against a tour -/

local notation "Ru" => rungsRung c w
local notation "Si" => rungsSide c w
local notation "Gn" => fanAboveHumpEvenGone c w m n
local notation "Ah" => fanAboveHumpEvenAhead c w K m n
local notation "Lk" => fanAboveHumpEvenFarLinks

theorem fanAboveHumpEvenBoth_near_full {S : ℝ} : ∀ {Z : List ℤ} {W : List ℝ}, FanAboveHumpEvenFarNear S (fanAboveHumpEvenBothFull Z) W → FanAboveHumpEvenBothNear S Z (fanAboveHumpEvenBothFull Z) W := by
  intro Z W h i r hr
  obtain ⟨l, h⟩ := List.forall₂_iff_get.1 h
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 hr
  have := h i hi (by omega)
  simp only [List.get_eq_getElem, e] at this
  have hz : i < Z.length := by simpa [fanAboveHumpEvenBothFull] using hi
  refine ⟨?_, ?_⟩
  · rw [← e]; simp [fanAboveHumpEvenBothFull, List.getD_eq_getElem?_getD, hz]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < W.length)]; exact this

theorem fanAboveHumpEvenBoth_near_far {S : ℝ} {Z : List ℤ} {R : List (ℤ × ℤ × ℤ)} {W : List ℝ} (hl : R.length = W.length) (h : FanAboveHumpEvenBothNear S Z R W) : FanAboveHumpEvenFarNear S R W := by
  refine List.forall₂_iff_get.2 ⟨hl, fun i h1 h2 => ?_⟩
  have := (h i _ (List.getElem?_eq_getElem h1)).2
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at this

theorem fanAboveHumpEvenBoth_pay_zero : ∀ (W : List ℝ) (k : ℕ), Py W (List.replicate k 0) = 0
  | [], _ => by simp [fanAboveHumpEvenFarPay]
  | _ :: _, 0 => by simp [fanAboveHumpEvenFarPay]
  | w :: W, k + 1 => by simp [fanAboveHumpEvenFarPay, List.replicate_succ, fanAboveHumpEvenBoth_pay_zero W k]

theorem fanAboveHumpEvenBoth_pay_append : ∀ (W W' : List ℝ) (P P' : List ℕ), P.length = W.length → Py (W ++ W') (P ++ P') = Py W P + Py W' P'
  | [], W', [], P', _ => by simp [fanAboveHumpEvenFarPay]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | w :: W, W', p :: P, P', h => by
    simp only [List.cons_append, fanAboveHumpEvenFarPay]
    rw [fanAboveHumpEvenBoth_pay_append W W' P P' (by simpa using h)]; ring

theorem fanAboveHumpEvenBoth_links_length (a : Bool) : ∀ L j, (Lk c w a L j).length = 3 * (L + 1)
  | 0, _ => rfl
  | L + 1, j => by simp only [fanAboveHumpEvenFarLinks, List.length_cons, fanAboveHumpEvenBoth_links_length a L (j + 1)]; ring

/-- **A window against a tour.** -/
theorem fanAboveHumpEvenBoth_window_le {Φ D : Bool → Bool → ℤ} {L : ℕ} {k : ℤ} {Z : List ℤ} {strict : Bool} {T : FanAboveHumpEvenBothTree} (good : fanAboveHumpEvenBothWindow Φ L k D Z strict T = true) (hZ : Z.length = 3 * (L + 1))
    (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hy : y ≤ K) {a : Bool} {j : ℕ} (hx : x ≤ j) (hj : j + L + 1 < y) {S S' U X : ℝ} (S0 : 0 ≤ S) (hS : S' = k * S)
    (near : FanAboveHumpEvenFarNear S (fanAboveHumpEvenBothFull Z) (Lk c w a L j)) (past : FanAboveHumpEvenFarPast c w m n Φ S a j U) {F : Bool → ℝ} (hF : ∀ e U, FanAboveHumpEvenFarPast c w m n D S' (xor e a) (j + L + 1) U → U + F e ≤ X) :
    U + fanAboveHumpEvenBothPay 0 Z S F (Lk c w a L j) T (false, 0) ≤ X := by
  have len := fanAboveHumpEvenBoth_links_length (c := c) (w := w) a L j
  refine fanAboveHumpEvenBoth_tree_le (V₀ := U) (lp := fanAboveHumpEvenBothLeaf Φ L k D) (ls := fun _ _ => false) (fun R e Q U' hl hR hC hQ => ?_) (fun _ _ _ _ _ h _ => by simp at h) T (false, 0) (fanAboveHumpEvenBothFull Z) [(List.replicate (3 * (L + 1)) 0, 0)] U (by simp [fanAboveHumpEvenBothFull])
    (fanAboveHumpEvenBoth_near_full near) (by rw [len]; exact ((Bool.and_eq_true _ _).mp good).1) (fun q hq => by rw [List.mem_singleton.1 hq]; exact ⟨by simp [len], by simp [fanAboveHumpEvenBoth_pay_zero]⟩)
  obtain ⟨J, q1, q2⟩ := fanAboveHumpEvenFar_price hC u n2 m2 hy hx (by omega) S0 (fanAboveHumpEvenBoth_near_far (by omega) hR) past fun p hp => (hQ p hp).2
  refine hF e U' ⟨J, q1, ?_⟩
  have h1 := fanAboveHumpAll_par u (xor e a) (j + L)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h1
  rw [fanAboveHumpAll_odd (show (n (j + L + 1) + m (xor e a) (j + L + 1)) % 2 = m (xor e a) (j + L) % 2 by omega), hS]
  have q3 : (if e then fanAboveHumpAllOdd (m (!a) (j + L)) else fanAboveHumpAllOdd (m a (j + L))) = fanAboveHumpAllOdd (m (xor e a) (j + L)) := by cases e <;> simp
  rw [q3] at q2
  push_cast at q2
  linear_combination q2

theorem fanAboveHumpEvenBoth_foldr_ge (g : ℕ → Bool) (v : ℕ → ℤ) (c : ℤ) {k : ℕ} (hg : g k = false) : ∀ l : List ℕ, k ∈ l → v k ≤ l.foldr (fun k x => if g k then x else max (v k) x) c
  | [], h => by simp at h
  | k' :: l, h => by
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · rw [hg]; exact le_max_left _ _
    · have ih := fanAboveHumpEvenBoth_foldr_ge g v c hg l h
      split_ifs
      exacts [ih, ih.trans (le_max_right _ _)]

theorem fanAboveHumpEvenBoth_close_ge (t z o : Bool) (l h : ℤ) (p f k : ℕ) (g J : Bool) (hk : k ≤ 2) (ok : z = true → fanAboveHumpAllOdd (f + k + o.toNat) = false ∧ (decide (0 < k) || J) = true) :
    fanAboveHumpEvenFarEx l h p k + (if z then 0 else 5 * Rc t (fanAboveHumpAllOdd (f + k + o.toNat)) (decide (0 < k) || J)) ≤ fanAboveHumpEvenBothClose t z o l h p (fanAboveHumpAllOdd f) g J := by
  have e : fanAboveHumpAllOdd ((fanAboveHumpAllOdd f).toNat + k + o.toNat) = fanAboveHumpAllOdd (f + k + o.toNat) := fanAboveHumpAll_odd (by
    unfold fanAboveHumpAllOdd
    rcases Nat.mod_two_eq_zero_or_one f with e | e <;> simp [e] <;> omega)
  rw [← e]
  refine fanAboveHumpEvenBoth_foldr_ge (fun k => z && (fanAboveHumpAllOdd ((fanAboveHumpAllOdd f).toNat + k + o.toNat) || !(decide (0 < k) || J)))
    (fun k => fanAboveHumpEvenFarEx l h p k + if z then 0 else 5 * Rc t (fanAboveHumpAllOdd ((fanAboveHumpAllOdd f).toNat + k + o.toNat)) (decide (0 < k) || J)) (-1000000) ?_ [0, 1, 2] (fanAboveHumpEvenFar_three hk)
  rw [e]
  cases z with
  | false => rfl
  | true => obtain ⟨a1, a2⟩ := ok rfl; rw [a1, a2]; rfl

/-- **The end against a tour**: the last columns before `t`, the column of `t` and the round trip. -/
theorem fanAboveHumpEvenBoth_ending_le {Φ : Bool → Bool → ℤ} {L : ℕ} {Z : List ℤ} {T : FanAboveHumpEvenBothTree} {a : Bool} {j : ℕ} (good : fanAboveHumpEvenBothEnding t (decide (y = K)) (a == b') Φ L Z T = true) (hZ : Z.length = 3 * (L + 1) + 1) (hZ1 : Z.getD (3 * (L + 1)) 0 = 1) (h : FanAboveHumpAllNear t K c w)
    (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hy : y ≤ K) (hx : x ≤ j) (hj : y = j + L + 1) (hK : K ≤ 2 * y) {U : ℝ}
    (near : FanAboveHumpEvenFarNear (2 ^ (K - y)) (fanAboveHumpEvenBothFull Z) (Lk c w a L j ++ [Ru y])) (past : FanAboveHumpEvenFarPast c w m n Φ (2 ^ (K - y)) a j U) :
    U + fanAboveHumpEvenBothPay (3 * (L + 1) + 1) Z (2 ^ (K - y)) (fun _ => 0) (Lk c w a L j ++ [Ru y] ++ [Beh K (Ru) (Si) y]) T (false, 0) ≤ 39 / 20 * fanStatesCost K c w m n := by
  have len := fanAboveHumpEvenBoth_links_length (c := c) (w := w) a L j
  have S0 : (0 : ℝ) ≤ 2 ^ (K - y) := by positivity
  set S : ℝ := 2 ^ (K - y) with hS
  have near' : ∀ {R}, R.length = Z.length → FanAboveHumpEvenBothNear S Z R (Lk c w a L j ++ [Ru y] ++ [Beh K (Ru) (Si) y]) → FanAboveHumpEvenBothNear S Z R (Lk c w a L j ++ [Ru y]) := fun {R} hl hR i r hr => by
    have hi := (List.getElem?_eq_some_iff.1 hr).1
    have := hR i r hr
    rwa [List.getD_append _ _ _ _ (by simp [len]; omega)] at this
  have near0 : FanAboveHumpEvenBothNear S Z (fanAboveHumpEvenBothFull Z) (Lk c w a L j ++ [Ru y] ++ [Beh K (Ru) (Si) y]) := fun i r hr => by
    have hi := (List.getElem?_eq_some_iff.1 hr).1
    rw [List.getD_append _ _ _ _ (by simp [fanAboveHumpEvenBothFull] at hi; simp [len]; omega)]
    exact fanAboveHumpEvenBoth_near_full near i r hr
  refine fanAboveHumpEvenBoth_tree_le (V₀ := U) (lp := fun _ _ _ => false) (ls := fanAboveHumpEvenBothLast t (decide (y = K)) (a == b') Φ L) (fun _ _ _ _ _ _ h _ => by simp at h) (fun R Q U' hl hR hC hQ => ?_) T (false, 0) (fanAboveHumpEvenBothFull Z) [(List.replicate (3 * (L + 1) + 2) 0, 0)] U (by simp [fanAboveHumpEvenBothFull])
    near0 (by rw [show (Lk c w a L j ++ [Ru y] ++ [Beh K (Ru) (Si) y]).length = 3 * (L + 1) + 2 by simp [len]]; exact ((Bool.and_eq_true _ _).mp good).1) (fun q hq => by rw [List.mem_singleton.1 hq]; exact ⟨by simp [len], by simp [fanAboveHumpEvenBoth_pay_zero]⟩)
  obtain ⟨⟨P, d⟩, hP, hC⟩ := List.any_eq_true.1 hC
  obtain ⟨hC, hG⟩ := (Bool.and_eq_true _ _).mp hC
  obtain ⟨lP, hv⟩ := of_decide_eq_true hC
  dsimp only at lP hv hG
  obtain ⟨P₁, p, v, rfl, l1⟩ : ∃ P₁ p v, P = P₁ ++ [p, v] ∧ P₁.length = 3 * (L + 1) := by
    obtain ⟨p, v, e⟩ := List.length_eq_two.1 (show (P.drop (3 * (L + 1))).length = 2 by rw [List.length_drop]; omega)
    exact ⟨P.take (3 * (L + 1)), p, v, by rw [← e, List.take_append_drop], by rw [List.length_take]; omega⟩
  have g1 : (P₁ ++ [p, v]).getD (3 * (L + 1)) 0 = p := by rw [← l1, List.getD_append_right _ _ _ _ le_rfl]; simp
  have g2 : (P₁ ++ [p, v]).getD (3 * (L + 1) + 1) 0 = v := by rw [← l1, List.getD_append_right _ _ _ _ (Nat.le_succ _)]; simp
  rw [g2] at hv
  rw [g1, ← l1, List.take_left] at hG
  have hQ' := (hQ _ hP).2
  rw [List.append_assoc, fanAboveHumpEvenBoth_pay_append _ _ _ _ (l1.trans len.symm)] at hQ'
  simp only [List.singleton_append, fanAboveHumpEvenFarPay, add_zero] at hQ'
  have nR := fanAboveHumpEvenBoth_near_far (by simp [len]; omega) (near' hl hR)
  obtain ⟨rr, hr⟩ : ∃ rr, R[3 * (L + 1)]? = some rr := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have nr := hR _ _ hr
  rw [List.append_assoc, ← len, List.getD_append_right _ _ _ _ le_rfl, len] at nr
  simp only [Nat.sub_self, List.singleton_append, List.getD_cons_zero] at nr
  have hR3 : R.getD (3 * (L + 1)) 0 = rr := by rw [List.getD_eq_getElem?_getD, hr]; rfl
  rw [l1, hR3] at hG
  have nT : FanAboveHumpEvenFarNear S (R.take (3 * (L + 1))) (Lk c w a L j) := by
    have := List.forall₂_take (3 * (L + 1)) nR
    rwa [← len, List.take_left, len] at this
  subst hj
  obtain ⟨J, q1, q2⟩ := fanAboveHumpEvenFar_price hG u n2 m2 hy hx (by omega) S0 nT past (W' := U' - p * Ru (j + L + 1) - v * Beh K (Ru) (Si) (j + L + 1)) (fun q hq => by
    rw [List.mem_singleton.1 hq]; dsimp only; linarith)
  have rr1 : rr.1 = 1 := nr.1.trans hZ1
  rw [rr1] at nr
  push_cast at nr
  have h0 := fanAboveHumpAll_par u a (j + L)
  have eo : (if a = b' ∧ j + L + 1 = j + L + 1 then 1 else 0) = (a == b').toNat := by cases a <;> cases b' <;> simp
  rw [ite_eq_right (by omega), eo] at h0
  have lk := fanAboveHumpEvenFar_link (S := S) (r := 1) (l := rr.2.1) (h := rr.2.2) (w := Ru (j + L + 1)) p (n (j + L + 1)) rfl rfl nr.2.1 nr.2.2
  have od : fanAboveHumpAllOdd (m a (j + L) + n (j + L + 1) + (a == b').toNat) = fanAboveHumpAllOdd (m a (j + L + 1)) := fanAboveHumpAll_odd (by omega)
  rw [fanAboveHumpEven_cost (show j + L + 1 ≤ K by omega)]
  by_cases hyK : j + L + 1 = K
  · have mK : m a (j + L + 1) = 0 := by
      by_contra h
      have := u.inside.1 a _ h
      omega
    have wh := fanAboveHumpAll_whole u
    rw [← hyK, q1] at wh
    have ge := fanAboveHumpEvenBoth_close_ge t (decide (j + L + 1 = K)) (a == b') rr.2.1 rr.2.2 p (m a (j + L)) (n (j + L + 1)) (fanAboveHumpAllOdd (m (!a) (j + L))) J (n2 _) fun _ => ⟨by rw [od, mK]; rfl, wh⟩
    have ge' := mul_le_mul_of_nonneg_right (Int.cast_le (R := ℝ).2 ge) S0
    have ah : Ah (j + L + 1) = 0 := by rw [hyK]; exact fanAboveHumpEven_ahead_last
    simp only [hyK, decide_true, ite_true, add_zero] at ge' hv q2
    simp only [hyK] at lk hQ' ah q2 ge' ⊢
    rw [ah]
    rw [hv] at q2
    push_cast at ge' q2 lk ⊢
    linear_combination q2 + lk + ge' / 400
  · have ge := fanAboveHumpEvenBoth_close_ge t (decide (j + L + 1 = K)) (a == b') rr.2.1 rr.2.2 p (m a (j + L)) (n (j + L + 1)) (fanAboveHumpAllOdd (m (!a) (j + L))) J (n2 _) fun h => absurd (of_decide_eq_true h) hyK
    have ge' := mul_le_mul_of_nonneg_right (Int.cast_le (R := ℝ).2 ge) S0
    have rt := fanAboveHumpEven_right h u n2 m2 (by omega) a (K - (j + L + 1) - 1) (j + L + 1) (by omega) le_rfl hK
    rw [q1, show fanAboveHumpAllSize K (j + L + 1) = 2 ^ (K - (j + L + 1)) by simp only [fanAboveHumpAllSize, show min (j + L + 1) (K - (j + L + 1)) = K - (j + L + 1) by omega]] at rt
    rw [od] at ge'
    simp only [hyK, decide_false, Bool.false_eq_true, ite_false] at ge' hv q2
    rw [hv] at q2
    push_cast at ge' q2 lk rt ⊢
    rw [← hS] at rt
    linear_combination q2 + lk + ge' / 400 + rt


/-! ### Sizes behind the middle -/

theorem fanAboveHumpEvenBoth_near_rung (h : FanAboveHumpAllNear t K c w) {i : ℕ} (h1 : K ≤ 2 * i) (h2 : i ≤ K) : (2 : ℝ) ^ (K - i) ≤ Ru i ∧ Ru i ≤ 15 / 4 * 2 ^ (K - i) := by
  have k := h.1 i h2
  rw [show fanAboveHumpAllSize K i = 2 ^ (K - i) by simp only [fanAboveHumpAllSize, show min i (K - i) = K - i by omega]] at k
  push_cast at k
  exact k

theorem fanAboveHumpEvenBoth_near_side (h : FanAboveHumpAllNear t K c w) (a : Bool) {i : ℕ} (h1 : K ≤ 2 * i) (h2 : i < K) : (if t then 1 else 2) * (2 : ℝ) ^ (K - (i + 1)) ≤ Si a i ∧ Si a i ≤ 15 / 4 * ((if t then 1 else 2) * 2 ^ (K - (i + 1))) := by
  have k := h.2 a i h2
  rw [show fanAboveHumpAllGap t K i = (if t then 1 else 2) * 2 ^ (K - (i + 1)) by
    cases t
    · simp only [fanAboveHumpAllGap, fanAboveHumpAllSize, Bool.false_eq_true, ite_false, show min i (K - i) = K - (i + 1) + 1 by omega, pow_succ']
    · simp only [fanAboveHumpAllGap, fanAboveHumpAllSize, ite_true, show min (i + 1) (K - (i + 1)) = K - (i + 1) by omega, one_mul]] at k
  cases t <;> push_cast at k <;> simpa using k

theorem fanAboveHumpEvenBoth_near_two (h : FanAboveHumpAllNear t K c w) (a : Bool) {j : ℕ} (h1 : K ≤ 2 * j) (h2 : j + 2 ≤ K) : FanAboveHumpEvenFarNear (2 ^ (K - (j + 2))) (fanAboveHumpEvenBothFull (fanAboveHumpEvenBothSizeTwo t)) (Lk c w a 1 j) := by
  have p1 : (2 : ℝ) ^ (K - (j + 1)) = 2 * 2 ^ (K - (j + 2)) := by rw [← pow_succ']; congr 1; omega
  have p0 : (2 : ℝ) ^ (K - j) = 4 * 2 ^ (K - (j + 2)) := by rw [show K - j = K - (j + 2) + 2 by omega, pow_add]; ring
  have r0 := fanAboveHumpEvenBoth_near_rung h h1 (by omega)
  have r1 := fanAboveHumpEvenBoth_near_rung h (i := j + 1) (by omega) (by omega)
  have a0 := fun a => fanAboveHumpEvenBoth_near_side h a h1 (by omega)
  have a1 := fun a => fanAboveHumpEvenBoth_near_side h a (i := j + 1) (by omega) (by omega)
  rw [p0] at r0
  rw [p1] at r1
  simp only [p1] at a0
  simp only [add_assoc, Nat.reduceAdd] at a1
  cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true, one_mul] at a0 a1 <;>
  refine .cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ .nil))))) <;> push_cast <;>
  linarith [r0.1, r0.2, r1.1, r1.2, (a0 a).1, (a0 a).2, (a0 !a).1, (a0 !a).2, (a1 a).1, (a1 a).2, (a1 !a).1, (a1 !a).2]

theorem fanAboveHumpEvenBoth_near_one (h : FanAboveHumpAllNear t K c w) (a : Bool) {j : ℕ} (h1 : K ≤ 2 * j) (h2 : j + 1 ≤ K) : FanAboveHumpEvenFarNear (2 ^ (K - (j + 1))) (fanAboveHumpEvenBothFull (fanAboveHumpEvenBothSizeOne t)) (Lk c w a 0 j ++ [Ru (j + 1)]) := by
  have p0 : (2 : ℝ) ^ (K - j) = 2 * 2 ^ (K - (j + 1)) := by rw [← pow_succ']; congr 1; omega
  have r0 := fanAboveHumpEvenBoth_near_rung h h1 (by omega)
  have r1 := fanAboveHumpEvenBoth_near_rung h (i := j + 1) (by omega) (by omega)
  have a0 := fun a => fanAboveHumpEvenBoth_near_side h a h1 (by omega)
  rw [p0] at r0
  cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true, one_mul] at a0 <;>
  refine .cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ .nil))) <;> push_cast <;>
  linarith [r0.1, r0.2, r1.1, r1.2, (a0 a).1, (a0 a).2, (a0 !a).1, (a0 !a).2]

theorem fanAboveHumpEvenBoth_near_last_two (h : FanAboveHumpAllNear t K c w) (a : Bool) {j : ℕ} (h1 : K ≤ 2 * j) (h2 : j + 2 ≤ K) : FanAboveHumpEvenFarNear (2 ^ (K - (j + 2))) (fanAboveHumpEvenBothFull (fanAboveHumpEvenBothSizeTwo t ++ [1])) (Lk c w a 1 j ++ [Ru (j + 2)]) := by
  have r := fanAboveHumpEvenBoth_near_rung h (i := j + 2) (by omega) h2
  rw [fanAboveHumpEvenBothFull, List.map_append]
  refine List.rel_append (fanAboveHumpEvenBoth_near_two h a h1 h2) (.cons ⟨?_, ?_⟩ .nil) <;> push_cast <;> linarith [r.1, r.2]

theorem fanAboveHumpEvenBoth_near_mid {i : ℕ} (h : FanAboveHumpAllNear false K c w) (hK : K = 2 * (i + 2)) (a : Bool) : FanAboveHumpEvenFarNear (2 ^ i) (fanAboveHumpEvenBothFull fanAboveHumpEvenBothSizeMid) (Lk c w a 2 i) := by
  have r1 := fanAboveHumpEvenFar_near_rung h (i := i + 1) (by omega)
  have r2 := fanAboveHumpEvenFar_near_rung h (i := i + 2) (by omega)
  have a1 := fanAboveHumpEvenFar_near_side h a (i := i + 1) (by omega)
  have p1 : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := pow_succ' _ _
  have p2 : (2 : ℝ) ^ (i + 2) = 4 * 2 ^ i := by rw [pow_add]; ring
  simp only [Bool.false_eq_true, ite_false, one_mul, p1] at a1 r1
  rw [p2] at r2
  exact fanAboveHumpEvenFar_end_near h hK a (r := 20) (r' := 75) (l := 20) (l' := 75) (z := 20) (z' := 75) (by push_cast; linarith [r1.1]) (by push_cast; linarith [r1.2]) (by push_cast; linarith [a1.1]) (by push_cast; linarith [a1.2]) (by push_cast; linarith [r2.1]) (by push_cast; linarith [r2.2])

/-! ### The rule behind the middle -/

/-- **What the robot pays** from the side `a` of column `j` behind the middle, all earlier columns finished, if `t` is `d` columns farther on: windows of two columns, then the last one or two columns. -/
noncomputable def fanAboveHumpEvenBothRule (c : Bool → ℕ → V) (K : ℕ) (t b' : Bool) (w : Sym2 V → ℝ) : ℕ → ℕ → Bool → ℝ
  | 0, _, _ => 0
  | 1, j, a => fanAboveHumpEvenBothPay 4 (fanAboveHumpEvenBothSizeOne t) (2 ^ (K - (j + 1))) (fun _ => 0) (Lk c w a 0 j ++ [rungsRung c w (j + 1)] ++ [Beh K (rungsRung c w) (rungsSide c w) (j + 1)]) (fanAboveHumpEvenBothLastOne t (decide (j + 1 = K)) (a == b')) (false, 0)
  | 2, j, a => fanAboveHumpEvenBothPay 7 (fanAboveHumpEvenBothSizeTwo t ++ [1]) (2 ^ (K - (j + 2))) (fun _ => 0) (Lk c w a 1 j ++ [rungsRung c w (j + 2)] ++ [Beh K (rungsRung c w) (rungsSide c w) (j + 2)]) (fanAboveHumpEvenBothLastTwo t (decide (j + 2 = K)) (a == b')) (false, 0)
  | d + 3, j, a => fanAboveHumpEvenBothPay 0 (fanAboveHumpEvenBothSizeTwo t) (2 ^ (K - (j + 2))) (fun e => fanAboveHumpEvenBothRule c K t b' w (d + 1) (j + 2) (xor e a)) (Lk c w a 1 j) (fanAboveHumpEvenBothTwo t) (false, 0)

/-- **What the robot pays for the three columns up to the middle and all that follows**; `T` is the tree for them, `t` is `r + 4` columns farther on. -/
noncomputable def fanAboveHumpEvenBothFirst (c : Bool → ℕ → V) (K : ℕ) (b' : Bool) (T : FanAboveHumpEvenBothTree) (r : ℕ) (w : Sym2 V → ℝ) (j : ℕ) (a : Bool) : ℝ :=
  fanAboveHumpEvenBothPay 0 fanAboveHumpEvenBothSizeMid (2 ^ j) (fun e => fanAboveHumpEvenBothRule c K false b' w (r + 1) (j + 3) (xor e a)) (Lk c w a 2 j) T (false, 0)

/-- Another unit. -/
theorem fanAboveHumpEvenBoth_past_scale {Φ Ψ : Bool → Bool → ℤ} {S S' : ℝ} {k : ℤ} {a : Bool} {j : ℕ} {U : ℝ} (S0 : 0 ≤ S') (hS : S = k * S') (hΦ : ∀ o J, k * Φ o J ≤ Ψ o J) (past : FanAboveHumpEvenFarPast c w m n Φ S a j U) : FanAboveHumpEvenFarPast c w m n Ψ S' a j U := by
  obtain ⟨J, q1, q2⟩ := past
  refine ⟨J, q1, q2.trans ?_⟩
  have := mul_le_mul_of_nonneg_right (Int.cast_le (R := ℝ).2 (hΦ (fanAboveHumpAllOdd (n j + m a j)) J)) S0
  rw [hS]; push_cast at this; linarith

/-- **The rule behind the middle against a tour.** -/
theorem fanAboveHumpEvenBoth_rule_le (h : FanAboveHumpAllNear t K c w) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hy : y ≤ K) :
    ∀ d j a U, j + d = y → 1 ≤ d → K ≤ 2 * j → x ≤ j → FanAboveHumpEvenFarPast c w m n (Dv t) (2 ^ (K - j)) a j U → U + fanAboveHumpEvenBothRule c K t b' w d j a ≤ 39 / 20 * fanStatesCost K c w m n
  | 0, _, _, _, _, h, _, _, _ => by omega
  | 1, j, a, U, hj, _, hK, hx, past => by
    subst hj
    exact fanAboveHumpEvenBoth_ending_le (L := 0) (fanAboveHumpEvenBoth_good_one t _ _) (by cases t <;> rfl) (by cases t <;> rfl) h u n2 m2 hy hx rfl (by omega) (fanAboveHumpEvenBoth_near_one h a hK hy)
      (fanAboveHumpEvenBoth_past_scale (k := 2) (by positivity) (by push_cast; rw [← pow_succ']; congr 1; omega) (fun _ _ => le_rfl) past)
  | 2, j, a, U, hj, _, hK, hx, past => by
    subst hj
    exact fanAboveHumpEvenBoth_ending_le (L := 1) (fanAboveHumpEvenBoth_good_last_two t _ _) (by cases t <;> rfl) (by cases t <;> rfl) h u n2 m2 hy hx rfl (by omega) (fanAboveHumpEvenBoth_near_last_two h a hK hy)
      (fanAboveHumpEvenBoth_past_scale (k := 4) (by positivity) (by push_cast; rw [show K - j = K - (j + 2) + 2 by omega, pow_add]; ring) (fun _ _ => le_rfl) past)
  | d + 3, j, a, U, hj, _, hK, hx, past =>
    fanAboveHumpEvenBoth_window_le (L := 1) (k := 1) (S' := 2 ^ (K - (j + 2))) (fanAboveHumpEvenBoth_good_two t) (by cases t <;> rfl) u n2 m2 hy hx (by omega) (by positivity) (by push_cast; ring) (fanAboveHumpEvenBoth_near_two h a hK (by omega))
      (fanAboveHumpEvenBoth_past_scale (k := 4) (by positivity) (by push_cast; rw [show K - j = K - (j + 2) + 2 by omega, pow_add]; ring) (fun _ _ => le_rfl) past)
      fun e U' p => fanAboveHumpEvenBoth_rule_le h u n2 m2 hy (d + 1) (j + 2) (xor e a) U' (by omega) (by omega) (by omega) (by omega) p

/-- **The three columns up to the middle against a tour.** -/
theorem fanAboveHumpEvenBoth_first_le {i r : ℕ} (h : FanAboveHumpAllNear false K c w) (u : FanAboveHumpUse K (b, x) (b', i + r + 4) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hy : i + r + 4 ≤ K) (hK : K = 2 * (i + 2)) (hx : x ≤ i) {Φ : Bool → Bool → ℤ} {strict : Bool} {T : FanAboveHumpEvenBothTree}
    (good : fanAboveHumpEvenBothWindow Φ 2 2 (Dv false) fanAboveHumpEvenBothSizeMid strict T = true) {a : Bool} {U : ℝ} (past : FanAboveHumpEvenFarPast c w m n Φ (2 ^ i) a i U) : U + fanAboveHumpEvenBothFirst c K b' T r w i a ≤ 39 / 20 * fanStatesCost K c w m n :=
  fanAboveHumpEvenBoth_window_le (L := 2) (S' := 2 ^ (K - (i + 3))) good rfl u n2 m2 hy hx (by omega) (by positivity) (by push_cast; rw [← pow_succ']; congr 1; omega) (fanAboveHumpEvenBoth_near_mid h hK a) past
    fun e U' p => fanAboveHumpEvenBoth_rule_le h u n2 m2 hy (r + 1) (i + 3) (xor e a) U' (by omega) (by omega) (by omega) (by omega) p

theorem fanAboveHumpEvenBoth_good_begin : ∀ o J : Bool, 5 * fanAboveHumpEvenPast false o J - 400 ≤ fanAboveHumpEvenBothBegin (!o) J := by decide +kernel
theorem fanAboveHumpEvenBoth_good_turn : ∀ o J : Bool, 1 * Ph true o J ≤ Dv true o J := by decide +kernel

/-- **The past at `s`**, if `s` is not in the first column. -/
theorem fanAboveHumpEvenBoth_start_past {i : ℕ} (h : FanAboveHumpAllNear false K c w) (u : FanAboveHumpUse K (b, i + 1) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hxy : i + 1 < y) (hx : 2 * (i + 1) ≤ K) :
    FanAboveHumpEvenFarPast c w m n fanAboveHumpEvenBothBegin (2 ^ (i + 1)) b (i + 1) (Bef (Ru) (Si) (i + 1) - Ru (i + 1)) := by
  have flip : ∀ {p q : ℕ}, (p + q) % 2 = 1 → fanAboveHumpAllOdd p = !fanAboveHumpAllOdd q := fun {p q} h => by
    unfold fanAboveHumpAllOdd
    rcases Nat.mod_two_eq_zero_or_one q with e | e
    · simp [e, show p % 2 = 1 by omega]
    · simp [e, show p % 2 = 0 by omega]
  have r := (fanAboveHumpEvenFar_near_rung h hx).1
  have p := fanAboveHumpEven_past h u n2 m2 hxy.le hx i (by omega)
  have g0 := fanAboveHumpAll_gap_par u i
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at g0
  have h1 := fanAboveHumpAll_par u b i
  rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega)] at h1
  have e : m b i % 2 = m false i % 2 := by cases b <;> omega
  refine ⟨_, fanAboveHumpEven_join _ _ _ _, ?_⟩
  rw [flip (show (n (i + 1) + m b (i + 1) + m false i) % 2 = 1 by omega)]
  have k : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 (fanAboveHumpEvenBoth_good_begin (fanAboveHumpAllOdd (m false i)) (Jn (St m n i) 0 (m false i) (m true i)))
  have k' := mul_le_mul_of_nonneg_right k (show (0 : ℝ) ≤ 2 ^ (i + 1) by positivity)
  rw [show fanAboveHumpAllSize K (i + 1) = 2 ^ (i + 1) by simp only [fanAboveHumpAllSize, show min (i + 1) (K - (i + 1)) = i + 1 by omega]] at p
  push_cast at p k'
  linear_combination p + r + k' / 400

/-! ### The rule is online -/

theorem fanAboveHumpEvenBoth_links_get (w : Sym2 V → ℝ) (a : Bool) : ∀ L j l, l ≤ L → (Lk c w a L j).getD (3 * l) 0 = rungsRung c w (j + l) ∧ ∀ s, (Lk c w a L j).getD (3 * l + fanAboveHumpEvenBothSide s) 0 = rungsSide c w (xor s a) (j + l)
  | 0, j, l, h => by
    obtain rfl : l = 0 := by omega
    refine ⟨rfl, fun s => ?_⟩
    cases s <;> simp [fanAboveHumpEvenBothSide, fanAboveHumpEvenFarLinks]
  | L + 1, j, 0, _ => by
    refine ⟨rfl, fun s => ?_⟩
    cases s <;> simp [fanAboveHumpEvenBothSide, fanAboveHumpEvenFarLinks]
  | L + 1, j, l + 1, h => by
    obtain ⟨h1, h2⟩ := fanAboveHumpEvenBoth_links_get w a L (j + 1) l (by omega)
    rw [show j + 1 + l = j + (l + 1) by omega] at h1 h2
    refine ⟨h1, fun s => ?_⟩
    rw [← h2 s, show 3 * (l + 1) + fanAboveHumpEvenBothSide s = 3 * l + fanAboveHumpEvenBothSide s + 1 + 1 + 1 by ring]
    rfl

theorem fanAboveHumpEvenBoth_weights_window (a : Bool) (L j : ℕ) : FanAboveHumpEvenBothWeights c K a j (L + 1) (L + 1) 0 fun w => Lk c w a L j :=
  ⟨fun w l h => (fanAboveHumpEvenBoth_links_get w a L j l (by omega)).1, fun w l s h => (fanAboveHumpEvenBoth_links_get w a L j l (by omega)).2 s, fun h => by omega⟩

theorem fanAboveHumpEvenBoth_weights_ending (a : Bool) (L j : ℕ) : FanAboveHumpEvenBothWeights c K a j (L + 1) (L + 2) (3 * (L + 1) + 1) fun w => Lk c w a L j ++ [rungsRung c w (j + L + 1)] ++ [Beh K (rungsRung c w) (rungsSide c w) (j + L + 1)] := by
  have len := fun w => fanAboveHumpEvenBoth_links_length (c := c) (w := w) a L j
  refine ⟨fun w l h => ?_, fun w l s h => ?_, fun _ w => ?_⟩
  · rw [List.append_assoc]
    rcases Nat.lt_or_ge l (L + 1) with h | h
    · rw [List.getD_append _ _ _ _ (by rw [len]; omega)]
      exact (fanAboveHumpEvenBoth_links_get w a L j l (by omega)).1
    · obtain rfl : l = L + 1 := by omega
      rw [← len w, List.getD_append_right _ _ _ _ le_rfl]; simp [add_assoc]
  · have : fanAboveHumpEvenBothSide s ≤ 2 := by cases s <;> decide
    rw [List.append_assoc, List.getD_append _ _ _ _ (by rw [len]; omega)]
    exact (fanAboveHumpEvenBoth_links_get w a L j l (by omega)).2 s
  · rw [List.append_assoc, ← len w, List.getD_append_right _ _ _ _ (Nat.le_succ _)]; simp [add_assoc]

variable {G : SimpleGraph V} {B : Finset V} {Ok : (Sym2 V → ℝ) → Prop} {q : V}

/-- **From the first node of the columns on**; `l` takes the place of the first rung if the tree is `strict`. -/
theorem fanAboveHumpEvenBoth_tree_start {a : Bool} {j L M N : ℕ} {W : (Sym2 V → ℝ) → List ℝ} (H : RungsLadder G B K c) (I : FanAboveHumpEvenBothWeights c K a j L M N W) (hL : j + L ≤ K) (hM : j + M ≤ K + 1) (M1 : 1 ≤ M) {strict : Bool} {l : List V} {C : (Sym2 V → ℝ) → ℝ} (l1 : LooksWay G B (c a j) (c (!a) j) l) (l2 : ∀ w, walkWeight w l = C w)
    {e : Bool × ℕ} {Z : List ℤ} {S : ℝ} {F : Bool → (Sym2 V → ℝ) → ℝ} (hF : M = L → ∀ s, FanAboveHumpEvenFarAlone G B K c q (j + L) (xor s a) (F s)) (he : M = L + 1 → q = fanAboveHumpEvenBothNode c a j e) {T : FanAboveHumpEvenBothTree} {z : Bool} (hz : z = true → j + M = K + 1) (good : fanAboveHumpEvenBothOnline L M strict e T (false, 0) [(false, 0)] z = true) :
    FanAboveEndPlan G B (fun _ => True) (c a j) q (fun v => (v = c (!a) j ∨ strict = true ∧ v ∈ l) ∨ FanAboveHumpEvenFrom c K (j + 1) v) fun w => fanAboveHumpEvenBothPay N Z S (fun s => F s w) (W w) T (false, 0) + if strict = true then C w - rungsRung c w j else 0 := by
  have one : LooksWay G B (c a j) (c a j) [c a j] := ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact (H.mem _).2 ⟨a, j, by omega, rfl⟩⟩
  refine fanAboveEnd_after one (U₁ := FanAboveHumpEvenBothRest c K a j M strict l [(false, 0)] z) (fun ν => ?_) fun v hv => ?_
  · have node : fanAboveHumpEvenBothNode c a j (false, 0) = c a j := by simp [fanAboveHumpEvenBothNode]
    have P := fanAboveHumpEvenBoth_tree_plan H I hL hM l1 l2 (Z := Z) (S := S) hF he T (false, 0) [(false, 0)] z (fun w => True ∧ ∀ e, (∃ x ∈ [c a j], x ∈ e) → w e = ν e) ν (by omega)
      (fun w hw e ⟨p, hp, hpe⟩ => hw.2 e ⟨_, by rw [List.mem_singleton.1 hp, node]; exact List.mem_singleton_self _, hpe⟩) good
    rw [node] at P
    exact P.mono (fun _ h => h) (fun _ h => h) fun w _ => by simp [walkWeight]
  · rcases hv with (rfl | ⟨h1, h2⟩) | ⟨e', k, h1, h2, rfl⟩
    · exact .inr (.inl ⟨(true, 0), M1, by simp, by simp [fanAboveHumpEvenBothNode]⟩)
    · exact .inr (.inr (.inl ⟨h1, by simp, h2⟩))
    · rcases Nat.lt_or_ge k (j + M) with h | h
      · refine .inr (.inl ⟨(xor e' a, k - j), by dsimp only; omega, by simp; omega, ?_⟩)
        simp [fanAboveHumpEvenBothNode, show j + (k - j) = k by omega]
      · refine .inr (.inr (.inr ⟨?_, e', k, h, h2, rfl⟩))
        cases z
        · rfl
        · have := hz rfl; omega

/-- Without a walk in place of the first rung. -/
theorem fanAboveHumpEvenBoth_tree_alone {a : Bool} {j L M N : ℕ} {W : (Sym2 V → ℝ) → List ℝ} (H : RungsLadder G B K c) (I : FanAboveHumpEvenBothWeights c K a j L M N W) (hL : j + L ≤ K) (hM : j + M ≤ K + 1) (M1 : 1 ≤ M)
    {e : Bool × ℕ} {Z : List ℤ} {S : ℝ} {F : Bool → (Sym2 V → ℝ) → ℝ} (hF : M = L → ∀ s, FanAboveHumpEvenFarAlone G B K c q (j + L) (xor s a) (F s)) (he : M = L + 1 → q = fanAboveHumpEvenBothNode c a j e) {T : FanAboveHumpEvenBothTree} {z : Bool} (hz : z = true → j + M = K + 1) (good : fanAboveHumpEvenBothOnline L M false e T (false, 0) [(false, 0)] z = true) :
    FanAboveHumpEvenFarAlone G B K c q j a fun w => fanAboveHumpEvenBothPay N Z S (fun s => F s w) (W w) T (false, 0) :=
  (fanAboveHumpEvenBoth_tree_start H I hL hM M1 (rungs_pair (H.rung a (by omega))) (fun _ => rfl) (Z := Z) (S := S) hF he hz good).mono (fun _ h => h) (fun _ hv => hv.imp .inl id) fun w _ => by simp

/-- **The rule behind the middle is online.** -/
theorem fanAboveHumpEvenBoth_rule_plan (H : RungsLadder G B K c) (t b' : Bool) : ∀ d j a, 1 ≤ d → j + d ≤ K → FanAboveHumpEvenFarAlone G B K c (c b' (j + d)) j a fun w => fanAboveHumpEvenBothRule c K t b' w d j a := by
  have last : ∀ a : Bool, xor (!(a == b')) a = b' := by cases b' <;> decide
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j a h1 h2
    match d, ih, h1, h2 with
    | 1, _, _, h2 =>
      exact fanAboveHumpEvenBoth_tree_alone H (fanAboveHumpEvenBoth_weights_ending a 0 j) h2 (by omega) (by omega) (F := fun _ _ => 0) (fun h => by omega) (fun _ => by simp only [fanAboveHumpEvenBothNode, last]) (fun h => by have := of_decide_eq_true h; omega) ((Bool.and_eq_true _ _).mp (fanAboveHumpEvenBoth_good_one t _ _)).2
    | 2, _, _, h2 =>
      exact fanAboveHumpEvenBoth_tree_alone H (fanAboveHumpEvenBoth_weights_ending a 1 j) h2 (by omega) (by omega) (F := fun _ _ => 0) (fun h => by omega) (fun _ => by simp only [fanAboveHumpEvenBothNode, last]) (fun h => by have := of_decide_eq_true h; omega) ((Bool.and_eq_true _ _).mp (fanAboveHumpEvenBoth_good_last_two t _ _)).2
    | d + 3, ih, _, h2 =>
      exact fanAboveHumpEvenBoth_tree_alone H (fanAboveHumpEvenBoth_weights_window a 1 j) (by omega) (by omega) (by omega) (F := fun s w => fanAboveHumpEvenBothRule c K t b' w (d + 1) (j + 2) (xor s a)) (fun _ s => by
        have := ih (d + 1) (by omega) (j + 2) (xor s a) (by omega) (by omega)
        rwa [show j + 2 + (d + 1) = j + (d + 3) by omega] at this) (fun h => by omega) (fun h => by simp at h) ((Bool.and_eq_true _ _).mp (fanAboveHumpEvenBoth_good_two t)).2

theorem fanAboveHumpEvenBoth_rule_after (H : RungsLadder G B K c) (b' : Bool) {i r : ℕ} (hy : i + r + 4 ≤ K) (a : Bool) : ∀ s, FanAboveHumpEvenFarAlone G B K c (c b' (i + r + 4)) (i + 3) (xor s a) fun w => fanAboveHumpEvenBothRule c K false b' w (r + 1) (i + 3) (xor s a) := fun s => by
  have := fanAboveHumpEvenBoth_rule_plan H false b' (r + 1) (i + 3) (xor s a) (by omega) (by omega)
  rwa [show i + 3 + (r + 1) = i + r + 4 by omega] at this

/-- **The three columns up to the middle, the robot comes from the left.** -/
theorem fanAboveHumpEvenBoth_first_plan (H : RungsLadder G B K c) (b' : Bool) {i r : ℕ} (hy : i + r + 4 ≤ K) (a : Bool) : FanAboveHumpEvenFarAlone G B K c (c b' (i + r + 4)) i a fun w => fanAboveHumpEvenBothFirst c K b' fanAboveHumpEvenBothMid r w i a :=
  fanAboveHumpEvenBoth_tree_alone H (fanAboveHumpEvenBoth_weights_window a 2 i) (by omega) (by omega) (by omega) (F := fun s w => fanAboveHumpEvenBothRule c K false b' w (r + 1) (i + 3) (xor s a)) (fun _ => fanAboveHumpEvenBoth_rule_after H b' hy a) (fun h => by omega) (fun h => by simp at h) ((Bool.and_eq_true _ _).mp fanAboveHumpEvenBoth_good_mid).2

/-- **The three columns up to the middle, `s` in the first of them.** -/
theorem fanAboveHumpEvenBoth_near_plan (H : RungsLadder G B K c) (b' : Bool) {i r : ℕ} (hy : i + r + 4 ≤ K) (a : Bool) : FanAboveHumpEvenFarArrive G B K c (c b' (i + r + 4)) i a fun w => fanAboveHumpEvenBothFirst c K b' fanAboveHumpEvenBothNear r w i a := fun l C l1 l2 =>
  (fanAboveHumpEvenBoth_tree_start H (fanAboveHumpEvenBoth_weights_window a 2 i) (by omega) (by omega) (by omega) l1 l2 (Z := fanAboveHumpEvenBothSizeMid) (S := 2 ^ i) (F := fun s w => fanAboveHumpEvenBothRule c K false b' w (r + 1) (i + 3) (xor s a)) (fun _ => fanAboveHumpEvenBoth_rule_after H b' hy a) (fun h => by omega) (fun h => by simp at h) ((Bool.and_eq_true _ _).mp fanAboveHumpEvenBoth_good_near).2).mono (fun _ h => h)
    (fun _ hv => hv.imp (fun h => .inr ⟨rfl, h⟩) id) fun w _ => by simp only [ite_true, fanAboveHumpEvenBothFirst]; linarith

/-- **`s` in the first column**: nothing lies to its left. -/
theorem fanAboveHumpEvenBoth_from_corner (H : RungsLadder G B K c) (b : Bool) {F : (Sym2 V → ℝ) → ℝ} (h : FanAboveHumpEvenFarAlone G B K c q 0 b F) : FanAboveEndPlan G B (fun _ => True) (c b 0) q (fun v => v ∈ B) fun w => Bef (rungsRung c w) (rungsSide c w) 0 - rungsRung c w 0 + F w := by
  obtain ⟨W, h1, h2⟩ := h
  refine ⟨W, h1, fun w => ⟨(h2 w).1, fun v hv => ?_, fun k => ((h2 w).2.2 k).trans (by simp [fanAboveHumpTwoBefore])⟩⟩
  rcases fanAboveHumpEven_node H 0 hv with ⟨e, j, h, rfl⟩ | h
  · obtain rfl : j = 0 := by omega
    by_cases e1 : e = b
    · rw [e1]; exact List.mem_of_mem_head? (h2 w).1.head
    · rw [show e = !b by cases e <;> cases b <;> simp_all]; exact (h2 w).2.1 _ (.inl rfl)
  · exact (h2 w).2.1 _ (.inr h)

/-! ### The plans -/

variable [DecidableEq V]

/-- **The plan**: even length `K = 2 M`, one end in a column `≤ M - 2`, the other in a column `≥ M + 2`. -/
theorem fanAboveHumpEvenBoth_plan {M : ℕ} (H : RungsLadder G B K c) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpAllNear false K c w) (hK : K = 2 * M) (hx : x ≤ K) (hy : y ≤ K)
    (far : (x + 2 ≤ M ∧ M + 2 ≤ y) ∨ (M + 2 ≤ x ∧ y + 2 ≤ M)) (b b' : Bool) : ∃ W, ModesPlan G Ok B (c b x) (c b' y) (39 / 20) W := by
  rcases far with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨k, rfl⟩ : ∃ k, M = x + k + 2 := ⟨M - x - 2, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, y = x + k + r + 4 := ⟨y - (x + k + 4), by omega⟩
    -- all cases but `s` in the first of the three columns
    have main : FanAboveEndPlan G B (fun _ => True) (c b x) (c b' (x + k + r + 4)) (fun v => v ∈ B) (fun w => Bef (rungsRung c w) (rungsSide c w) x - rungsRung c w x + fanAboveHumpEvenFarRun c false (fanAboveHumpEvenBothFirst c K b' fanAboveHumpEvenBothMid r) k x b w) → ∃ W, ModesPlan G Ok B (c b x) (c b' (x + k + r + 4)) (39 / 20) W := fun P => by
      refine fanAboveHumpEqual_modes P (fun v hv => hv) fun w hw Q hQ => ?_
      obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H hx hy hQ
      have R := fanAboveHumpEvenFar_run (h w hw) u n2 m2 hy (J := x + k) (by omega) (by omega) (F := fanAboveHumpEvenBothFirst c K b' fanAboveHumpEvenBothMid r)
        (fun a W past => fanAboveHumpEvenBoth_first_le (h w hw) u n2 m2 hy hK (by omega) fanAboveHumpEvenBoth_good_mid past) k x b _ rfl le_rfl (fanAboveHumpEvenFar_start_past (h w hw) u n2 m2 (by omega) (by omega))
      linarith [mul_le_mul_of_nonneg_left (hc w (nn w hw)) (show (0 : ℝ) ≤ 39 / 20 by norm_num)]
    cases k with
    | zero =>
      cases x with
      | zero => exact main (fanAboveHumpEvenBoth_from_corner H b (fanAboveHumpEvenBoth_first_plan H b' hy b))
      | succ i =>
        refine fanAboveHumpEqual_modes (fanAboveHumpEvenFar_from_start H hx b (fanAboveHumpEvenBoth_near_plan H b' hy b)) (fun v hv => hv) fun w hw Q hQ => ?_
        obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H hx hy hQ
        have R := fanAboveHumpEvenBoth_first_le (h w hw) u n2 m2 hy hK le_rfl fanAboveHumpEvenBoth_good_near (fanAboveHumpEvenBoth_start_past (h w hw) u n2 m2 (by omega) (by omega))
        linarith [mul_le_mul_of_nonneg_left (hc w (nn w hw)) (show (0 : ℝ) ≤ 39 / 20 by norm_num)]
    | succ k =>
      refine main ((fanAboveHumpEvenFar_from_start H hx b (fanAboveHumpEvenFar_step_plan H (by omega) b (fun e => fanAboveHumpEvenFar_run_plan H false (J := x + (k + 1)) (by omega) (fun e => fanAboveHumpEvenBoth_first_plan H b' hy e) k (x + 1) e (by omega)) ((fanAboveHumpEvenFarOff false : ℝ) * 2 ^ x / 400))).mono (fun _ h => h) (fun _ h => h) fun w _ => ?_)
      exact (sub_add_eq_add_sub _ _ _).ge
  · obtain ⟨x', rfl, hx'⟩ : ∃ x', x = K - x' ∧ x' ≤ K := ⟨K - x, by omega, by omega⟩
    obtain ⟨y', rfl, hy'⟩ : ∃ y', y = K - y' ∧ y' ≤ K := ⟨K - y, by omega, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, M = x' + (k + 1) := ⟨M - x' - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, y' = x' + (k + 1) + d := ⟨y' - (x' + (k + 1)), by omega⟩
    have P := fanAboveHumpEvenFar_step_plan H.turn (show x' < K by omega) b (fun e => fanAboveHumpEvenFar_run_plan H.turn true (F := fun w => fanAboveHumpEvenBothRule (fun a j => c a (K - j)) K true b' w d) (J := x' + (k + 1)) (by omega)
      (fun e => fanAboveHumpEvenBoth_rule_plan H.turn true b' d _ e (by omega) hy') k (x' + 1) e (by omega)) ((fanAboveHumpEvenFarOff true : ℝ) * 2 ^ x' / 400)
    refine fanAboveHumpEqual_modes (fanAboveHumpEvenFar_from_start H.turn hx' b P) (fun v hv => hv) fun w hw Q hQ => ?_
    obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H.turn hx' hy' hQ
    have near := fanAboveHumpAll_near_turn (h w hw)
    have R := fanAboveHumpEvenFar_run near u n2 m2 hy' (J := x' + (k + 1)) (by omega) (by omega) (F := fun w => fanAboveHumpEvenBothRule (fun a j => c a (K - j)) K true b' w d)
      (fun a W past => fanAboveHumpEvenBoth_rule_le near u n2 m2 hy' d _ a W rfl (by omega) (by omega) (by omega) (fanAboveHumpEvenBoth_past_scale (k := 1) (by positivity) (by rw [Int.cast_one, one_mul]; congr 1; omega) fanAboveHumpEvenBoth_good_turn past)) (k + 1) x' b _ rfl le_rfl (fanAboveHumpEvenFar_start_past near u n2 m2 (by omega) (by omega))
    unfold fanAboveHumpEvenFarRun at R
    linarith [mul_le_mul_of_nonneg_left (hc w (nn w hw)) (show (0 : ℝ) ≤ 39 / 20 by norm_num)]

/-- **Items (1) and (2): full-size links, any even `n ≥ 4`, `s` and `t` in different halves, both at least two columns away from the middle**: ratio at most `39/20` for all `1 ≤ ϑ ≤ 15/4`. -/
theorem fanAboveHumpEvenBoth_start {n : ℕ} (even : n % 2 = 0) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (far : (2 * x + 4 ≤ n ∧ n + 4 ≤ 2 * y) ∨ (2 * y + 4 ≤ n ∧ n + 4 ≤ 2 * x)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 :=
  fanAboveHumpCross_ratio h1 h2 b b' hx hy (fun e => by rw [Prod.mk.injEq] at e; omega) fun _ _ _ _ H nn near => fanAboveHumpEvenBoth_plan (M := n / 2) H nn near (by omega) hx hy (by omega) b b'

/-- **Together with `EstimatesFanAboveHumpEven` and `EstimatesFanAboveHumpEvenFar`: every even `n ≥ 4`, all `s` and `t` in different halves.** -/
theorem fanAboveHumpEvenBoth_halves {n : ℕ} (hn : 4 ≤ n) (even : n % 2 = 0) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (halves : (2 * x < n ∧ n < 2 * y) ∨ (2 * y < n ∧ n < 2 * x)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 := by
  by_cases s : (2 * x + 2 = n ∨ 2 * x = n + 2) ∨ 2 * y + 2 = n ∨ 2 * y = n + 2
  · exact fanAboveHumpEvenFar_beside hn h1 h2 b b' hx hy halves s
  · exact fanAboveHumpEvenBoth_start even h1 h2 b b' hx hy (by omega)

/-- **With `fanAboveHumpCross_half` (same half): every even `n ≥ 4`, any two different nodes `s` and `t`.** -/
theorem fanAboveHumpEvenBoth_all_pairs {n : ℕ} (hn : 4 ≤ n) (even : n % 2 = 0) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 := by
  by_cases s : (n ≤ 2 * x ∧ n ≤ 2 * y) ∨ (2 * x ≤ n ∧ 2 * y ≤ n)
  · exact fanAboveHumpCross_half (by omega) h1 h2 b b' hx hy s hne
  · exact fanAboveHumpEvenBoth_halves hn even h1 h2 b b' hx hy (by omega)

/-- The same as `min ϑ 2 - 1/20`, for `2 < ϑ < 941/251`, where row E2 is open. -/
theorem fanAboveHumpEvenBoth_all_pairs_below {n : ℕ} (hn : 4 ≤ n) (even : n % 2 = 0) {θ : ℝ} (h1 : 2 < θ) (h2 : θ < 941 / 251) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ min θ 2 - 1 / 20 := by
  obtain ⟨I, c, H, hv, h0, e1, e2, g1, g2, -, k⟩ := fanAboveHumpEvenBoth_all_pairs hn even (by linarith) (by linarith) b b' hx hy hne
  refine ⟨I, c, H, hv, h0, e1, e2, g1, g2, fun J hJ => ⟨(k J hJ).1, (k J hJ).2.trans ?_⟩⟩
  rw [min_eq_right h1.le]; norm_num

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEvenBoth
