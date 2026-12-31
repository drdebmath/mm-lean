module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpEvenBoth
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpFactor
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs and side links `q ^ min(j, n - j)`, even `n ≥ 2`: every real `q ≥ 6`, any two nodes, ratio `199/100` for all `ϑ ≤ 15/4`; and `4 ≤ q ≤ 21/5` for all pairs but two kinds

Hub task #8110 (continues `EstimatesFanAboveHumpMiddle`, #8094, and `EstimatesFanAboveHumpFactor`, #8075), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task** (an interval of `q` that contains `3` or `4`, all pairs) **is proved only in part**: for `4 ≤ q ≤ 21/5` all pairs `s ≠ t`, except, for `n ≥ 6`, the pairs with `s` in a column `≤ n/2 - 2` and `t` in a column `≥ n/2 + 2`, or `s` in column `n/2 - 1` and `t` in a column `≥ n/2 + 3`.
**Item (2)** (the whole gap `2 < q < 37`) **is proved for `6 ≤ q`**, so the gap for even `n` and all pairs is now `2 < q < 6`.  No family with ratio at least `2` is given.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  The size of column `i` and of gap `i` is `q ^ min(i, n - i)`.  All lower ends are equal to the sizes, upper ends are `ϑ` times the lower ends.

* `fanAboveHumpSmall_all_pairs`: every even `n ≥ 2`, every real `q ≥ 6`, all `s ≠ t`, `1 ≤ ϑ ≤ 15/4`: ratio at most `199/100`.
* `fanAboveHumpSmall_all_pairs_below`: for `2 < ϑ < 941/251` this bound is `min(ϑ, 2) - 1/100`.
* `fanAboveHumpSmall_near_four`: the same bound `199/100` for `4 ≤ q ≤ 21/5` without the pairs named above.
* `fanAboveHumpSmall_window`: one finite check for a window of three to five columns at the middle gives this bound for all `n`, and for all `q` in an interval.

## The rule

The algorithm is `fanAboveLastRule (199/100)` (`EstimatesFanAboveLast`): follow an online plan with this ratio if there is one.  The plan is as follows.  Write `n = 2 M`.

*The window.*  A few columns at the middle: `M - 1, …, M + 2`, or `M - 2, …, M + 2`; for `n = 2`, and for `n = 4` with `s` and `t` on different sides of the middle, the whole ladder.  Everything to the left of the window is seen by one *round trip* from one node of its first column over column `0` to the other node of this column; everything to the right by one round trip over column `n`.  If `s` is outside the window, the robot first walks along its own side to the window; if `t` is outside, it ends with such a walk.

*Trees* (`FanAboveHumpSmallTree`).  Inside the window the rule is a decision tree: walk the cheapest of some known ways to the next node (`go`); compare a link that was seen with a threshold, in twentieths of its size (`ask`); go to one of two nodes, by a comparison of the cheapest known ways with an offset (`pick`); make a round trip (`left`, `right`); stop at the place of `t` (`stop`).  There are 88 trees, for the places of `s` and `t` and for the intervals `[4, 37]`, `[6, 37]`, `[6, 8]`, `[8, 14]`, `[14, 37]`, `[4, 21/5]` of `q`.

## Proof

The excess of the robot's walk over a tour (walk minus `199/100` times tour) is counted link by link.
* *The ends* (`fanAboveHumpSmall_gaps`, `fanAboveHumpSmall_grow`).  The tour passes each gap at least once, and an even number of times if none or both of `s`, `t` are behind it.  So the excess of an end is at most a fixed multiple of its largest size, by a geometric sum.
* *Tours* (`fanAboveHumpSmall_run`).  A tour is read column by column with a state: the parities of its open ends on both sides, and whether the sides are joined (`EstimatesFanAboveHumpAll`).
* *Leaves* (`FanAboveHumpSmallData.leaf`, `fanAboveHumpSmall_leaf`).  At a leaf the robot's walk is at most as dear as each walk it was compared with, up to offsets.  A certificate mixes the compared ways of each move with weights of sum `8`.  Each tour must have excess at most `0` against one of the certificates of the leaf; the check goes through all runs of the states.
* *All `q` in an interval* (`fanAboveHumpSmall_cols`, `fanAboveHumpSmall_between`).  With sizes `q ^ 2`, `q`, `1` the excess is a polynomial of degree `2` in `q`.  It is `≤ 0` between `A` and `B` if this holds for its values at `A` and `B` and for its mixed value.
* *Online* (`FanAboveHumpSmallData.online`, `fanAboveHumpSmall_tree_plan`): each test and each way uses only links at visited nodes, and at the end all nodes are visited.

All finite checks are proofs by the kernel (`decide +kernel`); they do not depend on `n`.

## By computation (no theorem rests on this)

Local C++ searches, about 29 CPU-minutes in total (the task allows 30).
* They found the trees and the certificates.  The theorems use only the kernel checks of the result.
* Exact games on the window with the weights `1` and `15/4` times the size, ratio `199/100`, `n ≥ 6`: at `q = 4` the value is negative for all places of `s` and `t` (worst, between `-0.03` and `-0.24` of the size of the middle, for `s` far to the left and `t` far to the right).  At `q = 3` it is positive for many places with the columns `M - 2, …, M + 2`; with one more column on the right the worst value found was `-0.35`, but this run was stopped before its end.  These games have only two weights for each link, so they prove nothing.
* No tree was found for the pairs that are left out at `q = 4`.  This is a failure of the search, not a counterexample.

## Status

"Ladder" means `RungsLadder`; "passages" means `FanAboveHumpUse`; "places" means `FanAboveHumpSmallData.Pos` for `s` and for `t`; "near sizes" means `FanAboveHumpSmallOk`: weights `≥ 0`, between the size and `15/4` times the size; "plan" means `ModesPlan` with ratio `199/100`; "good" means that the tree passes `FanAboveHumpSmallData.good`.  Names that begin with a dot are in `FanAboveHumpSmallData`.

| source | Lean | status |
|---|---|---|
| (none) trees and the data of a window | `FanAboveHumpSmallTree`, `FanAboveHumpSmallData` | DEFINED |
| (none) certificates | `fanAboveHumpSmallAdd`, `fanAboveHumpSmallMix`, `fanAboveHumpSmallEval`, `fanAboveHumpSmallFit` | DEFINED |
| (none) runs of the states and their excess, as computed by the check | `fanAboveHumpSmallMoves`, `fanAboveHumpSmallFin`, `fanAboveHumpSmallHinge`, `fanAboveHumpSmallSize`, `fanAboveHumpSmallThree`, `fanAboveHumpSmallCols`, `fanAboveHumpSmallVal`, `fanAboveHumpSmallTop`, `fanAboveHumpSmallPack`, `fanAboveHumpSmallCover` | DEFINED |
| (none) the check of a tree | `.vs`, `.tm`, `.tms`, `.num`, `.numR`, `.starts`, `.fin`, `.leaf`, `.check`, `.online`, `.rate`, `.ends`, `.good` | DEFINED |
| (none) the tables of trees | `fanAboveHumpSmallClosed`, `fanAboveHumpSmallOneA`, `fanAboveHumpSmallOneB`, `fanAboveHumpSmallTwo`, `fanAboveHumpSmallThreeA`, `fanAboveHumpSmallThreeB`, `fanAboveHumpSmallThreeC`, `fanAboveHumpSmallFour` | DEFINED |
| (none) **all trees are good** | `fanAboveHumpSmall_good_closed`, `fanAboveHumpSmall_good_oneA`, `fanAboveHumpSmall_good_oneB`, `fanAboveHumpSmall_good_two`, `fanAboveHumpSmall_good_threeA`, `fanAboveHumpSmall_good_threeB`, `fanAboveHumpSmall_good_threeC`, `fanAboveHumpSmall_good_four`, `fanAboveHumpSmall_good_one` | PROVED (no hypotheses; finite checks by the kernel) |
| (none) values of lists of passages; what a certificate must satisfy | `fanAboveHumpSmallDot`, `fanAboveHumpSmallWorth`, `FanAboveHumpSmallBelow` | DEFINED |
| (none) the value of a certificate | `fanAboveHumpSmall_dot_modify`, `fanAboveHumpSmall_dot_zero`, `fanAboveHumpSmall_add`, `fanAboveHumpSmall_mix`, `fanAboveHumpSmall_eval` | PROVED (hypotheses: the place is in the list for `…_dot_modify`; the links of the way are in the list for `…_add`; one weight for each way and `v` at most the price of each way for `…_mix`; the certificate fits and `FanAboveHumpSmallBelow` for `…_eval`; none for `…_dot_zero`) |
| (none) price and excess of a tour, runs, bounds for the weights | `fanAboveHumpSmallTour`, `fanAboveHumpSmallTotal`, `FanAboveHumpSmallRun`, `FanAboveHumpSmallNear` | DEFINED |
| (none) the check of all tours is sound | `fanAboveHumpSmall_top`, `fanAboveHumpSmall_row`, `fanAboveHumpSmall_pack`, `fanAboveHumpSmall_cover` | PROVED (hypotheses: a member of the list for `…_top`; `y < 8` for `…_row`; a run and lists of the same length for `…_pack`; the check, a run, and lists made by `fanAboveHumpSmallPack` for `…_cover`) |
| (none) the excess of a link, of a size, of a tour | `fanAboveHumpSmall_hinge`, `fanAboveHumpSmall_three`, `fanAboveHumpSmall_size`, `fanAboveHumpSmall_cols` | PROVED (hypotheses: the bounds for the weight for `…_hinge`; at most two passages for `…_three`; lists of length `3 L + 1`, at most two passages, the bounds for the weights for `…_cols`; none for `…_size`) |
| (none) all `q` between two values | `fanAboveHumpSmall_between` | PROVED (hypotheses: `A ≤ x D ≤ B`, `A < B`, `D > 0`, three values `≤ 0`) |
| (none) **a leaf is good against each tour** | `fanAboveHumpSmall_leaf` | PROVED (hypotheses: `D > 0`, `A < B`, `A ≤ q D ≤ B`, `Z ≥ 0`, the bounds for the weights, `FanAboveHumpSmallBelow`, at most two passages, a run from a start state, the check of the leaf) |
| (none) the price of a tree | `fanAboveHumpSmallPay` | DEFINED |
| (none) **a tree is good against each tour** | `fanAboveHumpSmall_near_ask`, `fanAboveHumpSmall_tree_le` | PROVED (hypotheses: the bounds before the test for the first; CONDITIONAL on a bound for each leaf that passes the check, with the bounds for the weights, `FanAboveHumpSmallBelow` and the check of the tree, for the second) |
| (none) nodes not yet visited | `FanAboveHumpSmallRest` | DEFINED |
| (none) **a tree is an online plan** | `fanAboveHumpSmall_tree_plan` | PROVED (hypotheses: ladder, `FanAboveHumpEvenBothWeights`, the window is in the ladder, a walk of price `post` from the place of `t` to `t`, known weights at visited nodes, the online check) |
| (none) one column of a tour, by the kernel | `fanAboveHumpSmall_step`, `fanAboveHumpSmall_fin_open`, `fanAboveHumpSmall_fin_closed` | PROVED (hypotheses: the parities at the column, some passage of the gap, the sides joined if necessary; for the last rung of the whole ladder the parities and joined sides; none for `…_fin_open`) |
| (none) the states and passages of a tour; places | `fanAboveHumpSmallSeq`, `fanAboveHumpSmallPass`, `.Pos` | DEFINED |
| (none) the sides are joined; at the end they are | `fanAboveHumpSmall_joined`, `fanAboveHumpSmall_whole` | PROVED (hypotheses: the same at the first column for the first; passages for the second) |
| (none) columns of `s` and `t` and their places | `fanAboveHumpSmall_pos_iff`, `fanAboveHumpSmall_pos_low`, `fanAboveHumpSmall_pos_high`, `fanAboveHumpSmall_column` | PROVED (hypotheses: the place, the column is in the window; for the first and the last the column is not an end; `L > 0` for the second and third; the parities of the passages for the last) |
| (none) **the passages of a tour are a run** | `fanAboveHumpSmall_run` | PROVED (hypotheses: passages, at most two of each link, `L > 0`, the window is in the ladder, places; it is the whole ladder if closed, and does not begin at column `0` otherwise) |
| (none) the price of the run | `fanAboveHumpSmall_price` | PROVED (hypotheses: the weights of the links of the window) |
| (none) **the two ends** | `fanAboveHumpSmall_gap`, `fanAboveHumpSmall_gaps`, `fanAboveHumpSmall_sum_low`, `fanAboveHumpSmall_sum_high`, `fanAboveHumpSmall_grow` | PROVED (hypotheses: weights between the size and `15/4` times the size, the parity of the passages, at least one passage for the first two; `x ≤ K` for `…_sum_high`; `q > 1` and `R q ≤ E (q - 1)` for `…_grow`; none for `…_sum_low`) |
| (none) weights of a window; near sizes | `fanAboveHumpSmallWeights`, `FanAboveHumpSmallOk` | DEFINED |
| (none) the list is right; from a node to its place | `fanAboveHumpSmall_weights`, `fanAboveHumpSmall_reach` | PROVED (hypotheses: none for the first; ladder, `x ≤ n`, the window is in the ladder, the place for the second) |
| (none) **a good tree gives a plan for every length and all `q` in the interval** | `fanAboveHumpSmall_window` | PROVED (hypotheses: good, ladder with `n = 2 M`, `j + l = M`, `j ≥ 1` and `M ≥ 2` for a window with ends, `j = 0` for the whole ladder, places, `x, y ≤ n`, `A ≤ q D ≤ B`, near sizes) |
| (none) a table has a tree | `FanAboveHumpSmallHas`, `fanAboveHumpSmallFind` | DEFINED |
| (none) looking up a tree | `fanAboveHumpSmall_has`, `fanAboveHumpSmall_find` | PROVED (hypotheses: all trees of the table are good; it has an entry with these data) |
| (none) which trees there are, by the kernel | `fanAboveHumpSmall_find_closed_three`, `fanAboveHumpSmall_find_closed_five`, `fanAboveHumpSmall_find_one`, `fanAboveHumpSmall_find_two`, `fanAboveHumpSmall_find_three`, `fanAboveHumpSmall_find_four` | PROVED (hypotheses: the conditions on the places in each statement) |
| (none) from a table to a plan; two nodes of one column | `fanAboveHumpSmall_apply`, `fanAboveHumpSmall_diff` | PROVED (hypotheses: a tree with these data, ladder, places, `lo ≤ q ≤ hi/5`, near sizes for the first; two different nodes in the same column for the second) |
| (none) pairs near the middle or on one side; pairs across the middle | `fanAboveHumpSmall_near`, `fanAboveHumpSmall_across` | PROVED (hypotheses: ladder with `n = 2 M`, `x, y ≤ n`, near sizes; for the first `M ≥ 1`, two different nodes, `q` in `[6, 37]` or `[4, 21/5]`, and `M = 1` or none of `x < M < y`, `y ≤ M < x - 1`; for the second `M ≥ 2`, `q` in `[4, 37]`, and `y ≤ M < x - 1`, or `M = 2` and `x < M < y`) |
| (none) **a plan for all pairs, `6 ≤ q ≤ 37`** | `fanAboveHumpSmall_middle` | PROVED (hypotheses: ladder with `n = 2 M`, `M ≥ 1`, `x, y ≤ n`, two different nodes, `6 ≤ q ≤ 37`, near sizes) |
| (none) **a plan for `4 ≤ q ≤ 21/5`** | `fanAboveHumpSmall_middle_four` | PROVED (hypotheses: the same with `4 ≤ q ≤ 21/5`, and `M ≤ 2` or the pair is not one of those left out) |
| (none) from plans to instances | `fanAboveHumpSmall_instance` | PROVED (CONDITIONAL on a plan with ratio `β` for near sizes on every such ladder; also `q > 0`, `β ≥ 1`, `1 ≤ θ ≤ 15/4`, `x, y ≤ 2 M`, two different nodes) |
| (none) **item (2) for `q ≥ 6`** | `fanAboveHumpSmall_all_pairs` | PROVED (hypotheses: `2 ≤ n` even, `q ≥ 6`, `1 ≤ θ ≤ 15/4`, `x, y ≤ n`, two different nodes) |
| (none) the same as `min θ 2 - 1/100` | `fanAboveHumpSmall_all_pairs_below` | PROVED (hypotheses: `2 ≤ n` even, `q ≥ 6`, `2 < θ < 941/251`, `x, y ≤ n`, two different nodes) |
| (none) **a part of item (1)** | `fanAboveHumpSmall_near_four` | PROVED (hypotheses: `2 ≤ n` even, `4 ≤ q ≤ 21/5`, `1 ≤ θ ≤ 15/4`, `x, y ≤ n`, two different nodes, and `n ≤ 4` or the pair is not one of those left out) |
| (none) item (1) for all pairs; a family that forces `2` | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **`2 < q < 4` and `21/5 < q < 6` at `ϑ ≤ 15/4`**, even `n`, all pairs together (`EstimatesFanAboveHumpFar` has such `q` only for `ϑ` slightly above `2`).  In particular nothing new for `q = 3`.  Factors `q < 2` are not treated here either; `q = 2` is in `EstimatesFanAboveHumpEvenBoth`.
2. **`4 ≤ q ≤ 21/5`, even `n ≥ 6`**: `s` in a column `≤ n/2 - 2` and `t` in a column `≥ n/2 + 2`; `s` in column `n/2 - 1` and `t` in a column `≥ n/2 + 3`.  The same pairs with `s` and `t` exchanged are covered (the sizes of the gaps are not symmetric).
3. Odd `n`.
4. `ϑ > 15/4`.
5. The case `s = t`, and the ladder with one column (`n = 0`).
6. Rungs or side links of other sizes.
7. A lower bound for every rule at some `ϑ < 941/251`, or a family that forces ratios near `2`.
8. Graphs that are not ladders; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpSmall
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpAll
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEvenFar
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEvenBoth
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpFactor

local notation "Wy" => List FanAboveHumpEvenBothStep
local notation "Nx" => fanAboveHumpEvenBothNext
local notation "En" => fanAboveHumpEvenBothEnd
local notation "Lk" => fanAboveHumpEvenBothLink
local notation "Co" => fanAboveHumpEvenBothCost
local notation "Bt" => fanAboveHumpEvenBothBest
local notation "In" => fanAboveHumpEvenBothIn
local notation "St" => fanAboveHumpAllState

/-! ### Trees and their data -/

/-- **A rule for a few columns.**  `go A T`: walk the cheapest of the known ways in `A` (all to the same node), then `T`.  `ask i q T T'`: `T` if link `i` weighs at most `q/20` times its size, otherwise `T'`.  `pick d A B T T'`: go to one of two nodes, by the cheapest way of `A` or of `B`, compared with offset `d/20` of the largest size; then `T` or `T'`.  `left T`, `right T`: the round trip over everything on the left (right) of the window, to the other node of its first (last) column, then `T`.  `stop C`: the end; `C` are the certificates for the check. -/
inductive FanAboveHumpSmallTree
  | go (A : List Wy) (T : FanAboveHumpSmallTree)
  | ask (i q : ℕ) (T T' : FanAboveHumpSmallTree)
  | pick (d : ℤ) (A B : List Wy) (T T' : FanAboveHumpSmallTree)
  | left (T : FanAboveHumpSmallTree)
  | right (T : FanAboveHumpSmallTree)
  | stop (C : List (List (List ℕ)))

/-- The data of a window: the columns `0, …, L`, the middle is column `l`; `s` in column `S` on the side `false`, `t` in column `T` on the side `d`; `cl`: the window is the whole ladder (otherwise column `0` and column `L` stand for everything on their left and on their right; with `o`, a node in column `L` is exactly there).  The factor `q` is in `[A/D, B/D]`; `EL`, `ER` are bounds for the two ends, in hundredths of the size `q ^ (M - 2)`. -/
structure FanAboveHumpSmallData where
  l : ℕ
  L : ℕ
  S : ℕ
  T : ℕ
  d : Bool
  cl : Bool
  o : Bool
  A : ℕ
  B : ℕ
  D : ℕ
  EL : ℕ
  ER : ℕ

/-! ### Certificates -/

/-- Add `k` passages for each step of a way. -/
def fanAboveHumpSmallAdd (N k : ℕ) : Wy → Bool × ℕ → List ℕ → List ℕ
  | [], _, P => P
  | s :: r, p, P => fanAboveHumpSmallAdd N k r (Nx s p) (P.modify (Lk N s p) (· + k))
/-- Add a mixture of ways from `p`, and of their offsets. -/
def fanAboveHumpSmallMix (N : ℕ) (p : Bool × ℕ) : List (Wy × ℤ) → List ℕ → List ℕ × ℤ → List ℕ × ℤ
  | a :: A, k :: K, q => fanAboveHumpSmallMix N p A K (fanAboveHumpSmallAdd N k a.1 p q.1, q.2 + k * a.2)
  | _, _, q => q
/-- One mixture for each move of the robot. -/
def fanAboveHumpSmallEval (N : ℕ) : List ((Bool × ℕ) × List (Wy × ℤ)) → List (List ℕ) → List ℕ × ℤ → List ℕ × ℤ
  | h :: H, K :: C, q => fanAboveHumpSmallEval N H C (fanAboveHumpSmallMix N h.1 h.2 K q)
  | _, _, q => q
/-- The weights of each mixture have the sum `8`. -/
def fanAboveHumpSmallFit : List ((Bool × ℕ) × List (Wy × ℤ)) → List (List ℕ) → Bool
  | h :: H, K :: C => (K.sum == 8 && K.length == h.2.length) && fanAboveHumpSmallFit H C
  | [], [] => true
  | _, _ => false

/-! ### Tours of a window -/

/-- What a tour can do at a column and the gap behind it: `(k, f, g, y')` are the passages of the rung, of the two side links, and the next state.  A state is `4 p + 2 p' + J`: parities of the open ends on both sides, and whether the sides are joined. -/
def fanAboveHumpSmallMoves : List (List (ℕ × ℕ × ℕ × ℕ)) :=
  [[(0, 2, 2, 0), (1, 1, 1, 7), (2, 0, 2, 0), (2, 2, 0, 0), (2, 2, 2, 1)],
    [(0, 0, 2, 0), (0, 2, 0, 0), (0, 2, 2, 1), (1, 1, 1, 7), (2, 0, 2, 0), (2, 2, 0, 0), (2, 2, 2, 1)],
    [(0, 2, 1, 2), (1, 1, 0, 4), (1, 1, 2, 5), (2, 0, 1, 2), (2, 2, 1, 3)],
    [(0, 0, 1, 2), (0, 2, 1, 3), (1, 1, 0, 4), (1, 1, 2, 5), (2, 0, 1, 2), (2, 2, 1, 3)],
    [(0, 1, 2, 4), (1, 0, 1, 2), (1, 2, 1, 3), (2, 1, 0, 4), (2, 1, 2, 5)],
    [(0, 1, 0, 4), (0, 1, 2, 5), (1, 0, 1, 2), (1, 2, 1, 3), (2, 1, 0, 4), (2, 1, 2, 5)],
    [(0, 1, 1, 6), (1, 0, 2, 0), (1, 2, 0, 0), (1, 2, 2, 1), (2, 1, 1, 7)],
    [(0, 1, 1, 7), (1, 0, 2, 0), (1, 2, 0, 0), (1, 2, 2, 1), (2, 1, 1, 7)]]
/-- The passages of the last rung: in the whole ladder (`e = 2`) all ends are closed and the sides are joined; otherwise the number of open ends has the parity `e`. -/
def fanAboveHumpSmallFin (e y : ℕ) : List ℕ :=
  if e = 2 then [[2], [0, 2], [], [], [], [], [1], [1]].getD y [] else if [0, 0, 1, 1, 1, 1, 0, 0].getD y 0 = e then [0, 1, 2] else []
/-- Excess of a link: `p / 8` passages of the robot against `t` of the tour, weight between `r.1` and `r.2`. -/
def fanAboveHumpSmallHinge (p : ℕ) (r : ℕ × ℕ) (t : ℕ) : ℤ := if 1592 * t ≤ 100 * p then ((100 * p - 1592 * t) * r.2 : ℕ) else -((1592 * t - 100 * p) * r.1 : ℕ)
/-- Size of column `i` and of the gap behind it: the first, second or third entry of `v` at distance `0`, `1`, `2` from the middle. -/
def fanAboveHumpSmallSize {α : Type} (v : α × α × α) (l i : ℕ) : α := if i = l then v.1 else if i = l + 1 ∨ i + 1 = l then v.2.1 else v.2.2
/-- Excess for `0`, `1`, `2` passages of the tour. -/
def fanAboveHumpSmallThree (p : ℕ) (r : ℕ × ℕ) (s : ℤ) : List ℤ := [fanAboveHumpSmallHinge p r 0 * s, fanAboveHumpSmallHinge p r 1 * s, fanAboveHumpSmallHinge p r 2 * s]
/-- The columns of a window with their excesses. -/
def fanAboveHumpSmallCols (v : ℤ × ℤ × ℤ) (l : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) → List (List ℤ × List ℤ × List ℤ)
  | i, p :: p₀ :: p₁ :: P, r :: r₀ :: r₁ :: R => (fanAboveHumpSmallThree p r (fanAboveHumpSmallSize v l i), fanAboveHumpSmallThree p₀ r₀ (fanAboveHumpSmallSize v l i), fanAboveHumpSmallThree p₁ r₁ (fanAboveHumpSmallSize v l i)) :: fanAboveHumpSmallCols v l (i + 1) P R
  | i, [p], [r] => [(fanAboveHumpSmallThree p r (fanAboveHumpSmallSize v l i), [], [])]
  | _, _, _ => []
/-- Excess of one column. -/
def fanAboveHumpSmallVal (c : List ℤ × List ℤ × List ℤ) (m : ℕ × ℕ × ℕ × ℕ) : ℤ := c.1.getD m.1 0 + (c.2.1.getD m.2.1 0 + c.2.2.getD m.2.2.1 0)
/-- Largest entry. -/
def fanAboveHumpSmallTop : List ℤ → ℤ
  | [] => -1000000000000
  | [a] => a
  | a :: b :: A => max a (fanAboveHumpSmallTop (b :: A))
/-- Each column with the largest excess from there on, for each state before it; the numbers in the second list are for the nodes `s` and `t`. -/
def fanAboveHumpSmallPack (e : ℕ) : List (List ℤ × List ℤ × List ℤ) → List ℕ → List ((List ℤ × List ℤ × List ℤ) × List ℤ)
  | c :: c' :: X, t :: U => (c, [0, 1, 2, 3, 4, 5, 6, 7].map fun y => fanAboveHumpSmallTop ((fanAboveHumpSmallMoves.getD (y ^^^ t) []).map fun m => fanAboveHumpSmallVal c m + (((fanAboveHumpSmallPack e (c' :: X) U).head?.map Prod.snd).getD []).getD m.2.2.2 0)) :: fanAboveHumpSmallPack e (c' :: X) U
  | [c], [t] => [(c, [0, 1, 2, 3, 4, 5, 6, 7].map fun y => fanAboveHumpSmallTop ((fanAboveHumpSmallFin e (y ^^^ t)).map fun k => c.1.getD k 0))]
  | _, _ => []
/-- **Each tour is covered by one certificate.**  A certificate is a list (one entry for each of three values of `q`) of the excess so far and the columns that follow. -/
def fanAboveHumpSmallCover : List ℕ → ℕ → List (List (ℤ × List ((List ℤ × List ℤ × List ℤ) × List ℤ))) → Bool
  | [], _, _ => false
  | t :: U, y, Z => (Z.any fun c => c.all fun v => decide (v.1 + ((v.2.head?.map Prod.snd).getD []).getD y 0 ≤ 0)) ||
      (!U.isEmpty && (fanAboveHumpSmallMoves.getD (y ^^^ t) []).all fun m => fanAboveHumpSmallCover U m.2.2.2 (Z.map fun c => c.map fun v => (v.1 + fanAboveHumpSmallVal ((v.2.head?.map Prod.fst).getD ([], [], [])) m, v.2.tail)))

namespace FanAboveHumpSmallData

/-- Three values of `q ^ 2, q, 1`: at both ends of the interval, and the mixed value. -/
def vs (X : FanAboveHumpSmallData) : List (ℤ × ℤ × ℤ) := [(X.A * X.A, X.A * X.D, X.D * X.D), (2 * (X.A * X.B), (X.A + X.B) * X.D, 2 * (X.D * X.D)), (X.B * X.B, X.B * X.D, X.D * X.D)]
/-- The nodes `s` and `t` in column `i`, as a change of the state. -/
def tm (X : FanAboveHumpSmallData) (i : ℕ) : ℕ := if X.cl = false ∧ (i = 0 ∨ i = X.L ∧ X.o = false) then 0 else 4 * (((if X.S = i then 1 else 0) + if X.T = i ∧ X.d = false then 1 else 0) % 2) + 2 * if X.T = i ∧ X.d = true then 1 else 0
/-- All these changes. -/
def tms (X : FanAboveHumpSmallData) : List ℕ := (List.range (X.L + 1)).map X.tm
/-- The number of the nodes `s`, `t` in column `i`. -/
def num (X : FanAboveHumpSmallData) (i : ℕ) : ℕ := (if X.S = i then 1 else 0) + if X.T = i then 1 else 0
/-- The number of the nodes `s`, `t` in the end on the right. -/
def numR (X : FanAboveHumpSmallData) : ℕ := if X.o then 0 else X.num X.L
/-- The states before column `0`. -/
def starts (X : FanAboveHumpSmallData) : List ℕ := if X.cl then [0] else if X.num 0 % 2 = 0 then [1, 7] else [3, 5]
/-- The kind of the end. -/
def fin (X : FanAboveHumpSmallData) : ℕ := if X.cl then 2 else X.numR % 2

/-- **The check of a leaf.** -/
def leaf (X : FanAboveHumpSmallData) (R : List (ℕ × ℕ)) (H : List ((Bool × ℕ) × List (Wy × ℤ))) (C : List (List (List ℕ))) : Bool :=
  C.all (fanAboveHumpSmallFit H) && X.starts.all fun y => fanAboveHumpSmallCover X.tms y (C.map fun K => X.vs.map fun v =>
    (100 * (fanAboveHumpSmallEval (3 * X.L + 3) H K (List.replicate (3 * X.L + 1) 0, 0)).2 * v.1 + 160 * (X.EL + X.ER : ℕ) * v.2.2,
      fanAboveHumpSmallPack X.fin (fanAboveHumpSmallCols v X.l 0 (fanAboveHumpSmallEval (3 * X.L + 3) H K (List.replicate (3 * X.L + 1) 0, 0)).1 R) X.tms))

/-- **The check of a tree**: `R` are the bounds for the weights, `H` the moves so far with the ways that were compared. -/
def check (X : FanAboveHumpSmallData) : FanAboveHumpSmallTree → Bool × ℕ → List (ℕ × ℕ) → List ((Bool × ℕ) × List (Wy × ℤ)) → Bool
  | .go A T, p, R, H => (!A.isEmpty && A.all fun r => In (3 * X.L + 3) (3 * X.L + 1) r p) && X.check T (En (A.headD []) p) R ((p, A.map (·, 0)) :: H)
  | .ask i q T T', p, R, H => X.check T p (R.modify i fun r => (r.1, q)) H && X.check T' p (R.modify i fun r => (q, r.2)) H
  | .pick d A B T T', p, R, H => ((!A.isEmpty && A.all fun r => In (3 * X.L + 3) (3 * X.L + 1) r p) && (!B.isEmpty && B.all fun r => In (3 * X.L + 3) (3 * X.L + 1) r p)) &&
      (X.check T (En (A.headD []) p) R ((p, A.map (·, 0) ++ B.map (·, d)) :: H) && X.check T' (En (B.headD []) p) R ((p, B.map (·, 0) ++ A.map (·, -d)) :: H))
  | .left T, p, R, H => X.check T (!p.1, p.2) R H
  | .right T, p, R, H => X.check T (!p.1, p.2) R H
  | .stop C, _, R, H => X.leaf R H C

/-- **The check that a tree is online**: `V` are the visited nodes; `zl`, `zr`: the ends are done. -/
def online (X : FanAboveHumpSmallData) : FanAboveHumpSmallTree → Bool × ℕ → List (Bool × ℕ) → Bool → Bool → Bool
  | .go A T, p, V, zl, zr => ((!A.isEmpty && A.all fun r => fanAboveHumpEvenBothWay X.L (X.L + 1) V r p && En r p == En (A.headD []) p) && decide ((En (A.headD []) p).2 ≤ X.L)) && X.online T (En (A.headD []) p) (En (A.headD []) p :: V) zl zr
  | .ask i _ T T', p, V, zl, zr => fanAboveHumpEvenBothSeen X.L (X.L + 1) V i && (X.online T p V zl zr && X.online T' p V zl zr)
  | .pick _ A B T T', p, V, zl, zr => (((!A.isEmpty && A.all fun r => fanAboveHumpEvenBothWay X.L (X.L + 1) V r p && En r p == En (A.headD []) p) && decide ((En (A.headD []) p).2 ≤ X.L)) && X.online T (En (A.headD []) p) (En (A.headD []) p :: V) zl zr) &&
      (((!B.isEmpty && B.all fun r => fanAboveHumpEvenBothWay X.L (X.L + 1) V r p && En r p == En (B.headD []) p) && decide ((En (B.headD []) p).2 ≤ X.L)) && X.online T' (En (B.headD []) p) (En (B.headD []) p :: V) zl zr)
  | .left T, p, V, zl, zr => (decide (p.2 = 0) && !zl) && X.online T (!p.1, p.2) ((!p.1, p.2) :: V) true zr
  | .right T, p, V, zl, zr => (decide (p.2 = X.L) && !zr) && X.online T (!p.1, p.2) ((!p.1, p.2) :: V) zl true
  | .stop _, p, V, zl, zr => (p == (X.d, X.T) && (zl && zr)) && fanAboveHumpEvenBothAll (X.L + 1) V

/-- Bound for one gap of an end that holds `k` of the nodes `s`, `t`, in hundredths of its size. -/
def rate (k : ℕ) : ℕ := if k = 0 then 352 else if k = 1 then 926 else 1102
/-- The bounds for the two ends. -/
def ends (X : FanAboveHumpSmallData) : Bool :=
  if X.cl then decide (X.EL = 0 ∧ X.ER = 0 ∧ X.L = 2 * X.l ∧ (X.l = 1 ∨ X.l = 2))
  else (decide (X.L = X.l + 2) && (decide (X.l = 1 ∧ rate (X.num 0) + 375 ≤ X.EL ∧ rate (X.num 0) * X.A + X.EL * X.D ≤ X.EL * X.A) || decide (X.l = 2 ∧ (rate (X.num 0) + 375) * X.D ≤ X.EL * X.A ∧ rate (X.num 0) * X.D + X.EL * X.D ≤ X.EL * X.A))) &&
    decide (375 ≤ X.ER ∧ rate X.numR * X.A + X.ER * X.D ≤ X.ER * X.A)
/-- **The full check.** -/
def good (X : FanAboveHumpSmallData) (T : FanAboveHumpSmallTree) : Bool :=
  (decide (X.S ≤ X.L ∧ X.T ≤ X.L ∧ 0 < X.D ∧ X.D < X.A ∧ X.A < X.B) && X.ends) &&
    (X.check T (false, X.S) (List.replicate (3 * X.L + 1) (20, 75)) [] && X.online T (false, X.S) [(false, X.S)] X.cl X.cl)

end FanAboveHumpSmallData

/-! ### The tables -/

/-- Trees: whole ladders with 3 or 5 columns, `q` in `[4, 37]`. -/
def fanAboveHumpSmallClosed : List (FanAboveHumpSmallData × FanAboveHumpSmallTree) := [
  (⟨2, 4, 0, 3, false, true, false, 4, 37, 1, 0, 0⟩, .go [[.f]] (.pick 4 [[.f]] [[.b, .r]] (.go [[.b, .b, .r]] (.go [[.f]] (.go [[.f]] (.pick 8 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.f]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8, 0, 0], [8], [8], [8], [8, 0], [8]], [[8, 0], [8], [8], [8, 0, 0, 0], [8], [8], [8], [8, 0], [8]]])))) (.pick (-12) [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r], [.f, .r, .b]] (.stop [[[8, 0], [8, 0], [8], [0, 8], [0, 0, 8, 0], [8], [8], [8], [0, 8], [8]], [[0, 8], [8, 0], [8], [0, 8], [0, 0, 0, 8], [8], [8], [8], [8, 0], [8]], [[0, 8], [8, 0], [8], [0, 8], [8, 0, 0, 0], [8], [8], [8], [8, 0], [8]]])))) (.go [[.f]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [8, 0], [0, 0, 8, 0], [8], [8], [8], [0, 8], [8]], [[8, 0], [8], [8], [8, 0], [0, 0, 0, 8], [8], [8], [8], [8, 0], [8]], [[8, 0], [8], [8], [8, 0], [8, 0, 0, 0], [8], [8], [8], [8, 0], [8]]]))))))))) (.go [[.f]] (.pick (-8) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 4 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.pick 4 [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8, 0], [8]], [[8, 0], [8], [8, 0], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [0, 8], [8]], [[8, 0], [8], [8, 0], [0, 0, 8, 0], [0, 0, 8], [0, 8, 0], [8], [0, 8], [8]]]))) (.go [[.f]] (.go [[.r]] (.go [[.b, .r], [.r, .b]] (.stop [[[0, 8], [8], [8], [0, 8], [0, 0, 0, 8], [0, 8, 0], [0, 8, 0], [8], [0, 8], [8]], [[0, 8], [8], [8], [0, 8], [0, 0, 8, 0], [8, 0, 0], [8, 0, 0], [8], [0, 8], [8]], [[0, 8], [8], [8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [0, 8], [8]], [[0, 8], [8], [8], [0, 8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [0, 8], [8]], [[8, 0], [8], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8, 0], [8]]]))))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [0, 8], [8]], [[8, 0], [8], [8], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8, 0], [8]], [[8, 0], [8], [8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8, 0], [8], [0, 8], [8]], [[8, 0], [8], [8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8, 0], [8], [0, 8], [8]]]))))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-12) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.f]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 0, 0, 8], [0, 8, 0], [0, 8, 0], [8], [8, 0], [8]], [[8, 0], [8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8, 0], [8]], [[8, 0], [8], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [0, 8], [8]]])))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [8, 0], [8]], [[8, 0], [8], [8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8, 0], [8]], [[8, 0], [8], [8], [8], [0, 8, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8, 0], [8]], [[8, 0], [8], [8], [8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [0, 8], [8]]]))))))))))),
  (⟨2, 4, 0, 4, false, true, false, 4, 37, 1, 0, 0⟩, .go [[.f]] (.pick 0 [[.f]] [[.b, .r]] (.go [[.b, .b, .r]] (.go [[.f]] (.go [[.f]] (.pick (-16) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick (-8) [[.r, .f]] [[.f]] (.go [[.r]] (.stop [[[8], [0, 8], [8], [0, 0, 0, 8], [8], [8], [8], [0, 8], [8]], [[8], [0, 8], [8], [8, 0, 0, 0], [8], [8], [8], [0, 8], [8]], [[8], [0, 8], [8], [0, 8, 0, 0], [8], [8], [8], [0, 8], [8]]])) (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8, 0], [8], [0, 0, 0, 8], [8], [8], [8], [0, 8], [8]], [[8], [8], [8, 0], [8], [8, 0, 0, 0], [8], [8], [8], [0, 8], [8]], [[8], [8], [8, 0], [8], [0, 8, 0, 0], [8], [8], [8], [0, 8], [8]]]))))) (.pick (-12) [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f], [.f, .r]] (.stop [[[0, 8], [8, 0], [8], [0, 8], [0, 0, 8, 0], [8], [8], [8], [0, 8], [8]], [[0, 8], [8, 0], [8], [0, 8], [0, 0, 0, 8], [8], [8], [8], [0, 8], [8]], [[0, 8], [8, 0], [8], [0, 8], [8, 0, 0, 0], [8], [8], [8], [0, 8], [8]]])))) (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.stop [[[8], [8, 0], [8, 0], [0, 0, 8, 0], [8], [8], [8], [0, 8], [8]], [[8], [0, 8], [8, 0], [0, 0, 0, 8], [8], [8], [8], [8, 0], [8]], [[8], [0, 8], [8, 0], [0, 8, 0, 0], [8], [8], [8], [0, 8], [8]]])) (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [0, 8], [8, 0], [0, 0, 8, 0], [8], [8], [8], [0, 8], [8]], [[8], [8], [8, 0], [8, 0], [0, 0, 0, 8], [8], [8], [8], [8, 0], [8]], [[8], [8], [8, 0], [8, 0], [0, 8, 0, 0], [8], [8], [8], [0, 8], [8]]]))))))))) (.go [[.f]] (.pick (-4) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-4) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.pick (-8) [[.r, .f]] [[.f]] (.go [[.r]] (.stop [[[8], [0, 8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8, 0], [8]], [[8], [0, 8], [8], [0, 0, 0, 8], [0, 8, 0], [8, 0, 0], [8], [8, 0], [8]]])) (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8, 0], [8]], [[8], [8], [8, 0], [8], [0, 0, 0, 8], [0, 8, 0], [8, 0, 0], [8], [8, 0], [8]], [[8], [8], [8, 0], [8], [0, 0, 8, 0], [0, 0, 8], [0, 8, 0], [8], [8, 0], [8]]]))))) (.go [[.r]] (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.stop [[[8], [8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8, 0], [8]], [[8], [8, 0], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8, 0], [8]], [[8], [0, 8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8, 0], [8], [8, 0], [8]], [[8], [8, 0], [8], [0, 0, 0, 8], [0, 0, 8], [0, 8, 0], [8], [8, 0], [8]]])) (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [0, 8], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8, 0], [8]], [[8], [8], [0, 8], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8, 0], [8]], [[8], [8], [0, 8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8, 0], [8], [0, 8], [8]], [[8], [8], [0, 8], [8], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8], [8, 0], [8]], [[8], [8], [0, 8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8, 0], [8], [0, 8], [8]], [[8], [8], [8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8, 0], [8], [0, 8], [8]], [[8], [8], [0, 8], [8], [0, 0, 0, 8], [0, 0, 8], [0, 8, 0], [8], [8, 0], [8]]]))))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8], [8], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8], [8, 0], [8]], [[8], [8], [8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8, 0], [8]], [[8], [8], [8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8, 0], [8], [8, 0], [8]], [[8], [8], [8], [8], [0, 0, 8, 0], [8, 0, 0], [0, 0, 8], [8], [8, 0], [8]], [[8], [8], [8], [8], [0, 0, 0, 8], [0, 0, 8], [0, 0, 8], [8], [8, 0], [8]], [[8], [8], [8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8, 0], [8]]]))))) (.go [[.r]] (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.stop [[[8], [8, 0], [8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8, 0], [8]], [[8], [8, 0], [8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [8, 0], [8]], [[8], [0, 8], [8], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8, 0], [8]], [[8], [8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8, 0], [8]]])) (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [0, 8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8, 0], [8]], [[8], [8], [0, 8], [8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [8, 0], [8]], [[8], [8], [8, 0], [8], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8, 0], [8]], [[8], [8], [0, 8], [8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8, 0], [8]]]))))))))))),
  (⟨2, 4, 0, 4, true, true, false, 4, 37, 1, 0, 0⟩, .go [[.r]] (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.pick 4 [[.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 4 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.pick (-8) [[.r, .f]] [[.f]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [0, 8], [8], [0, 0, 8, 0], [8, 0, 0], [8, 0, 0], [8, 0], [8], [8]], [[8], [8], [0, 8], [8], [0, 0, 0, 8], [0, 0, 8], [8, 0, 0], [8, 0], [8], [8]], [[8], [8], [0, 8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8, 0], [8], [8]], [[8], [8], [0, 8], [8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8, 0], [8], [8]]]))) (.go [[.r]] (.stop [[[8], [8, 0], [8], [0, 0, 8, 0], [8, 0, 0], [8, 0, 0], [8, 0], [8], [8]], [[8], [8, 0], [8], [0, 0, 0, 8], [0, 8, 0], [0, 8, 0], [8, 0], [8], [8]], [[8], [8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8, 0], [8], [8]], [[8], [8, 0], [8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [0, 8], [8], [8]], [[8], [8, 0], [8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8, 0], [8], [8]]])))) (.go [[.r]] (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8, 0], [8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8, 0], [8], [8]], [[8], [8], [0, 8], [8], [8, 0, 0, 0], [0, 8, 0], [0, 8, 0], [8, 0], [8], [8]], [[8], [8], [8, 0], [8], [0, 0, 8, 0], [8, 0, 0], [0, 0, 8], [8, 0], [8], [8]], [[8], [8], [8, 0], [8], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [0, 8], [8], [8]], [[8], [8], [8, 0], [8], [8, 0, 0, 0], [0, 0, 8], [8, 0, 0], [8, 0], [8], [8]], [[8], [8], [0, 8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8, 0], [8], [8]], [[8], [8], [8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8, 0], [8], [8]]]))) (.go [[.r]] (.stop [[[8], [0, 8], [8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8, 0], [8], [8]], [[8], [8, 0], [8], [8, 0, 0, 0], [0, 8, 0], [0, 8, 0], [8, 0], [8], [8]], [[8], [0, 8], [8], [0, 0, 8, 0], [8, 0, 0], [0, 0, 8], [8, 0], [8], [8]], [[8], [0, 8], [8], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [0, 8], [8], [8]], [[8], [0, 8], [8], [8, 0, 0, 0], [0, 0, 8], [8, 0, 0], [8, 0], [8], [8]], [[8], [8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8, 0], [8], [8]], [[8], [8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8, 0], [8], [8]]])))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.stop [[[8], [8], [8], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8, 0], [8], [8]], [[8], [8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8, 0], [8], [8]], [[8], [8], [8], [0, 0, 8, 0], [8, 0, 0], [0, 8, 0], [8, 0], [8], [8]], [[8], [8], [8], [0, 0, 0, 8], [0, 0, 8], [0, 8, 0], [8, 0], [8], [8]]])))) (.pick (-12) [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.stop [[[0, 8], [8, 0], [8], [0, 8], [0, 0, 0, 8], [0, 8, 0], [8, 0, 0], [8, 0], [8], [8]], [[0, 8], [8, 0], [8], [0, 8], [0, 0, 8, 0], [0, 0, 8], [0, 0, 8], [0, 8], [8], [8]], [[0, 8], [8, 0], [8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [0, 8], [8], [8]], [[8, 0], [0, 8], [8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [8, 0, 0], [0, 8], [8], [8]], [[8, 0], [0, 8], [8], [0, 8], [0, 0, 8, 0], [0, 0, 8], [8, 0, 0], [8, 0], [8], [8]], [[0, 8], [8, 0], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8, 0], [8], [8]], [[8, 0], [8, 0], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8, 0], [8], [8]]])))) (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8], [0, 8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8, 0], [8], [8]], [[8], [8], [8], [8, 0], [0, 0, 0, 8], [8, 0, 0], [0, 8, 0], [8, 0], [8], [8]], [[8], [8], [8], [8, 0], [0, 8, 0, 0], [0, 8, 0], [0, 8, 0], [8, 0], [8], [8]], [[8], [8], [8], [8, 0], [0, 0, 8, 0], [0, 0, 8], [0, 8, 0], [8, 0], [8], [8]], [[8], [8], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [0, 8, 0], [8, 0], [8], [8]]]))))))))))),
  (⟨2, 4, 1, 3, true, true, false, 4, 37, 1, 0, 0⟩, .pick 4 [[.f]] [[.b]] (.go [[.b, .b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.pick (-12) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.f]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r], [.f, .r, .b]] (.stop [[[0, 8], [8, 0], [8], [8], [0, 0, 0, 8], [8], [8], [8], [8], [0, 8]], [[0, 8], [8, 0], [8], [8], [8, 0, 0, 0], [8], [8], [8], [8], [8, 0]], [[0, 8], [8, 0], [8], [8], [0, 8, 0, 0], [8], [8], [8], [8], [8, 0]]]))))) (.go [[.f]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 0, 8, 0], [8], [8], [8], [8], [0, 8]], [[8, 0], [8], [8], [0, 0, 0, 8], [8], [8], [8], [8], [8, 0]], [[8, 0], [8], [8], [8, 0, 0, 0], [8], [8], [8], [8], [8, 0]]]))))))))) (.go [[.r]] (.go [[.f]] (.ask 4 40 (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-12) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.f]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r], [.f, .r, .b]] (.stop [[[0, 8], [8, 0], [8], [8], [0, 0, 0, 8], [0, 8, 0], [0, 8], [8], [8], [8, 0]], [[0, 8], [8, 0], [8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8], [0, 8]], [[0, 8], [8, 0], [8], [8], [0, 0, 8, 0], [8, 0, 0], [8, 0], [8], [8], [8, 0]], [[8, 0], [0, 8], [8], [8], [0, 0, 0, 8], [0, 0, 8], [8, 0], [8], [8], [0, 8]]]))))) (.pick 4 [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8, 0], [0, 0, 8, 0], [0, 8, 0], [0, 8], [8], [8], [8, 0]], [[8, 0], [8], [8, 0], [0, 0, 0, 8], [8, 0, 0], [8, 0], [8], [8], [0, 8]], [[8, 0], [8], [8, 0], [0, 8, 0, 0], [0, 8, 0], [8, 0], [8], [8], [0, 8]], [[8, 0], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8, 0]]]))) (.go [[.f]] (.go [[.r]] (.go [[.b, .r], [.r, .b]] (.stop [[[0, 8], [8], [8], [0, 8], [0, 0, 0, 8], [8, 0, 0], [8, 0], [8], [8], [0, 8]], [[0, 8], [8], [8], [0, 8], [0, 0, 8, 0], [0, 8, 0], [0, 8], [8], [8], [8, 0]], [[0, 8], [8], [8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [8, 0], [8], [8], [0, 8]], [[0, 8], [8], [8], [0, 8], [0, 0, 8, 0], [0, 0, 8], [8, 0], [8], [8], [8, 0]], [[0, 8], [8], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8, 0]]])))))))) (.ask 5 40 (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-8) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [8], [8, 0, 0, 0], [8, 0, 0], [8], [8], [8], [0, 8]], [[8, 0], [8], [8], [8], [0, 0, 0, 8], [0, 8, 0], [8], [8], [8], [8, 0]]]))))) (.go [[.f]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8, 0, 0], [8, 0, 0], [8], [8], [8], [0, 8]], [[8, 0], [8], [8], [8, 0, 0, 0], [0, 8, 0], [8], [8], [8], [8, 0]]]))))))) (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-12) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.f]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r], [.f, .r, .b]] (.stop [[[0, 8], [8, 0], [8], [8], [0, 0, 0, 8], [0, 0, 8], [8, 0], [8], [8], [8, 0]], [[0, 8], [8, 0], [8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8], [0, 8]], [[0, 8], [8, 0], [8], [8], [0, 0, 8, 0], [8, 0, 0], [8, 0], [8], [8], [8, 0]]]))))) (.pick 4 [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8, 0], [0, 0, 8, 0], [0, 8, 0], [0, 8], [8], [8], [8, 0]], [[8, 0], [8], [8, 0], [0, 0, 0, 8], [8, 0, 0], [8, 0], [8], [8], [0, 8]], [[8, 0], [8], [8, 0], [0, 8, 0, 0], [0, 8, 0], [8, 0], [8], [8], [0, 8]], [[8, 0], [8], [8, 0], [0, 0, 8, 0], [0, 0, 8], [8, 0], [8], [8], [8, 0]], [[8, 0], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8, 0]]]))) (.go [[.f]] (.go [[.r]] (.go [[.b, .r], [.r, .b]] (.stop [[[0, 8], [8], [8], [0, 8], [0, 0, 0, 8], [8, 0, 0], [8, 0], [8], [8], [0, 8]], [[0, 8], [8], [8], [0, 8], [0, 0, 8, 0], [0, 0, 8], [8, 0], [8], [8], [8, 0]], [[0, 8], [8], [8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [8, 0], [8], [8], [8, 0]], [[0, 8], [8], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8, 0]]]))))))))))))),
  (⟨2, 4, 1, 4, false, true, false, 4, 37, 1, 0, 0⟩, .pick 4 [[.f]] [[.b]] (.go [[.b, .b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8], [8], [0, 0, 0, 8], [8], [8], [8], [8], [0, 8]], [[8], [8], [8], [8], [8, 0, 0, 0], [8], [8], [8], [8], [8, 0]], [[8], [8], [8], [8], [0, 8, 0, 0], [8], [8], [8], [8], [8, 0]]]))))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.stop [[[8], [8], [8], [0, 0, 8, 0], [8], [8], [8], [8], [0, 8]], [[8], [8], [8], [0, 0, 0, 8], [8], [8], [8], [8], [8, 0]], [[8], [8], [8], [8, 0, 0, 0], [8], [8], [8], [8], [8, 0]]]))))))))) (.go [[.r]] (.go [[.f]] (.ask 4 40 (.go [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick (-8) [[.r, .f]] [[.f]] (.go [[.r]] (.stop [[[8], [0, 8], [8], [0, 0, 0, 8], [0, 8, 0], [0, 8], [8], [8], [8, 0]], [[8], [0, 8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8], [0, 8]], [[8], [0, 8], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0], [8], [8], [0, 8]]])) (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8, 0], [8], [0, 0, 0, 8], [0, 8, 0], [0, 8], [8], [8], [8, 0]], [[8], [8], [8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8], [0, 8]], [[8], [8], [8, 0], [8], [0, 0, 8, 0], [8, 0, 0], [8, 0], [8], [8], [0, 8]], [[8], [8], [8, 0], [8], [0, 0, 0, 8], [0, 0, 8], [8, 0], [8], [8], [8, 0]], [[8], [8], [8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8, 0]]]))))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.stop [[[8], [8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8], [8], [8], [8, 0]], [[8], [8], [8], [0, 0, 0, 8], [8, 0, 0], [8, 0], [8], [8], [0, 8]], [[8], [8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8], [0, 8]]]))))))) (.pick (-12) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.pick (-12) [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.stop [[[0, 8], [8, 0], [8], [0, 8], [0, 0, 0, 8], [0, 8, 0], [8, 0, 0], [8], [8], [0, 8]], [[0, 8], [8, 0], [8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8], [0, 8]], [[8, 0], [0, 8], [8], [0, 8], [0, 0, 8, 0], [0, 0, 8], [8, 0, 0], [8], [8], [8, 0]], [[0, 8], [8, 0], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8, 0]], [[8, 0], [8, 0], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8, 0]]])))) (.pick (-8) [[.r, .f]] [[.f]] (.go [[.r]] (.stop [[[8], [0, 8], [8, 0], [0, 0, 8, 0], [0, 8, 0], [8, 0, 0], [8], [8], [0, 8]], [[8], [0, 8], [8, 0], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [8], [8, 0]], [[8], [0, 8], [8, 0], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8, 0]]])) (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8, 0], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8, 0]], [[8], [8], [8, 0], [8, 0], [0, 0, 0, 8], [0, 8, 0], [8, 0, 0], [8], [8], [8, 0]]]))))) (.go [[.r]] (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.stop [[[8], [8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8, 0]], [[8], [8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8, 0]], [[8], [0, 8], [8], [0, 0, 0, 8], [0, 8, 0], [0, 8, 0], [8], [8], [8, 0]]])) (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [0, 8], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8, 0]], [[8], [8], [0, 8], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8], [8, 0]], [[8], [8], [8, 0], [8], [0, 0, 0, 8], [0, 8, 0], [0, 8, 0], [8], [8], [8, 0]]]))))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-16) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick 4 [[.r, .f]] [[.f]] (.go [[.r]] (.stop [[[8], [0, 8], [8], [0, 0, 0, 8], [8, 0, 0], [0, 0, 8], [8], [8], [8, 0]], [[8], [0, 8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8, 0]], [[8], [0, 8], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8, 0]]])) (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8, 0], [8], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8], [8], [8, 0]], [[8], [8], [8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8, 0]], [[8], [8], [8, 0], [8], [0, 0, 8, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8, 0]]]))))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.stop [[[8], [8], [8], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8], [8], [8, 0]], [[8], [8], [8], [0, 0, 8, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8, 0]], [[8], [8], [8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [8], [0, 8]], [[8], [8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8, 0]]]))))))))))),
  (⟨2, 4, 1, 4, true, true, false, 4, 37, 1, 0, 0⟩, .pick 4 [[.f]] [[.b]] (.go [[.b, .b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.stop [[[8], [8], [8], [0, 0, 0, 8], [8], [8], [8], [8], [0, 8]], [[8], [8], [8], [8, 0, 0, 0], [8], [8], [8], [8], [8, 0]], [[8], [8], [8], [0, 8, 0, 0], [8], [8], [8], [8], [8, 0]]])))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8], [8], [0, 0, 8, 0], [8], [8], [8], [8], [0, 8]], [[8], [8], [8], [8], [0, 0, 0, 8], [8], [8], [8], [8], [8, 0]], [[8], [8], [8], [8], [8, 0, 0, 0], [8], [8], [8], [8], [8, 0]]])))))))))) (.go [[.r]] (.pick 8 [[.r, .f, .f]] [[.f]] (.go [[.b, .b, .r, .f], [.b, .r]] (.go [[.f]] (.pick (-12) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.pick (-12) [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f], [.f, .r]] (.stop [[[0, 8], [8, 0], [8], [0, 8], [0, 0, 0, 8], [8], [0, 8], [0, 8], [8], [8, 0]], [[8, 0], [0, 8], [8], [0, 8], [8, 0, 0, 0], [8], [0, 8], [8, 0], [8], [8, 0]], [[0, 8], [8, 0], [8], [0, 8], [0, 0, 8, 0], [8], [8, 0], [0, 8], [8], [0, 8]], [[0, 8], [8, 0], [8], [0, 8], [8, 0, 0, 0], [8], [0, 8], [8, 0], [8], [0, 8]]])))) (.go [[.f]] (.go [[.r]] (.stop [[[8], [8], [8, 0], [0, 0, 0, 8], [8], [8, 0], [0, 8], [8], [8, 0]], [[8], [8], [8, 0], [8, 0, 0, 0], [8], [8, 0], [8, 0], [8], [8, 0]], [[8], [8], [8, 0], [0, 8, 0, 0], [8], [8, 0], [8, 0], [8], [8, 0]]])))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8], [8], [0, 0, 8, 0], [8], [0, 8], [0, 8], [8], [8, 0]], [[8], [8], [8], [8], [0, 0, 0, 8], [8], [8, 0], [8, 0], [8], [8, 0]], [[8], [8], [8], [8], [0, 8, 0, 0], [8], [8, 0], [8, 0], [8], [8, 0]]])))))))) (.pick (-12) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 4 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.stop [[[8], [8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8, 0], [8], [8, 0]], [[8], [8], [8], [0, 0, 0, 8], [0, 8, 0], [8, 0, 0], [8, 0], [8], [8, 0]]])))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8, 0], [8], [8, 0]], [[8], [8], [8], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8, 0], [8], [8, 0]], [[8], [8], [8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8, 0], [8, 0], [8], [0, 8]], [[8], [8], [8], [8], [0, 0, 0, 8], [0, 0, 8], [0, 0, 8], [0, 8], [8], [8, 0]]]))))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-12) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick (-8) [[.r, .f]] [[.f]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [0, 8], [8], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8, 0], [8], [8, 0]], [[8], [8], [0, 8], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8, 0], [8], [8, 0]], [[8], [8], [0, 8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8, 0], [8, 0], [8], [8, 0]], [[8], [8], [0, 8], [8], [0, 0, 8, 0], [8, 0, 0], [0, 0, 8], [8, 0], [8], [8, 0]]]))) (.go [[.r]] (.stop [[[8], [8, 0], [8], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8, 0], [8], [8, 0]], [[8], [8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8, 0], [8], [8, 0]], [[8], [8, 0], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8, 0], [8, 0], [8], [8, 0]], [[8], [8, 0], [8], [0, 0, 8, 0], [8, 0, 0], [0, 0, 8], [8, 0], [8], [8, 0]]])))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8, 0], [8], [8, 0]], [[8], [8], [8], [8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8, 0], [8], [8, 0]], [[8], [8], [8], [8], [0, 8, 0, 0], [0, 8, 0], [8, 0, 0], [8, 0], [8], [8, 0]], [[8], [8], [8], [8], [0, 0, 8, 0], [0, 0, 8], [8, 0, 0], [8, 0], [8], [8, 0]], [[8], [8], [8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8, 0], [8], [8, 0]]]))))))))))),
  (⟨2, 4, 4, 0, false, true, false, 4, 37, 1, 0, 0⟩, .go [[.r]] (.pick (-4) [[.b]] [[.r, .b]] (.go [[.r], [.f, .r, .b]] (.pick 4 [[.r, .b], [.f, .r, .b, .b]] [[.b]] (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b]] (.stop [[[8], [8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8], [8]], [[8], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8], [8]]]))))))) (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r], [.b, .r, .b], [.r, .b, .b]] (.stop [[[8, 0, 0], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8], [8]], [[8, 0, 0], [8], [8], [8], [8], [8], [8, 0, 0], [0, 8], [0, 8], [8]], [[8, 0, 0], [8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8], [8]]]))))))))) (.go [[.r], [.f, .r, .b]] (.pick (-4) [[.b]] [[.r, .b], [.f, .r, .b, .b]] (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b]] (.stop [[[8], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8], [8]], [[8], [8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [8, 0], [8]], [[8], [8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8], [8]]]))))))) (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r], [.b, .r, .b], [.r, .b, .b]] (.stop [[[8, 0, 0], [8], [8], [8], [8], [8], [0, 0, 8], [8, 0], [8, 0], [8]], [[8, 0, 0], [8], [8], [8], [8], [8], [0, 8, 0], [0, 8], [0, 8], [8]], [[8, 0, 0], [8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8], [8]]]))))))))))),
  (⟨2, 4, 4, 0, true, true, false, 4, 37, 1, 0, 0⟩, .go [[.r]] (.pick 0 [[.b]] [[.r, .b]] (.go [[.r], [.f, .r, .b]] (.pick 8 [[.r, .b], [.f, .r, .b, .b]] [[.b]] (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r], [.b, .r, .b], [.r, .b, .b]] (.stop [[[8, 0, 0], [8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [8, 0], [8]], [[8, 0, 0], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [8, 0], [8]]]))))))) (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b]] (.stop [[[8], [8], [8], [8], [8], [8], [0, 0, 8], [8, 0], [8, 0], [8]], [[8], [8], [8], [8], [8], [8], [8, 0, 0], [0, 8], [8, 0], [8]]]))))))))) (.go [[.r], [.f, .r, .b]] (.pick 4 [[.b]] [[.r, .b], [.f, .r, .b, .b]] (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r], [.b, .r, .b], [.r, .b, .b]] (.stop [[[8, 0, 0], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8], [8]], [[8, 0, 0], [8], [8], [8], [8], [8], [8, 0, 0], [0, 8], [0, 8], [8]], [[8, 0, 0], [8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8], [8]]]))))))) (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b]] (.stop [[[8], [8], [8], [8], [8], [8], [0, 8, 0], [0, 8], [0, 8], [8]], [[8], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8], [8]], [[8], [8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8], [8]]]))))))))))),
  (⟨2, 4, 4, 1, false, true, false, 4, 37, 1, 0, 0⟩, .go [[.r]] (.pick (-4) [[.b]] [[.r, .b]] (.go [[.r], [.f, .r, .b]] (.pick 4 [[.r, .b], [.f, .r, .b, .b]] [[.b]] (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8], [8]], [[8], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8], [8]]]))))))) (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f], [.b, .r], [.r, .b]] (.stop [[[8, 0, 0], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8], [8]], [[8, 0, 0], [8], [8], [8], [8], [8], [8, 0, 0], [0, 8], [0, 8], [8]], [[8, 0, 0], [8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8], [8]]]))))))))) (.go [[.r], [.f, .r, .b]] (.pick (-4) [[.b]] [[.r, .b], [.f, .r, .b, .b]] (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8], [8]], [[8], [8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [8, 0], [8]], [[8], [8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8], [8]]]))))))) (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f], [.b, .r], [.r, .b]] (.stop [[[0, 8, 0], [8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [8, 0], [8]], [[8, 0, 0], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [8, 0], [8]]]))))))))))),
  (⟨2, 4, 4, 1, true, true, false, 4, 37, 1, 0, 0⟩, .go [[.r]] (.pick 0 [[.b]] [[.r, .b]] (.go [[.r], [.f, .r, .b]] (.pick 8 [[.r, .b], [.f, .r, .b, .b]] [[.b]] (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f], [.b, .r], [.r, .b]] (.stop [[[0, 8, 0], [8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [8, 0], [8]], [[8, 0, 0], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [8, 0], [8]]]))))))) (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [0, 0, 8], [8, 0], [8, 0], [8]], [[8], [8], [8], [8], [8], [8], [8, 0, 0], [0, 8], [8, 0], [8]]]))))))))) (.go [[.r], [.f, .r, .b]] (.pick 8 [[.b]] [[.r, .b], [.f, .r, .b, .b]] (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f], [.b, .r], [.r, .b]] (.stop [[[8, 0, 0], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8], [8]], [[8, 0, 0], [8], [8], [8], [8], [8], [8, 0, 0], [0, 8], [0, 8], [8]], [[8, 0, 0], [8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8], [8]]]))))))) (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [0, 8, 0], [0, 8], [0, 8], [8]], [[8], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8], [8]], [[8], [8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8], [8]]]))))))))))),
  (⟨2, 4, 4, 2, false, true, false, 4, 37, 1, 0, 0⟩, .go [[.r]] (.pick (-12) [[.b]] [[.r, .b]] (.go [[.r], [.f, .r, .b]] (.pick 12 [[.r, .b], [.f, .r, .b, .b]] [[.b]] (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.stop [[[8], [8], [8], [8], [8], [0, 8, 0], [0, 8], [0, 8], [8]], [[8], [8], [8], [8], [8], [0, 0, 8], [8, 0], [0, 8], [8]], [[8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8], [8]]])))))) (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r], [.f, .r, .b]] (.stop [[[8, 0, 0, 0], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8], [8]], [[8, 0, 0, 0], [8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8], [8]], [[8, 0, 0, 0], [8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8], [8]]]))))))))) (.go [[.r], [.f, .r, .b]] (.pick 16 [[.b]] [[.r, .b], [.f, .r, .b, .b]] (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.stop [[[8], [8], [8], [8], [8], [0, 0, 8], [8, 0], [8, 0], [8]], [[8], [8], [8], [8], [8], [8, 0, 0], [0, 8], [8, 0], [8]]])))))) (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r], [.f, .r, .b]] (.stop [[[8, 0, 0, 0], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [8, 0], [8]], [[0, 8, 0, 0], [8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [8, 0], [8]]]))))))))))),
  (⟨2, 4, 4, 2, true, true, false, 4, 37, 1, 0, 0⟩, .go [[.r]] (.pick 4 [[.b]] [[.r, .b]] (.go [[.r], [.f, .r, .b]] (.pick (-16) [[.r, .b], [.f, .r, .b, .b]] [[.b]] (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r], [.f, .r, .b]] (.stop [[[8, 0, 0, 0], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [8, 0], [8]], [[8, 0, 0, 0], [8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [8, 0], [8]]]))))))) (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.stop [[[8], [8], [8], [8], [8], [0, 0, 8], [8, 0], [8, 0], [8]], [[8], [8], [8], [8], [8], [8, 0, 0], [0, 8], [8, 0], [8]]])))))))) (.go [[.r], [.f, .r, .b]] (.pick (-16) [[.b]] [[.r, .b], [.f, .r, .b, .b]] (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r], [.f, .r, .b]] (.stop [[[8, 0, 0, 0], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8], [8]], [[8, 0, 0, 0], [8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8], [8]], [[8, 0, 0, 0], [8], [8], [8], [8], [8], [8, 0, 0], [0, 8], [0, 8], [8]]]))))))) (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.stop [[[8], [8], [8], [8], [8], [0, 8, 0], [0, 8], [0, 8], [8]], [[8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8], [8]], [[8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8], [8]]])))))))))),
  (⟨1, 2, 0, 0, true, true, false, 4, 37, 1, 0, 0⟩, .go [[.f]] (.pick 32 [[.f]] [[.b, .r]] (.go [[.r]] (.pick 4 [[.b], [.r, .b, .r]] [[.r, .b, .b, .r]] (.go [[.b]] (.stop [[[8], [8, 0, 0], [8], [0, 8], [8]], [[8], [0, 0, 8], [8], [8, 0], [8]]])) (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [0, 8, 0], [8], [0, 8], [8]], [[8], [8], [8, 0, 0], [8], [8, 0], [8]]]))))) (.go [[.f]] (.go [[.f]] (.go [[.r]] (.go [[.b, .b, .r], [.b, .r, .b], [.r, .b, .b]] (.stop [[[8, 0, 0], [8], [8], [8], [0, 8], [8]], [[0, 0, 8], [8], [8], [8], [8, 0], [8]]]))))))),
  (⟨1, 2, 0, 1, false, true, false, 4, 37, 1, 0, 0⟩, .go [[.r]] (.go [[.f]] (.pick 24 [[.f]] [[.b, .r, .f], [.r]] (.go [[.r]] (.go [[.b], [.r, .b, .b, .r, .f], [.r, .b, .r]] (.stop [[[0, 8, 0], [8], [8, 0, 0], [8], [8]], [[8, 0, 0], [8], [0, 8, 0], [8], [8]]]))) (.pick (-20) [[.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.go [[.b], [.r, .b, .b, .r, .f], [.r, .b, .r]] (.stop [[[0, 0, 8], [8], [8, 0, 0], [0, 0, 8], [8], [8]], [[8, 0, 0], [8], [0, 0, 8], [0, 0, 8], [8], [8]], [[0, 8, 0], [8], [8, 0, 0], [0, 0, 8], [8], [8]]]))) (.go [[.r]] (.go [[.b, .b, .r, .f], [.b, .r], [.r, .b]] (.stop [[[0, 8, 0], [8], [0, 8, 0], [0, 0, 8], [8], [8]], [[0, 0, 8], [8], [8, 0, 0], [0, 0, 8], [8], [8]], [[8, 0, 0], [8], [0, 8, 0], [0, 0, 8], [8], [8]], [[0, 0, 8], [8], [8, 0, 0], [8, 0, 0], [8], [8]]]))))))),
  (⟨1, 2, 0, 1, true, true, false, 4, 37, 1, 0, 0⟩, .pick 4 [[.f]] [[.r]] (.pick 8 [[.f]] [[.b, .r]] (.go [[.r]] (.pick (-28) [[.b], [.r, .b, .r]] [[.r, .b, .b, .r]] (.go [[.b]] (.go [[.f]] (.stop [[[8], [8], [8, 0, 0], [8], [0, 8], [8, 0]], [[8], [8], [0, 0, 8], [8], [0, 8], [8, 0]]]))) (.go [[.f]] (.stop [[[8], [0, 8, 0], [8], [0, 8], [8, 0]], [[8], [8, 0, 0], [8], [0, 8], [8, 0]]])))) (.pick 16 [[.r, .f, .f]] [[.f]] (.go [[.r]] (.go [[.b], [.r, .b, .b, .r, .f], [.r, .b, .r]] (.stop [[[8, 0, 0], [8], [0, 8], [8, 0], [8, 0]], [[0, 8, 0], [8], [0, 8], [8, 0], [8, 0]]]))) (.pick (-16) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.go [[.b, .b, .r, .f], [.b, .r], [.r, .b]] (.stop [[[0, 8, 0], [8], [0, 8, 0], [8, 0], [0, 8], [8, 0]], [[0, 0, 8], [8], [8, 0, 0], [8, 0], [8, 0], [8, 0]], [[8, 0, 0], [8], [0, 8, 0], [8, 0], [0, 8], [8, 0]]]))) (.go [[.r]] (.go [[.b], [.r, .b, .b, .r, .f], [.r, .b, .r]] (.stop [[[0, 0, 8], [8], [8, 0, 0], [8, 0], [0, 8], [8, 0]], [[8, 0, 0], [8], [0, 0, 8], [8, 0], [8, 0], [8, 0]], [[0, 8, 0], [8], [8, 0, 0], [8, 0], [0, 8], [8, 0]]])))))) (.go [[.r, .f]] (.pick 16 [[.f]] [[.b, .r, .f], [.r]] (.go [[.r]] (.go [[.b], [.r, .b, .b, .r, .f], [.r, .b, .r]] (.stop [[[8, 0, 0], [8], [0, 8, 0], [8], [0, 8]], [[0, 8, 0], [8], [8, 0, 0], [8], [0, 8]]]))) (.pick (-32) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.go [[.b, .b, .r, .f], [.b, .r], [.r, .b]] (.stop [[[0, 8, 0], [8], [0, 0, 8], [0, 0, 8], [8], [0, 8]], [[0, 0, 8], [8], [8, 0, 0], [0, 0, 8], [8], [0, 8]], [[0, 0, 8], [8], [8, 0, 0], [8, 0, 0], [8], [0, 8]], [[8, 0, 0], [8], [0, 8, 0], [0, 0, 8], [8], [0, 8]]]))) (.go [[.r]] (.go [[.b], [.r, .b, .b, .r, .f], [.r, .b, .r]] (.stop [[[8, 0, 0], [8], [0, 0, 8], [0, 8, 0], [8], [0, 8]], [[8, 0, 0], [8], [0, 0, 8], [0, 0, 8], [8], [0, 8]], [[0, 0, 8], [8], [0, 8, 0], [0, 0, 8], [8], [0, 8]], [[8, 0, 0], [8], [0, 0, 8], [8, 0, 0], [8], [0, 8]], [[0, 8, 0], [8], [8, 0, 0], [0, 0, 8], [8], [0, 8]]]))))))),
  (⟨1, 2, 0, 2, false, true, false, 4, 37, 1, 0, 0⟩, .pick 4 [[.f]] [[.r]] (.pick (-8) [[.r]] [[.b, .r]] (.go [[.b]] (.pick (-16) [[.f, .f]] [[.r, .f, .f], [.f, .r, .f]] (.go [[.r]] (.stop [[[8], [0, 0, 8], [8], [0, 8], [0, 8]], [[8], [8, 0, 0], [8], [0, 8], [8, 0]], [[8], [0, 8, 0], [8], [0, 8], [8, 0]]])) (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [0, 0, 8], [8], [0, 8], [0, 8]], [[8], [8], [0, 8, 0], [8], [0, 8], [0, 8]], [[8], [8], [8, 0, 0], [8], [0, 8], [8, 0]]]))))) (.go [[.f]] (.pick 4 [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.stop [[[8], [0, 0, 8], [8], [8, 0], [0, 8]], [[8], [8, 0, 0], [8], [8, 0], [8, 0]], [[8], [0, 8, 0], [8], [8, 0], [8, 0]]])) (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [0, 8, 0], [8], [8, 0], [0, 8]], [[8], [8], [0, 0, 8], [8], [8, 0], [8, 0]], [[8], [8], [8, 0, 0], [8], [8, 0], [8, 0]]])))))) (.pick (-8) [[.f]] [[.r, .f]] (.go [[.b, .r, .f], [.r]] (.pick 0 [[.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.stop [[[8], [0, 8, 0], [8, 0], [8, 0], [0, 8]], [[8], [0, 0, 8], [8, 0], [8, 0], [8, 0]], [[8], [8, 0, 0], [8, 0], [0, 8], [0, 8]]])) (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [0, 0, 8], [8, 0], [8, 0], [0, 8]], [[8], [8], [8, 0, 0], [8, 0], [8, 0], [8, 0]], [[8], [8], [0, 8, 0], [8, 0], [0, 8], [0, 8]]]))))) (.go [[.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.stop [[[8], [0, 0, 8], [8, 0], [0, 8], [8, 0]], [[8], [8, 0, 0], [8, 0], [0, 8], [0, 8]], [[8], [0, 8, 0], [8, 0], [8, 0], [8, 0]]])) (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [0, 8, 0], [8, 0], [0, 8], [8, 0]], [[8], [8], [0, 0, 8], [8, 0], [0, 8], [0, 8]], [[8], [8], [8, 0, 0], [8, 0], [8, 0], [8, 0]]]))))))),
  (⟨1, 2, 0, 2, true, true, false, 4, 37, 1, 0, 0⟩, .pick 4 [[.f]] [[.r]] (.pick (-8) [[.r]] [[.b, .r]] (.go [[.b]] (.pick (-28) [[.f, .f]] [[.r, .f, .f], [.f, .r, .f]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [0, 0, 8], [8], [0, 8], [0, 8]], [[8], [8], [8, 0, 0], [8], [0, 8], [8, 0]], [[8], [8], [0, 8, 0], [8], [0, 8], [8, 0]]]))) (.go [[.r]] (.stop [[[8], [0, 0, 8], [8], [0, 8], [8, 0]], [[8], [0, 8, 0], [8], [0, 8], [0, 8]], [[8], [8, 0, 0], [8], [0, 8], [8, 0]]])))) (.go [[.f]] (.pick (-20) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [0, 0, 8], [8], [8, 0], [0, 8]], [[8], [8], [8, 0, 0], [8], [8, 0], [8, 0]], [[8], [8], [0, 8, 0], [8], [8, 0], [8, 0]]]))) (.go [[.r]] (.stop [[[8], [0, 0, 8], [8], [8, 0], [8, 0]], [[8], [0, 8, 0], [8], [8, 0], [0, 8]], [[8], [8, 0, 0], [8], [8, 0], [8, 0]]]))))) (.pick (-8) [[.f]] [[.r, .f]] (.go [[.b, .r, .f], [.r]] (.pick (-24) [[.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8, 0, 0], [8, 0], [0, 8], [0, 8]], [[8], [8], [0, 8, 0], [8, 0], [8, 0], [0, 8]], [[8], [8], [0, 0, 8], [0, 8], [8, 0], [8, 0]], [[8], [8], [0, 0, 8], [8, 0], [0, 8], [0, 8]]]))) (.go [[.r]] (.stop [[[8], [0, 0, 8], [8, 0], [8, 0], [0, 8]], [[8], [8, 0, 0], [8, 0], [8, 0], [8, 0]], [[8], [0, 8, 0], [8, 0], [0, 8], [0, 8]]])))) (.go [[.b, .r, .f], [.r]] (.ask 5 40 (.pick (-16) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8, 0, 0], [8, 0], [8, 0], [0, 8]], [[8], [8], [0, 0, 8], [8, 0], [0, 8], [8, 0]]]))) (.go [[.r]] (.stop [[[8], [0, 8, 0], [8, 0], [0, 8], [8, 0]], [[8], [0, 0, 8], [8, 0], [0, 8], [0, 8]], [[8], [8, 0, 0], [8, 0], [0, 8], [0, 8]]]))) (.pick (-32) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [0, 0, 8], [8, 0], [0, 8], [8, 0]], [[8], [8], [8, 0, 0], [8, 0], [8, 0], [0, 8]], [[8], [8], [0, 8, 0], [8, 0], [0, 8], [8, 0]]]))) (.go [[.r]] (.stop [[[8], [0, 8, 0], [8, 0], [0, 8], [0, 8]], [[8], [0, 0, 8], [8, 0], [8, 0], [0, 8]], [[8], [8, 0, 0], [8, 0], [0, 8], [0, 8]]]))))))),
  (⟨1, 2, 1, 0, false, true, false, 4, 37, 1, 0, 0⟩, .pick 32 [[.f]] [[.b]] (.go [[.r]] (.pick 12 [[.b], [.r, .b, .r]] [[.r, .b, .b]] (.go [[.b]] (.go [[.r]] (.stop [[[8], [8], [8, 0, 0], [8], [0, 8]], [[8], [8], [0, 0, 8], [8], [8, 0]]]))) (.go [[.r]] (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[8, 0], [8], [8], [0, 8, 0], [8], [8, 0]]])))))) (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.r]] (.go [[.b, .b], [.r, .b, .b, .r], [.r, .b, .r, .b]] (.stop [[[0, 8, 0], [8], [8], [8], [8], [8, 0]], [[8, 0, 0], [8], [8], [8], [8], [0, 8]]]))))))),
  (⟨1, 2, 1, 0, true, true, false, 4, 37, 1, 0, 0⟩, .pick 8 [[.f]] [[.b]] (.go [[.r]] (.pick (-8) [[.b], [.r, .b, .r]] [[.r, .b, .b]] (.go [[.b]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8], [8, 0, 0], [8], [0, 8]]])))) (.go [[.r]] (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [0, 8, 0], [8], [0, 8]], [[8], [8], [8], [8, 0, 0], [8], [0, 8]]])))))) (.pick 32 [[.f, .f]] [[.r]] (.go [[.r]] (.pick 4 [[.b], [.r, .b, .r]] [[.r, .b, .b, .r]] (.go [[.b]] (.stop [[[8], [8, 0, 0], [8], [0, 8], [8, 0]], [[8], [0, 0, 8], [8], [8, 0], [8, 0]]])) (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [0, 8, 0], [8], [0, 8], [8, 0]], [[8], [8], [8, 0, 0], [8], [8, 0], [8, 0]]]))))) (.go [[.f]] (.pick (-24) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.go [[.b, .b, .r], [.b, .r, .b], [.r, .b, .b]] (.stop [[[0, 0, 8], [8], [8, 0, 0], [8], [8, 0], [8, 0]], [[8, 0, 0], [8], [0, 0, 8], [8], [0, 8], [8, 0]]]))) (.go [[.r]] (.go [[.b, .b], [.r, .b, .b, .r], [.r, .b, .r, .b]] (.stop [[[8, 0, 0], [8], [0, 0, 8], [8], [8, 0], [8, 0]], [[0, 8, 0], [8], [0, 8, 0], [8], [0, 8], [8, 0]], [[0, 8, 0], [8], [8, 0, 0], [8], [0, 8], [0, 8]]]))))))),
  (⟨1, 2, 1, 1, true, true, false, 4, 37, 1, 0, 0⟩, .pick 20 [[.f]] [[.b]] (.go [[.r]] (.pick (-28) [[.b], [.r, .b, .r]] [[.r, .b, .b]] (.go [[.b]] (.go [[.r]] (.go [[.r, .f], [.f, .r]] (.stop [[[8, 0], [8], [8], [0, 0, 8], [8], [8, 0]], [[8, 0], [8], [8], [8, 0, 0], [8], [0, 8]]])))) (.go [[.r]] (.go [[.f]] (.stop [[[8], [8], [0, 8, 0], [8], [0, 8]], [[8], [8], [8, 0, 0], [8], [8, 0]]]))))) (.pick 20 [[.f, .f]] [[.r]] (.go [[.r]] (.pick (-32) [[.b], [.r, .b, .r]] [[.r, .b, .b, .r]] (.go [[.b]] (.go [[.f]] (.stop [[[8], [8], [8, 0, 0], [8], [0, 8], [8, 0]], [[8], [8], [0, 0, 8], [8], [8, 0], [0, 8]]]))) (.go [[.f]] (.stop [[[8], [0, 8, 0], [8], [0, 8], [8, 0]], [[8], [8, 0, 0], [8], [8, 0], [0, 8]]])))) (.pick 20 [[.r, .f, .f]] [[.f]] (.go [[.r]] (.go [[.b], [.r, .b, .b, .r, .f], [.r, .b, .r]] (.stop [[[8, 0, 0], [8], [0, 8], [8, 0], [8, 0]], [[0, 8, 0], [8], [0, 8], [0, 8], [0, 8]]]))) (.pick (-28) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.go [[.b, .b, .r, .f], [.b, .r], [.r, .b]] (.stop [[[0, 0, 8], [8], [8, 0, 0], [8, 0], [8, 0], [8, 0]], [[8, 0, 0], [8], [0, 8, 0], [8, 0], [0, 8], [0, 8]]]))) (.go [[.r]] (.go [[.b], [.r, .b, .b, .r, .f], [.r, .b, .r]] (.stop [[[8, 0, 0], [8], [0, 0, 8], [8, 0], [8, 0], [8, 0]], [[0, 8, 0], [8], [8, 0, 0], [8, 0], [0, 8], [0, 8]]]))))))),
  (⟨1, 2, 1, 2, false, true, false, 4, 37, 1, 0, 0⟩, .go [[.b]] (.go [[.r]] (.go [[.f]] (.pick 4 [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.stop [[[8], [0, 8, 0], [8], [8], [8]], [[8], [8, 0, 0], [8], [8], [8]]])) (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [8, 0, 0], [8], [8], [8]], [[8], [8], [0, 0, 8], [8], [8], [8]]]))))))),
  (⟨1, 2, 1, 2, true, true, false, 4, 37, 1, 0, 0⟩, .go [[.b]] (.go [[.r]] (.go [[.f]] (.pick (-4) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.go [[.r]] (.stop [[[8], [8], [0, 8, 0], [8], [8], [8]], [[8], [8], [8, 0, 0], [8], [8], [8]]]))) (.go [[.r]] (.stop [[[8], [8, 0, 0], [8], [8], [8]], [[8], [0, 0, 8], [8], [8], [8]]])))))),
  (⟨1, 2, 2, 0, false, true, false, 4, 37, 1, 0, 0⟩, .go [[.r]] (.pick 0 [[.b]] [[.r, .b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [0, 8], [8]], [[8], [8], [8], [8], [8, 0], [8]]]))))) (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[8, 0], [8], [8], [8], [8, 0], [8]], [[8, 0], [8], [8], [8], [0, 8], [8]]]))))))),
  (⟨1, 2, 2, 0, true, true, false, 4, 37, 1, 0, 0⟩, .go [[.r]] (.pick 8 [[.b]] [[.r, .b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[8, 0], [8], [8], [8], [0, 8], [8]], [[8, 0], [8], [8], [8], [8, 0], [8]]]))))) (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8, 0], [8]], [[8], [8], [8], [8], [0, 8], [8]]]))))))),
  (⟨1, 2, 2, 1, false, true, false, 4, 37, 1, 0, 0⟩, .go [[.r]] (.pick 16 [[.b]] [[.r, .b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.stop [[[8], [8], [8], [0, 8], [8]], [[8], [8], [8], [8, 0], [8]]])))) (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.b, .r, .f], [.r], [.f, .r, .b]] (.stop [[[8, 0, 0], [8], [8], [8], [0, 8], [8]], [[8, 0, 0], [8], [8], [8], [8, 0], [8]]]))))))),
  (⟨1, 2, 2, 1, true, true, false, 4, 37, 1, 0, 0⟩, .go [[.r]] (.pick (-16) [[.b]] [[.r, .b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.b, .r, .f], [.r], [.f, .r, .b]] (.stop [[[8, 0, 0], [8], [8], [8], [0, 8], [8]], [[8, 0, 0], [8], [8], [8], [8, 0], [8]]]))))) (.go [[.b]] (.go [[.r]] (.go [[.f]] (.stop [[[8], [8], [8], [8, 0], [8]], [[8], [8], [8], [0, 8], [8]]])))))),
  (⟨1, 2, 2, 2, true, true, false, 4, 37, 1, 0, 0⟩, .pick (-28) [[.r]] [[.b]] (.pick (-16) [[.b]] [[.r, .b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.b, .r, .f, .f], [.r, .f], [.f, .r]] (.stop [[[8, 0, 0], [8], [8], [8], [8, 0], [8, 0]], [[0, 0, 8], [8], [8], [8], [0, 8], [0, 8]]]))))) (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.stop [[[8, 0, 0], [8], [8], [8], [8, 0], [0, 8]], [[0, 0, 8], [8], [8], [8], [8, 0], [0, 8]], [[0, 0, 8], [8], [8], [8], [0, 8], [8, 0]]])))))) (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.stop [[[0, 0, 8], [8], [8], [8], [0, 8]], [[8, 0, 0], [8], [8], [8], [8, 0]]])))))),
  (⟨2, 4, 0, 3, true, true, false, 4, 37, 1, 0, 0⟩, .ask 0 40 (.go [[.f]] (.go [[.b, .r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f]] (.ask 7 40 (.go [[.f]] (.go [[.f]] (.go [[.r]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]]))))) (.ask 8 40 (.go [[.b, .b, .r, .f, .f, .f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8], [8]]])))))) (.go [[.f]] (.go [[.f]] (.go [[.r]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]])))))))))))) (.go [[.f]] (.go [[.b, .r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f]] (.ask 7 40 (.go [[.f]] (.go [[.f]] (.go [[.r]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]]))))) (.ask 8 40 (.go [[.b, .r, .f, .f]] (.go [[.f]] (.go [[.r]] (.go [[.b]] (.ask 9 40 (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8], [8]]])) (.go [[.f, .r, .b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8], [8]]]))))))) (.go [[.f]] (.go [[.f]] (.go [[.r]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]]))))))))))))),
  (⟨2, 4, 1, 3, false, true, false, 4, 37, 1, 0, 0⟩, .go [[.f]] (.go [[.b, .b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.ask 8 40 (.go [[.f]] (.go [[.f]] (.go [[.r]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]]))))) (.ask 7 40 (.go [[.b, .b, .r, .f, .f, .f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8], [8]]])))))) (.go [[.f]] (.go [[.f]] (.go [[.r]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]]))))))))))))]
/-- Trees: one column before the middle, two behind it, `q` in `[4, 37]`. -/
def fanAboveHumpSmallOneA : List (FanAboveHumpSmallData × FanAboveHumpSmallTree) := [
  (⟨1, 3, 0, 0, false, false, false, 4, 37, 1, 1477, 470⟩, .go [[.f]] (.ask 4 40 (.go [[.f]] (.pick 8 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.pick 4 [[.b], [.r, .b, .r], [.f, .r, .b, .b, .r]] [[.r, .b, .b, .r], [.f, .r, .b, .b, .b, .r]] (.go [[.b]] (.left (.stop [[[8], [0, 0, 0, 0, 8], [8, 0], [8, 0], [8], [8]], [[8], [8, 0, 0, 0, 0], [8, 0], [0, 8], [8], [8]]]))) (.go [[.f]] (.go [[.b]] (.left (.stop [[[8], [8], [0, 8, 0, 0, 0], [8, 0], [8, 0], [8], [8]], [[8], [8], [0, 0, 8, 0, 0], [8, 0], [0, 8], [8], [8]]]))))))) (.go [[.f]] (.right (.pick 4 [[.b, .b, .r], [.b, .r, .b], [.r, .b, .b], [.r, .b, .r, .b, .r]] [[.b, .b, .b, .r], [.r, .b, .r, .b, .b, .r]] (.go [[.b]] (.left (.stop [[[8], [0, 0, 0, 0, 8, 0], [8], [0, 8], [8], [8]], [[8], [0, 0, 8, 0, 0, 0], [8], [0, 8], [8], [8]]]))) (.go [[.f]] (.go [[.b]] (.left (.stop [[[8], [8], [8, 0, 0, 0, 0, 0], [8], [0, 8], [8], [8]], [[8], [8], [0, 0, 0, 0, 8, 0], [8], [0, 8], [8], [8]]]))))))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.pick 0 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.b, .b], [.r, .b, .b, .r], [.r, .b, .r, .b], [.f, .r, .b, .b, .b, .r], [.f, .r, .b, .b, .r, .b]] (.stop [[[0, 0, 0, 8, 0], [8, 0], [8, 0], [8], [8], [8], [8]], [[8, 0, 0, 0, 0], [8, 0], [8, 0], [8], [8], [8], [8]]])))) (.pick (-4) [[.r, .f]] [[.f]] (.go [[.r]] (.right (.go [[.b, .b, .b, .r], [.b, .b, .r, .b], [.b, .r, .b, .b], [.r, .b, .b, .b], [.r, .b, .r, .b, .b, .r], [.r, .b, .r, .b, .r, .b]] (.stop [[[8, 0, 0, 0, 0, 0], [8], [8, 0], [0, 8], [8], [8], [8], [8]], [[0, 0, 0, 8, 0, 0], [8], [0, 8], [8, 0], [8], [8], [8], [8]], [[0, 0, 0, 0, 8, 0], [8], [0, 8], [8, 0], [8], [8], [8], [8]]])))) (.right (.go [[.b, .b, .b, .r], [.b, .b, .r, .b], [.b, .r, .b, .b], [.r, .b, .b, .b], [.r, .b, .r, .b, .b, .r], [.r, .b, .r, .b, .r, .b]] (.stop [[[8, 0, 0, 0, 0, 0], [0, 8], [0, 8], [8], [8], [8], [8]], [[0, 0, 0, 8, 0, 0], [8, 0], [8, 0], [8], [8], [8], [8]], [[0, 0, 0, 0, 8, 0], [8, 0], [8, 0], [8], [8], [8], [8]]]))))))))))),
  (⟨1, 3, 0, 0, true, false, false, 4, 37, 1, 1477, 470⟩, .go [[.f]] (.ask 4 29 (.go [[.f]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r, .b, .b], [.f, .r, .b, .b, .b]] (.left (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8, 0], [8, 0], [8], [8], [8]]]))))))))) (.go [[.b]] (.left (.go [[.f]] (.pick (-4) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.b, .b, .r], [.b, .r, .b], [.r, .b, .b], [.f, .r, .b, .b, .b]] (.stop [[[0, 8, 0, 0], [8, 0], [8, 0], [0, 0, 8], [8], [8], [8]], [[0, 0, 0, 8], [8, 0], [8, 0], [8, 0, 0], [8], [8], [8]], [[8, 0, 0, 0], [8, 0], [8, 0], [0, 8, 0], [8], [8], [8]]])))) (.go [[.f]] (.right (.go [[.b, .b, .b], [.b, .r, .b, .b, .r], [.r, .b, .b, .b, .r], [.r, .b, .b, .r, .b], [.r, .b, .r, .b, .b]] (.stop [[[0, 0, 0, 8, 0], [8], [8, 0], [0, 0, 8], [8], [8], [8]], [[8, 0, 0, 0, 0], [8], [0, 8], [8, 0, 0], [8], [8], [8]], [[0, 0, 8, 0, 0], [8], [0, 8], [0, 8, 0], [8], [8], [8]]]))))) (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.b, .b], [.r, .b, .b, .r], [.r, .b, .r, .b], [.f, .r, .b, .b, .b, .r], [.f, .r, .b, .b, .r, .b]] (.stop [[[0, 0, 0, 8, 0], [8, 0], [8, 0], [8, 0, 0], [8], [8], [8]], [[8, 0, 0, 0, 0], [8, 0], [0, 8], [0, 0, 8], [8], [8], [8]], [[0, 8, 0, 0, 0], [8, 0], [0, 8], [8, 0, 0], [8], [8], [8]]])))) (.go [[.f]] (.right (.go [[.b, .b, .b, .r], [.b, .b, .r, .b], [.b, .r, .b, .b], [.r, .b, .b, .b], [.r, .b, .r, .b, .b, .r]] (.stop [[[0, 8, 0, 0, 0], [8], [8, 0], [0, 8, 0], [8], [8], [8]], [[0, 0, 0, 8, 0], [8], [0, 8], [0, 0, 8], [8], [8], [8]], [[8, 0, 0, 0, 0], [8], [0, 8], [8, 0, 0], [8], [8], [8]]]))))))))))),
  (⟨1, 3, 0, 1, false, false, false, 4, 37, 1, 1301, 470⟩, .left (.go [[.f]] (.pick 32 [[.f]] [[.b, .r, .f], [.r]] (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.b], [.r, .b, .b, .r, .f], [.r, .b, .r], [.f, .r, .b, .b, .b, .r, .f], [.f, .r, .b, .b, .r]] (.stop [[[0, 0, 0, 8, 0], [8, 0], [8, 0], [8, 0, 0], [8]], [[8, 0, 0, 0, 0], [8, 0], [8, 0], [8, 0, 0], [8]], [[8, 0, 0, 0, 0], [8, 0], [8, 0], [0, 8, 0], [8]]])))) (.go [[.f]] (.go [[.r]] (.right (.go [[.b, .b], [.b, .r, .b, .b, .r, .f], [.b, .r, .b, .r], [.r, .b, .b, .b, .r, .f], [.r, .b, .b, .r], [.r, .b, .r, .b]] (.stop [[[0, 0, 0, 8, 0, 0], [8], [8], [0, 8], [8, 0, 0], [8]], [[8, 0, 0, 0, 0, 0], [8], [8], [0, 8], [8, 0, 0], [8]], [[8, 0, 0, 0, 0, 0], [8], [8], [0, 8], [0, 8, 0], [8]], [[0, 0, 0, 0, 0, 8], [8], [8], [0, 8], [0, 8, 0], [8]]])))))) (.pick (-12) [[.b, .r, .f, .f], [.r, .f]] [[.f]] (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.b], [.r, .b, .b, .r, .f], [.r, .b, .r], [.f, .r, .b, .b, .b, .r, .f], [.f, .r, .b, .b, .r]] (.stop [[[8, 0, 0, 0, 0], [8, 0], [8, 0], [0, 0, 8], [0, 0, 8], [8]], [[0, 0, 0, 0, 8], [8, 0], [8, 0], [0, 8, 0], [0, 0, 8], [8]], [[0, 0, 0, 8, 0], [8, 0], [8, 0], [8, 0, 0], [0, 0, 8], [8]], [[0, 8, 0, 0, 0], [0, 8], [8, 0], [8, 0, 0], [0, 0, 8], [8]], [[0, 8, 0, 0, 0], [8, 0], [0, 8], [8, 0, 0], [0, 0, 8], [8]]])))) (.go [[.f]] (.go [[.r]] (.right (.go [[.b, .b], [.b, .r, .b, .b, .r, .f], [.b, .r, .b, .r], [.r, .b, .b, .b, .r, .f], [.r, .b, .b, .r], [.r, .b, .r, .b]] (.stop [[[0, 0, 0, 0, 8, 0], [8], [8], [0, 8], [0, 8, 0], [0, 0, 8], [8]], [[8, 0, 0, 0, 0, 0], [8], [8], [0, 8], [0, 0, 8], [0, 0, 8], [8]], [[0, 0, 0, 8, 0, 0], [8], [8], [0, 8], [8, 0, 0], [0, 0, 8], [8]], [[0, 8, 0, 0, 0, 0], [8], [8], [8, 0], [8, 0, 0], [0, 0, 8], [8]]])))))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.b, .b, .r, .f], [.b, .r], [.r, .b], [.f, .r, .b, .b]] (.stop [[[0, 8, 0, 0], [8, 0], [8], [0, 0, 8], [0, 0, 8], [8]], [[0, 0, 0, 8], [8, 0], [8], [8, 0, 0], [0, 0, 8], [8]], [[8, 0, 0, 0], [8, 0], [8], [0, 8, 0], [0, 0, 8], [8]], [[0, 0, 8, 0], [8, 0], [8], [8, 0, 0], [8, 0, 0], [8]]]))))))))),
  (⟨1, 3, 0, 1, true, false, false, 4, 37, 1, 1301, 470⟩, .go [[.r]] (.left (.go [[.f]] (.ask 4 40 (.go [[.f]] (.pick 8 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.b], [.r, .b, .b, .r, .f], [.r, .b, .r], [.f, .r, .b, .b, .b, .r, .f], [.f, .r, .b, .b, .r]] (.stop [[[0, 0, 0, 8, 0], [8, 0], [8, 0], [8], [8], [8]], [[8, 0, 0, 0, 0], [8, 0], [8, 0], [8], [8], [8]], [[0, 8, 0, 0, 0], [8, 0], [8, 0], [8], [8], [8]]])))) (.go [[.f]] (.right (.go [[.b, .b, .b, .r, .f], [.b, .b, .r], [.b, .r, .b], [.r, .b, .b], [.r, .b, .r, .b, .b, .r, .f], [.r, .b, .r, .b, .r]] (.stop [[[8, 0, 0, 0, 0, 0], [8], [0, 8], [8], [8], [8]], [[0, 0, 0, 8, 0, 0], [8], [0, 8], [8], [8], [8]], [[0, 0, 8, 0, 0, 0], [8], [0, 8], [8], [8], [8]]])))))) (.ask 4 54 (.go [[.f]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.b], [.r, .b, .b, .r, .f], [.r, .b, .r], [.f, .r, .b, .b, .r]] (.stop [[[8, 0, 0, 0], [8, 0], [8], [8], [8], [8]]])))))) (.go [[.b, .r, .f], [.r]] (.go [[.f]] (.pick 0 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.b, .b, .r, .f], [.b, .r], [.r, .b], [.f, .r, .b, .b]] (.stop [[[0, 0, 0, 8], [8, 0], [8, 0], [8], [8, 0], [8], [8]], [[0, 0, 8, 0], [8, 0], [8, 0], [8], [8, 0], [8], [8]]])))) (.pick (-4) [[.r, .f]] [[.f]] (.go [[.r]] (.right (.go [[.b, .b], [.b, .r, .b, .b, .r, .f], [.r, .b, .b, .b, .r, .f], [.r, .b, .b, .r], [.r, .b, .r, .b]] (.stop [[[8, 0, 0, 0, 0], [8], [0, 8], [0, 8], [8], [8, 0], [8], [8]], [[0, 0, 0, 0, 8], [8], [0, 8], [8, 0], [8], [8, 0], [8], [8]]])))) (.right (.go [[.b, .b], [.b, .r, .b, .b, .r, .f], [.r, .b, .b, .b, .r, .f], [.r, .b, .b, .r], [.r, .b, .r, .b]] (.stop [[[8, 0, 0, 0, 0], [8, 0], [0, 8], [8], [8, 0], [8], [8]], [[0, 0, 0, 0, 8], [8, 0], [8, 0], [8], [8, 0], [8], [8]]])))))))))))),
  (⟨1, 3, 1, 0, false, false, false, 4, 37, 1, 1301, 470⟩, .pick 32 [[.f]] [[.b]] (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.pick 24 [[.b], [.r, .b, .r], [.f, .r, .b, .b, .r]] [[.r, .b, .b], [.f, .r, .b, .b, .b]] (.go [[.b]] (.left (.stop [[[8], [8, 0, 0, 0, 0], [8, 0], [8, 0], [0, 8]], [[8], [8, 0, 0, 0, 0], [8, 0], [0, 8], [8, 0]], [[8], [0, 0, 0, 0, 8], [8, 0], [8, 0], [8, 0]]]))) (.left (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[8, 0], [8], [0, 0, 8, 0, 0], [8, 0], [8, 0], [8, 0]]]))))))) (.go [[.f]] (.right (.pick 24 [[.b, .b, .r], [.b, .r, .b], [.r, .b, .b], [.r, .b, .r, .b, .r]] [[.b, .b, .b], [.r, .b, .r, .b, .b]] (.go [[.b]] (.left (.stop [[[8], [0, 0, 8, 0, 0, 0], [8], [0, 8], [8, 0]], [[8], [0, 0, 8, 0, 0, 0], [8], [0, 8], [0, 8]], [[8], [0, 0, 0, 0, 8, 0], [8], [0, 8], [8, 0]]]))) (.left (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[8, 0], [8], [0, 0, 0, 0, 8, 0], [8], [0, 8], [8, 0]], [[8, 0], [8], [0, 0, 0, 0, 8, 0], [8], [8, 0], [0, 8]], [[8, 0], [8], [0, 8, 0, 0, 0, 0], [8], [8, 0], [8, 0]]])))))))) (.left (.go [[.f]] (.go [[.f]] (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.b, .b], [.r, .b, .b, .r], [.r, .b, .r, .b], [.f, .r, .b, .b, .b, .r], [.f, .r, .b, .b, .r, .b]] (.stop [[[0, 0, 0, 8, 0], [8, 0], [8, 0], [8], [8], [8, 0]], [[8, 0, 0, 0, 0], [8, 0], [8, 0], [8], [8], [0, 8]]])))) (.go [[.f]] (.right (.go [[.b, .b, .b, .r], [.b, .b, .r, .b], [.b, .r, .b, .b], [.r, .b, .b, .b], [.r, .b, .r, .b, .b, .r], [.r, .b, .r, .b, .r, .b]] (.stop [[[8, 0, 0, 0, 0, 0], [8], [0, 8], [8], [8], [8, 0]], [[0, 0, 0, 8, 0, 0], [8], [0, 8], [8], [8], [0, 8]], [[0, 0, 8, 0, 0, 0], [8], [0, 8], [8], [8], [0, 8]]]))))))))),
  (⟨1, 3, 1, 0, true, false, false, 4, 37, 1, 1301, 470⟩, .pick 24 [[.f]] [[.b]] (.pick 12 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.pick (-12) [[.b], [.r, .b, .r], [.f, .r, .b, .b, .r]] [[.r, .b, .b], [.f, .r, .b, .b, .b]] (.go [[.b]] (.left (.go [[.r]] (.stop [[[8], [8], [8, 0, 0, 0, 0], [8, 0], [8, 0], [0, 8]], [[8], [8], [8, 0, 0, 0, 0], [8, 0], [8, 0], [8, 0]], [[8], [8], [0, 0, 0, 0, 8], [8, 0], [8, 0], [8, 0]]])))) (.left (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [0, 0, 8, 0, 0], [8, 0], [8, 0], [0, 8]], [[8], [8], [0, 0, 8, 0, 0], [8, 0], [8, 0], [8, 0]], [[8], [8], [0, 8, 0, 0, 0], [8, 0], [8, 0], [8, 0]]]))))))) (.go [[.f]] (.go [[.r]] (.right (.pick (-12) [[.b, .b], [.b, .r, .b, .r], [.r, .b, .b, .r], [.r, .b, .r, .b]] [[.b, .r, .b, .b], [.r, .b, .b, .b]] (.go [[.b]] (.left (.go [[.r]] (.stop [[[8], [8], [0, 0, 0, 8, 0, 0], [8], [8], [0, 8], [8, 0]], [[8], [8], [8, 0, 0, 0, 0, 0], [8], [8], [0, 8], [8, 0]], [[8], [8], [0, 0, 0, 8, 0, 0], [8], [8], [0, 8], [0, 8]], [[8], [8], [0, 0, 0, 0, 0, 8], [8], [8], [0, 8], [8, 0]]])))) (.left (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [0, 0, 0, 0, 0, 8], [8], [8], [0, 8], [8, 0]], [[8], [8], [0, 0, 8, 0, 0, 0], [8], [8], [0, 8], [8, 0]], [[8], [8], [0, 0, 0, 0, 0, 8], [8], [8], [0, 8], [0, 8]], [[8], [8], [0, 8, 0, 0, 0, 0], [8], [8], [0, 8], [8, 0]]]))))))))) (.left (.go [[.f]] (.pick (-20) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.b, .b, .r], [.b, .r, .b], [.r, .b, .b], [.f, .r, .b, .b, .b]] (.stop [[[0, 0, 8, 0], [0, 8], [8], [8, 0, 0], [8], [0, 8]], [[0, 0, 0, 8], [8, 0], [8], [8, 0, 0], [8], [0, 8]], [[0, 0, 8, 0], [8, 0], [8], [8, 0, 0], [8], [0, 8]], [[0, 8, 0, 0], [8, 0], [8], [0, 0, 8], [8], [0, 8]], [[0, 0, 0, 8], [8, 0], [8], [8, 0, 0], [8], [8, 0]], [[8, 0, 0, 0], [8, 0], [8], [0, 8, 0], [8], [0, 8]]]))))) (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.b, .b], [.r, .b, .b, .r], [.r, .b, .r, .b], [.f, .r, .b, .b, .b, .r], [.f, .r, .b, .b, .r, .b]] (.stop [[[0, 0, 0, 0, 8], [8, 0], [8, 0], [0, 8, 0], [8], [0, 8]], [[8, 0, 0, 0, 0], [8, 0], [8, 0], [0, 0, 8], [8], [0, 8]], [[8, 0, 0, 0, 0], [8, 0], [8, 0], [0, 0, 8], [8], [8, 0]], [[0, 0, 0, 8, 0], [8, 0], [8, 0], [8, 0, 0], [8], [0, 8]], [[0, 8, 0, 0, 0], [8, 0], [8, 0], [8, 0, 0], [8], [0, 8]]])))) (.go [[.f]] (.right (.go [[.b, .b, .b, .r], [.b, .b, .r, .b], [.b, .r, .b, .b], [.r, .b, .b, .b], [.r, .b, .r, .b, .b, .r]] (.stop [[[0, 0, 8, 0, 0], [8], [0, 8], [0, 0, 8], [8], [0, 8]], [[0, 0, 0, 8, 0], [8], [0, 8], [0, 0, 8], [8], [0, 8]], [[0, 0, 0, 8, 0], [8], [8, 0], [0, 0, 8], [8], [8, 0]], [[0, 8, 0, 0, 0], [8], [0, 8], [0, 8, 0], [8], [0, 8]], [[8, 0, 0, 0, 0], [8], [0, 8], [8, 0, 0], [8], [0, 8]], [[0, 0, 0, 0, 8], [8], [8, 0], [8, 0, 0], [8], [0, 8]]]))))))))),
  (⟨1, 3, 1, 1, true, false, false, 4, 37, 1, 727, 470⟩, .pick 24 [[.f]] [[.b]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.pick (-32) [[.b], [.r, .b, .r], [.f, .r, .b, .b, .r]] [[.r, .b, .b], [.f, .r, .b, .b, .b]] (.go [[.b]] (.go [[.r]] (.left (.go [[.f]] (.stop [[[8], [8], [8], [0, 0, 0, 0, 8], [8, 0], [8], [8, 0]], [[8], [8], [8], [8, 0, 0, 0, 0], [8, 0], [8], [0, 8]], [[8], [8], [8], [0, 0, 0, 8, 0], [8, 0], [8], [8, 0]]]))))) (.left (.go [[.f]] (.stop [[[8], [0, 0, 8, 0, 0], [8, 0], [8], [0, 8]], [[8], [0, 8, 0, 0, 0], [8, 0], [8], [8, 0]], [[8], [8, 0, 0, 0, 0], [8, 0], [8], [8, 0]]]))))))) (.left (.ask 4 40 (.go [[.r, .f, .f]] (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.b], [.r, .b, .b, .r, .f], [.r, .b, .r], [.f, .r, .b, .b, .b, .r, .f], [.f, .r, .b, .b, .r]] (.stop [[[0, 0, 0, 8, 0], [8, 0], [8, 0], [8], [0, 8]], [[8, 0, 0, 0, 0], [8, 0], [8, 0], [8], [0, 8]], [[0, 8, 0, 0, 0], [8, 0], [0, 8], [8], [0, 8]]])))) (.go [[.f]] (.right (.go [[.b, .b, .b, .r, .f], [.b, .b, .r], [.b, .r, .b], [.r, .b, .b], [.r, .b, .r, .b, .b, .r, .f], [.r, .b, .r, .b, .r]] (.stop [[[0, 0, 8, 0, 0, 0], [8], [0, 8], [8], [0, 8]], [[0, 0, 0, 8, 0, 0], [8], [8, 0], [8], [0, 8]], [[8, 0, 0, 0, 0, 0], [8], [0, 8], [8], [0, 8]], [[0, 0, 0, 8, 0, 0], [8], [0, 8], [8], [8, 0]], [[0, 0, 8, 0, 0, 0], [8], [0, 8], [8], [8, 0]], [[0, 0, 0, 0, 8, 0], [8], [8, 0], [8], [0, 8]]])))))) (.go [[.f]] (.go [[.f]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.b, .b, .r, .f], [.b, .r], [.r, .b], [.f, .r, .b, .b]] (.stop [[[0, 0, 0, 8], [8, 0], [8], [8], [8], [8, 0]], [[8, 0, 0, 0], [0, 8], [8], [8], [8], [8, 0]]])))))))))),
  (⟨1, 3, 1, 2, false, false, false, 4, 37, 1, 727, 470⟩, .go [[.b]] (.left (.go [[.f]] (.pick 8 [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [0, 8, 0], [8], [8]], [[8, 0], [8, 0], [8, 0, 0], [8], [8]]]))) (.go [[.f]] (.right (.go [[.b, .r], [.r, .b]] (.stop [[[0, 8], [8], [0, 8], [0, 8, 0], [8], [8]], [[0, 8], [8], [0, 8], [8, 0, 0], [8], [8]], [[8, 0], [8], [0, 8], [0, 8, 0], [8], [8]]]))))) (.pick (-12) [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [0, 8], [8, 0], [8], [8, 0], [8, 0, 0], [8], [8]], [[8, 0], [0, 8], [8, 0], [8], [8, 0], [0, 0, 8], [8], [8]], [[0, 8], [0, 8], [8, 0], [8], [0, 8], [8, 0, 0], [8], [8]], [[8, 0], [8, 0], [0, 8], [8], [0, 8], [8, 0, 0], [8], [8]]])))))) (.pick (-4) [[.f]] [[.r, .f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [8, 0], [8, 0, 0], [8], [8]], [[8, 0], [8, 0], [0, 8], [0, 0, 8], [8], [8]], [[0, 8], [8, 0], [8, 0], [0, 0, 8], [8], [8]]]))) (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 8], [8, 0], [8, 0, 0], [8], [8]], [[8, 0], [8], [0, 8], [0, 8], [0, 0, 8], [8], [8]], [[0, 8], [8], [0, 8], [8, 0], [0, 0, 8], [8], [8]]])))))))))),
  (⟨1, 3, 1, 2, true, false, false, 4, 37, 1, 727, 470⟩, .go [[.b]] (.left (.go [[.f]] (.pick (-8) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r], [.f, .r, .b]] (.stop [[[0, 8], [8, 0], [8], [0, 8, 0], [8], [8]], [[0, 8], [8, 0], [8], [8, 0, 0], [8], [8]], [[8, 0], [0, 8], [8], [0, 8, 0], [8], [8]], [[8, 0], [8, 0], [8], [0, 8, 0], [8], [8]]]))))) (.pick 8 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [8, 0, 0], [8], [8]], [[8, 0], [8, 0], [0, 0, 8], [8], [8]]]))) (.go [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8], [8, 0, 0], [8], [8]], [[8, 0], [8], [8], [0, 8], [0, 0, 8], [8], [8]], [[0, 8], [8], [8], [0, 8], [8, 0, 0], [8], [8]]])))))))))),
  (⟨1, 3, 2, 0, false, false, false, 4, 37, 1, 1301, 470⟩, .pick 0 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.ask 5 54 (.pick 12 [[.b]] [[.r, .b], [.f, .r, .b, .b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [0, 8, 0], [8, 0], [8, 0]], [[8], [8], [8], [8, 0, 0], [8, 0], [8, 0]]]))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[8, 0], [8], [8], [0, 0, 8], [8, 0], [8, 0]], [[8, 0], [8], [8], [8, 0, 0], [8, 0], [8, 0]]])))))) (.pick 12 [[.b]] [[.r, .b], [.f, .r, .b, .b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [0, 0, 8], [8, 0], [8, 0]], [[8], [8], [8], [0, 8, 0], [8, 0], [8, 0]]]))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[8, 0], [8], [8], [0, 8, 0], [8, 0], [8, 0]], [[8, 0], [8], [8], [8, 0, 0], [8, 0], [0, 8]], [[0, 8], [8], [8], [0, 0, 8], [8, 0], [8, 0]]]))))))))) (.pick 4 [[.f]] [[.r, .f]] (.right (.ask 5 54 (.pick 16 [[.b, .r, .b], [.r, .b, .b]] [[.b, .b], [.r, .b, .r, .b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [0, 0, 0, 8], [8, 0], [8, 0]], [[8], [8], [8], [0, 8, 0, 0], [8, 0], [0, 8]], [[8], [8], [8], [0, 0, 8, 0], [8, 0], [0, 8]], [[8], [8], [8], [0, 0, 8, 0], [0, 8], [0, 8]], [[8], [8], [8], [8, 0, 0, 0], [0, 8], [0, 8]]]))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[8, 0], [8], [8], [0, 0, 0, 8], [8, 0], [0, 8]], [[8, 0], [8], [8], [8, 0, 0, 0], [8, 0], [8, 0]], [[8, 0], [8], [8], [0, 0, 8, 0], [0, 8], [0, 8]], [[0, 8], [8], [8], [0, 0, 0, 8], [8, 0], [8, 0]]])))))) (.go [[.b, .b], [.r, .b, .r, .b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[8, 0], [8], [8], [8, 0], [8, 0], [8, 0]], [[8, 0], [8], [8], [8, 0], [8, 0], [0, 8]], [[0, 8], [8], [8], [0, 8], [8, 0], [8, 0]], [[0, 8], [8], [8], [8, 0], [0, 8], [0, 8]]])))))))) (.right (.ask 5 54 (.pick 16 [[.b, .b], [.r, .b, .r, .b]] [[.b, .r, .b], [.r, .b, .b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [0, 0, 0, 8], [0, 8], [0, 8]], [[8], [8], [8], [0, 0, 8, 0], [0, 8], [8, 0]], [[8], [8], [8], [0, 0, 0, 8], [8, 0], [0, 8]], [[8], [8], [8], [8, 0, 0, 0], [0, 8], [0, 8]]]))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[8, 0], [8], [8], [0, 0, 8, 0], [0, 8], [0, 8]], [[8, 0], [8], [8], [8, 0, 0, 0], [0, 8], [8, 0]], [[8, 0], [8], [8], [0, 8, 0, 0], [8, 0], [0, 8]], [[0, 8], [8], [8], [0, 0, 0, 8], [8, 0], [0, 8]]])))))) (.go [[.b, .r, .b], [.r, .b, .b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[8, 0], [8], [8], [0, 8], [0, 8], [8, 0]], [[8, 0], [8], [8], [0, 8], [0, 8], [0, 8]], [[0, 8], [8], [8], [8, 0], [0, 8], [8, 0]], [[0, 8], [8], [8], [0, 8], [8, 0], [0, 8]]])))))))))),
  (⟨1, 3, 2, 0, true, false, false, 4, 37, 1, 1301, 470⟩, .ask 6 40 (.ask 4 40 (.ask 7 40 (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.pick (-12) [[.b]] [[.r, .b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[8, 0], [8], [8], [0, 8], [8, 0], [8]], [[8, 0], [8], [8], [8, 0], [8, 0], [8]], [[8, 0], [8], [8], [8, 0], [0, 8], [8]]]))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [8, 0], [8, 0], [8]], [[8], [8], [8], [0, 8], [8, 0], [8]], [[8], [8], [8], [0, 8], [0, 8], [8]]]))))))))) (.pick 8 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.pick (-12) [[.b]] [[.r, .b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[8, 0], [8], [8], [0, 8], [8, 0], [8, 0]], [[8, 0], [8], [8], [8, 0], [8, 0], [8, 0]], [[8, 0], [8], [8], [8, 0], [8, 0], [0, 8]]]))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [8, 0], [8, 0], [8, 0]], [[8], [8], [8], [0, 8], [8, 0], [8, 0]], [[8], [8], [8], [0, 8], [8, 0], [0, 8]]])))))))) (.go [[.f]] (.right (.pick (-12) [[.b, .r, .b], [.r, .b, .b]] [[.b, .b], [.r, .b, .r, .b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[8, 0], [8], [8], [0, 0, 0, 8], [8], [8, 0]], [[8, 0], [8], [8], [0, 8, 0, 0], [8], [0, 8]], [[8, 0], [8], [8], [0, 8, 0, 0], [8], [8, 0]], [[8, 0], [8], [8], [8, 0, 0, 0], [8], [0, 8]]]))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [0, 0, 0, 8], [8], [8, 0]], [[8], [8], [8], [8, 0, 0, 0], [8], [0, 8]], [[8], [8], [8], [0, 0, 0, 8], [8], [0, 8]]])))))))))) (.ask 7 40 (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.pick (-12) [[.b]] [[.r, .b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[0, 8], [8], [8], [0, 8], [0, 8], [8]], [[0, 8], [8], [8], [8, 0], [8, 0], [8]], [[8, 0], [8], [8], [8, 0], [8, 0], [8]], [[8, 0], [8], [8], [8, 0], [0, 8], [8]], [[8, 0], [8], [8], [0, 8], [8, 0], [8]]]))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [8, 0], [8, 0], [8]], [[8], [8], [8], [0, 8], [8, 0], [8]], [[8], [8], [8], [0, 8], [0, 8], [8]]]))))))))) (.pick 8 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.pick (-12) [[.b]] [[.r, .b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[0, 8], [8], [8], [0, 8], [8, 0], [0, 8]], [[0, 8], [8], [8], [8, 0], [8, 0], [8, 0]], [[8, 0], [8], [8], [8, 0], [8, 0], [8, 0]], [[8, 0], [8], [8], [8, 0], [8, 0], [0, 8]], [[8, 0], [8], [8], [0, 8], [8, 0], [0, 8]]]))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [8, 0], [8, 0], [8, 0]], [[8], [8], [8], [0, 8], [8, 0], [8, 0]], [[8], [8], [8], [0, 8], [8, 0], [0, 8]]])))))))) (.go [[.f]] (.right (.pick (-12) [[.b, .r, .b], [.r, .b, .b]] [[.b, .b], [.r, .b, .r, .b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r], [.r, .b]] (.stop [[[0, 8], [8], [8], [0, 8, 0, 0], [8], [8, 0]], [[0, 8], [8], [8], [0, 0, 8, 0], [8], [0, 8]], [[8, 0], [8], [8], [0, 8, 0, 0], [8], [0, 8]], [[8, 0], [8], [8], [0, 8, 0, 0], [8], [8, 0]], [[8, 0], [8], [8], [8, 0, 0, 0], [8], [0, 8]], [[8, 0], [8], [8], [0, 0, 0, 8], [8], [8, 0]]]))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [0, 0, 0, 8], [8], [8, 0]], [[8], [8], [8], [8, 0, 0, 0], [8], [0, 8]], [[8], [8], [8], [0, 0, 0, 8], [8], [0, 8]], [[8], [8], [8], [0, 0, 8, 0], [8], [0, 8]]]))))))))))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.pick (-12) [[.b]] [[.r, .b], [.f, .r, .b, .b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.b]] (.left (.stop [[[8], [8], [8], [8], [0, 0, 8], [8, 0], [8]], [[8], [8], [8], [8], [8, 0, 0], [8, 0], [8]]])))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [0, 8, 0], [8, 0], [8]], [[8], [8], [8], [0, 0, 8], [8, 0], [8]]]))))))))))]
/-- Trees: the same, second part (one entry only for `q` in `[6, 37]`). -/
def fanAboveHumpSmallOneB : List (FanAboveHumpSmallData × FanAboveHumpSmallTree) := [
  (⟨1, 3, 2, 2, true, false, false, 4, 37, 1, 727, 470⟩, .pick (-12) [[.f]] [[.b]] (.right (.pick (-32) [[.b], [.r, .b, .r]] [[.r, .b, .b]] (.pick (-16) [[.b]] [[.r, .b], [.f, .r, .b, .b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f], [.r, .f], [.f, .r], [.f, .f, .r, .b]] (.stop [[[8, 0, 0, 0], [8], [8], [8, 0, 0], [8, 0, 0], [8, 0]], [[0, 0, 8, 0], [8], [8], [0, 8, 0], [0, 0, 8], [8, 0]]]))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f, .r], [.b, .r, .f, .f, .f, .r, .b], [.r, .f, .r], [.r, .f, .f, .r, .b], [.f]] (.stop [[[0, 0, 8, 0, 0], [8], [8], [8, 0, 0], [0, 0, 8], [8, 0]], [[0, 0, 0, 0, 8], [8], [8], [0, 0, 8], [8, 0, 0], [0, 8]], [[0, 0, 0, 0, 8], [8], [8], [0, 0, 8], [8, 0, 0], [8, 0]], [[8, 0, 0, 0, 0], [8], [8], [8, 0, 0], [0, 0, 8], [8, 0]]])))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f, .r], [.b, .r, .f, .f, .f, .r, .b], [.r, .f, .r], [.r, .f, .f, .r, .b], [.f]] (.stop [[[0, 8, 0, 0, 0], [8], [8], [8, 0, 0], [0, 8]], [[0, 0, 0, 0, 8], [8], [8], [0, 8, 0], [0, 8]], [[0, 0, 0, 0, 8], [8], [8], [0, 8, 0], [8, 0]], [[8, 0, 0, 0, 0], [8], [8], [0, 8, 0], [0, 8]]]))))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.go [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [8, 0, 0], [8], [8], [0, 8]], [[8, 0], [8], [8], [0, 0, 8], [8], [8], [8, 0]], [[8, 0], [8], [8], [0, 0, 8], [8], [8], [0, 8]]])))))))))),
  (⟨1, 3, 2, 3, false, false, false, 4, 37, 1, 727, 1235⟩, .pick (-32) [[.r]] [[.b]] (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f, .f], [.r, .f, .f], [.f, .r, .f]] (.right (.stop [[[0, 8, 0], [8], [8], [8], [8, 0]], [[0, 0, 8], [8], [8], [8], [0, 8]], [[8, 0, 0], [8], [8], [8], [8, 0]]]))))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick 4 [[.f]] [[.r, .f]] (.right (.stop [[[8, 0], [0, 0, 8], [8], [8], [0, 8]], [[8, 0], [8, 0, 0], [8], [8], [8, 0]], [[8, 0], [0, 0, 8], [8], [8], [8, 0]]])) (.right (.go [[.r]] (.stop [[[8], [0, 8], [0, 0, 8], [8], [8], [0, 8]], [[8], [0, 8], [8, 0, 0], [8], [8], [8, 0]], [[8], [0, 8], [0, 0, 8], [8], [8], [8, 0]]]))))))))),
  (⟨1, 3, 2, 3, true, false, false, 4, 37, 1, 727, 1235⟩, .pick (-32) [[.r]] [[.b]] (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f, .f], [.r, .f, .f], [.f, .r, .f]] (.go [[.r]] (.right (.stop [[[8], [0, 8, 0], [8], [8], [8], [8, 0]], [[8], [0, 0, 8], [8], [8], [8], [0, 8]], [[8], [8, 0, 0], [8], [8], [8], [8, 0]]])))))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f, .r], [.r, .f, .r], [.f]] (.pick (-8) [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8, 0], [0, 0, 8], [8], [8], [0, 8]], [[8], [8, 0], [8, 0, 0], [8], [8], [8, 0]], [[8], [8, 0], [0, 0, 8], [8], [8], [8, 0]]]))) (.right (.stop [[[0, 8], [0, 0, 8], [8], [8], [0, 8]], [[0, 8], [8, 0, 0], [8], [8], [8, 0]], [[0, 8], [0, 0, 8], [8], [8], [8, 0]]])))))))),
  (⟨1, 3, 3, 2, false, false, false, 4, 37, 1, 727, 1235⟩, .right (.go [[.b]] (.pick (-32) [[.r], [.f, .r, .b]] [[.b]] (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f], [.r, .f], [.f, .r], [.f, .f, .r, .b]] (.stop [[[0, 8, 0, 0], [8], [8], [8], [8, 0, 0], [8]], [[0, 0, 0, 8], [8], [8], [8], [0, 0, 8], [8]], [[0, 0, 8, 0], [8], [8], [8], [0, 0, 8], [8]], [[8, 0, 0, 0], [8], [8], [8], [0, 8, 0], [8]], [[8, 0, 0, 0], [8], [8], [8], [8, 0, 0], [8]]])))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f, .r], [.b, .r, .f, .f, .f, .r, .b], [.r, .f, .r], [.r, .f, .f, .r, .b], [.f]] (.stop [[[0, 8, 0, 0, 0], [8], [8], [8, 0, 0], [8]], [[0, 0, 0, 0, 8], [8], [8], [8, 0, 0], [8]], [[8, 0, 0, 0, 0], [8], [8], [8, 0, 0], [8]], [[0, 0, 0, 0, 8], [8], [8], [0, 0, 8], [8]]])))))))),
  (⟨1, 3, 3, 2, true, false, false, 4, 37, 1, 727, 1235⟩, .right (.pick (-12) [[.b]] [[.r, .b]] (.go [[.r], [.f, .r, .b]] (.pick (-12) [[.r, .b], [.f, .r, .b, .b]] [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f], [.r, .f], [.f, .r], [.f, .f, .r, .b]] (.stop [[[0, 0, 8, 0], [8], [8], [0, 0, 8], [8, 0], [0, 8]], [[0, 8, 0, 0], [8], [8], [0, 8, 0], [0, 8], [0, 8]], [[8, 0, 0, 0], [8], [8], [0, 8, 0], [0, 8], [0, 8]], [[8, 0, 0, 0], [8], [8], [8, 0, 0], [8, 0], [0, 8]]]))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f, .r], [.b, .r, .f, .f, .f, .r, .b], [.r, .f, .r], [.r, .f, .f, .r, .b], [.f]] (.stop [[[0, 0, 0, 0, 8], [8], [8], [0, 0, 8], [0, 8], [0, 8]], [[0, 0, 0, 0, 8], [8], [8], [8, 0, 0], [8, 0], [0, 8]]]))))))) (.pick (-32) [[.r], [.f, .r, .b]] [[.b]] (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f], [.r, .f], [.f, .r], [.f, .f, .r, .b]] (.stop [[[0, 8, 0, 0], [8], [8], [8], [0, 8, 0], [8, 0]], [[0, 0, 8, 0], [8], [8], [8], [0, 0, 8], [8, 0]], [[8, 0, 0, 0], [8], [8], [8], [0, 8, 0], [8, 0]], [[8, 0, 0, 0], [8], [8], [8], [8, 0, 0], [8, 0]]])))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f, .r], [.b, .r, .f, .f, .f, .r, .b], [.r, .f, .r], [.r, .f, .f, .r, .b], [.f]] (.stop [[[0, 0, 0, 0, 8], [8], [8], [0, 0, 8], [8, 0]], [[0, 8, 0, 0, 0], [8], [8], [8, 0, 0], [8, 0]], [[8, 0, 0, 0, 0], [8], [8], [8, 0, 0], [8, 0]], [[0, 0, 0, 0, 8], [8], [8], [8, 0, 0], [8, 0]]])))))))),
  (⟨1, 3, 3, 3, false, false, false, 4, 37, 1, 727, 1470⟩, .right (.go [[.b]] (.pick (-32) [[.r], [.f, .r, .b]] [[.b]] (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f, .r, .f, .r], [.b, .r, .f, .f, .f], [.r, .f, .r, .f, .r], [.r, .f, .f], [.f, .r, .f], [.f, .f, .r]] (.stop [[[0, 0, 0, 8, 0, 0], [8], [8], [8], [8, 0, 0], [8]], [[0, 0, 0, 0, 0, 8], [8], [8], [8], [0, 0, 8], [8]], [[0, 0, 0, 0, 8, 0], [8], [8], [8], [0, 0, 8], [8]], [[0, 8, 0, 0, 0, 0], [8], [8], [8], [0, 8, 0], [8]]])))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f, .r], [.b, .r, .f, .f, .f, .r, .b], [.r, .f, .r], [.r, .f, .f, .r, .b], [.f]] (.go [[.r, .f, .r], [.f]] (.stop [[[0, 8], [0, 8, 0, 0, 0], [8], [8], [8, 0, 0], [8]], [[0, 8], [0, 0, 0, 0, 8], [8], [8], [8, 0, 0], [8]], [[0, 8], [0, 0, 0, 0, 8], [8], [8], [0, 0, 8], [8]]]))))))))),
  (⟨1, 3, 3, 3, true, false, false, 4, 37, 1, 727, 1470⟩, .go [[.r]] (.right (.go [[.b]] (.pick (-32) [[.r], [.f, .r, .b]] [[.b]] (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f, .r, .f, .r], [.b, .r, .f, .f, .f], [.r, .f, .r, .f, .r], [.r, .f, .f], [.f, .r, .f], [.f, .f, .r]] (.stop [[[0, 0, 0, 8, 0, 0], [8], [8], [8], [8, 0, 0], [8], [8]], [[0, 0, 0, 0, 0, 8], [8], [8], [8], [0, 0, 8], [8], [8]], [[0, 8, 0, 0, 0, 0], [8], [8], [8], [0, 8, 0], [8], [8]], [[0, 8, 0, 0, 0, 0], [8], [8], [8], [8, 0, 0], [8], [8]], [[0, 0, 0, 0, 8, 0], [8], [8], [8], [0, 0, 8], [8], [8]]])))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f, .f, .r], [.b, .r, .f, .f, .f, .r, .b], [.r, .f, .r], [.r, .f, .f, .r, .b], [.f]] (.go [[.r, .f, .r], [.f]] (.stop [[[0, 8], [0, 0, 0, 0, 8], [8], [8], [0, 0, 8], [8], [8]], [[0, 8], [0, 8, 0, 0, 0], [8], [8], [8, 0, 0], [8], [8]], [[0, 8], [8, 0, 0, 0, 0], [8], [8], [8, 0, 0], [8], [8]], [[0, 8], [0, 0, 0, 0, 8], [8], [8], [8, 0, 0], [8], [8]]])))))))))),
  (⟨1, 3, 1, 3, false, false, false, 4, 37, 1, 727, 1235⟩, .go [[.b]] (.left (.go [[.f]] (.ask 5 40 (.go [[.f]] (.go [[.r]] (.ask 7 40 (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [8], [8], [8]]])))) (.go [[.r, .f]] (.right (.stop [[[8], [8], [8], [8], [8]]])))))) (.ask 4 40 (.ask 4 29 (.go [[.b, .r, .f, .f]] (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8]]]))))) (.ask 5 54 (.go [[.f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [8], [8], [8]]])))))) (.go [[.b, .r, .f, .f]] (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8]]]))))))) (.go [[.f]] (.go [[.r]] (.go [[.f]] (.right (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8]]]))))))))))),
  (⟨1, 3, 2, 1, false, false, false, 4, 37, 1, 727, 470⟩, .go [[.r]] (.go [[.f]] (.right (.ask 5 40 (.ask 7 40 (.ask 6 40 (.go [[.b, .r, .b]] (.go [[.b]] (.left (.go [[.f]] (.stop [[[8], [8], [8], [8], [8]]]))))) (.go [[.r, .b, .b]] (.go [[.b]] (.left (.go [[.f]] (.stop [[[8], [8], [8], [8], [8]]])))))) (.go [[.r, .b, .b]] (.go [[.b]] (.left (.go [[.f]] (.stop [[[8], [8], [8], [8], [8]]])))))) (.ask 4 40 (.ask 4 29 (.go [[.b, .b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b, .r, .f]] (.stop [[[8], [8], [8], [8], [8], [8]]])))))) (.ask 5 54 (.go [[.r, .b, .b]] (.go [[.b]] (.left (.go [[.f]] (.stop [[[8], [8], [8], [8], [8]]]))))) (.go [[.b, .b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.b]] (.left (.go [[.f]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))))))))) (.go [[.r, .b, .b]] (.go [[.b]] (.left (.go [[.f]] (.stop [[[8], [8], [8], [8], [8]]])))))))))),
  (⟨1, 3, 2, 1, true, false, false, 4, 37, 1, 727, 470⟩, .go [[.f]] (.right (.go [[.b]] (.ask 4 40 (.go [[.r, .b]] (.go [[.b]] (.left (.go [[.f]] (.stop [[[8], [8], [8], [8], [8]]]))))) (.ask 5 40 (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.b]] (.left (.go [[.f]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))))))) (.go [[.r, .b]] (.go [[.b]] (.left (.go [[.f]] (.stop [[[8], [8], [8], [8], [8]]])))))))))),
  (⟨1, 3, 1, 3, true, false, false, 6, 37, 1, 727, 1112⟩, .go [[.b]] (.left (.go [[.f]] (.pick 0 [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.pick (-8) [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.right (.stop [[[0, 8], [8, 0], [8], [8, 0], [0, 8, 0], [8], [8]], [[0, 8], [8, 0], [8], [8, 0], [8, 0, 0], [8], [8]], [[8, 0], [8, 0], [8], [0, 8], [0, 8, 0], [8], [8]]]))))) (.pick (-4) [[.r, .f]] [[.f]] (.right (.go [[.r]] (.stop [[[8], [0, 8], [0, 8], [0, 8, 0], [8], [8]], [[8], [0, 8], [0, 8], [8, 0, 0], [8], [8]]]))) (.right (.stop [[[8, 0], [8, 0], [0, 8, 0], [8], [8]], [[8, 0], [0, 8], [8, 0, 0], [8], [8]]])))) (.pick (-8) [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.stop [[[0, 8], [8, 0], [8, 0], [8, 0, 0], [8], [8]], [[0, 8], [8, 0], [8, 0], [0, 0, 8], [8], [8]]])))) (.pick 0 [[.f]] [[.r, .f]] (.right (.go [[.r]] (.stop [[[8], [8, 0], [0, 8], [8, 0, 0], [8], [8]], [[8], [8, 0], [0, 8], [0, 0, 8], [8], [8]], [[8], [8, 0], [8, 0], [8, 0, 0], [8], [8]]]))) (.right (.stop [[[0, 8], [8, 0], [8, 0, 0], [8], [8]], [[0, 8], [0, 8], [0, 0, 8], [8], [8]]]))))))))]
/-- Trees: two columns on both sides of the middle, `s` on the right, `q` in `[4, 37]`. -/
def fanAboveHumpSmallTwo : List (FanAboveHumpSmallData × FanAboveHumpSmallTree) := [
  (⟨2, 4, 4, 0, false, false, false, 4, 37, 1, 326, 1235⟩, .right (.pick 4 [[.b]] [[.r, .b]] (.go [[.r], [.f, .r, .b]] (.pick 8 [[.r, .b], [.f, .r, .b, .b]] [[.b]] (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.go [[.b, .b]] (.stop [[[8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8]], [[8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [8, 0]], [[8], [8], [8], [8], [8], [0, 0, 8], [8, 0], [8, 0]], [[8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [8, 0]]]))))))) (.pick 16 [[.r], [.f, .r, .b], [.f, .f, .r, .b, .b]] [[.b]] (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0], [0, 8]], [[8], [8], [8], [8], [0, 0, 0, 8], [8, 0, 0], [0, 8], [8, 0]], [[8], [8], [8], [8], [8, 0, 0, 0], [0, 0, 8], [8, 0], [8, 0]], [[8], [8], [8], [8], [0, 0, 0, 8], [8, 0, 0], [8, 0], [8, 0]], [[8], [8], [8], [8], [0, 0, 0, 8], [0, 0, 8], [8, 0], [8, 0]], [[8], [8], [8], [8], [0, 0, 0, 8], [0, 8, 0], [8, 0], [8, 0]]])))))) (.pick 4 [[.r]] [[.b]] (.go [[.f]] (.go [[.b, .b]] (.left (.stop [[[8], [8], [8, 0], [0, 8, 0, 0], [0, 0, 8], [8, 0], [8, 0]], [[8], [8], [0, 8], [8, 0, 0, 0], [0, 8, 0], [8, 0], [0, 8]], [[8], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [0, 8], [8, 0]], [[8], [8], [0, 8], [0, 8, 0, 0], [0, 0, 8], [8, 0], [8, 0]], [[8], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8, 0]]])))) (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b]] (.left (.stop [[[8], [8], [8], [8], [0, 8], [0, 8, 0, 0], [0, 0, 8], [8, 0], [8, 0]], [[8], [8], [8], [8], [8, 0], [8, 0, 0, 0], [0, 8, 0], [8, 0], [0, 8]], [[8], [8], [8], [8], [8, 0], [0, 8, 0, 0], [8, 0, 0], [0, 8], [8, 0]], [[8], [8], [8], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [0, 8], [8, 0]], [[8], [8], [8], [8], [8, 0], [0, 8, 0, 0], [0, 0, 8], [8, 0], [8, 0]], [[8], [8], [8], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8, 0]], [[8], [8], [8], [8], [0, 8], [8, 0, 0, 0], [0, 0, 8], [8, 0], [8, 0]]])))))))))) (.go [[.r], [.f, .r, .b]] (.pick 8 [[.b]] [[.r, .b], [.f, .r, .b, .b]] (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.go [[.b, .b]] (.stop [[[8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8]], [[8], [8], [8], [8], [8], [8, 0, 0], [0, 8], [0, 8]], [[8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [8, 0]], [[8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8]]]))))))) (.go [[.b]] (.pick 4 [[.r]] [[.b]] (.go [[.f]] (.go [[.b, .b]] (.left (.stop [[[8], [8], [0, 8], [8], [8, 0, 0], [8, 0], [0, 8]], [[8], [8], [8, 0], [8], [0, 0, 8], [0, 8], [0, 8]], [[8], [8], [8, 0], [8], [0, 0, 8], [8, 0], [8, 0]]])))) (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b]] (.left (.stop [[[8], [8], [8], [8], [8, 0], [8], [8, 0, 0], [8, 0], [0, 8]], [[8], [8], [8], [8], [0, 8], [8], [0, 0, 8], [0, 8], [0, 8]], [[8], [8], [8], [8], [0, 8], [8], [0, 0, 8], [8, 0], [8, 0]]])))))))))))),
  (⟨2, 4, 4, 0, true, false, false, 4, 37, 1, 326, 1235⟩, .right (.pick (-4) [[.b]] [[.r, .b]] (.go [[.r], [.f, .r, .b]] (.pick 0 [[.r, .b], [.f, .r, .b, .b]] [[.b]] (.go [[.b]] (.pick 4 [[.r]] [[.b]] (.go [[.f]] (.go [[.b, .b]] (.left (.stop [[[8], [8], [8, 0], [8], [0, 8, 0], [0, 8], [0, 8]], [[8], [8], [0, 8], [8], [0, 0, 8], [0, 8], [8, 0]], [[8], [8], [8, 0], [8], [8, 0, 0], [8, 0], [0, 8]], [[8], [8], [0, 8], [8], [0, 0, 8], [8, 0], [8, 0]], [[8], [8], [0, 8], [8], [0, 8, 0], [0, 8], [0, 8]]])))) (.left (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r], [.b, .r, .b], [.r, .b, .b]] (.stop [[[8, 0, 0], [8], [8], [8, 0], [8], [0, 0, 8], [8, 0], [0, 8]], [[0, 8, 0], [8], [8], [0, 8], [8], [0, 8, 0], [0, 8], [0, 8]], [[0, 8, 0], [8], [8], [0, 8], [8], [8, 0, 0], [8, 0], [0, 8]], [[8, 0, 0], [8], [8], [8, 0], [8], [0, 8, 0], [0, 8], [0, 8]], [[8, 0, 0], [8], [8], [8, 0], [8], [8, 0, 0], [8, 0], [0, 8]]]))))))) (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.go [[.b, .b]] (.stop [[[8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8]], [[8], [8], [8], [8], [8], [8, 0, 0], [0, 8], [8, 0]], [[8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8]]]))))))))) (.go [[.r], [.f, .r, .b]] (.pick (-4) [[.b]] [[.r, .b], [.f, .r, .b, .b]] (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b]] (.left (.stop [[[8], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8]], [[8], [8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8]], [[8], [8], [8], [8], [8], [8], [8, 0, 0], [0, 8], [0, 8]], [[8], [8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [8, 0]]])))))))) (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.go [[.b, .b]] (.stop [[[8], [8], [8], [8], [8], [0, 8, 0], [0, 8], [0, 8]], [[8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8]], [[8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8]], [[8], [8], [8], [8], [8], [0, 0, 8], [8, 0], [8, 0]]]))))))))))),
  (⟨2, 4, 4, 1, false, false, false, 4, 37, 1, 182, 1235⟩, .right (.pick 0 [[.b]] [[.r, .b]] (.go [[.r], [.f, .r, .b]] (.pick 4 [[.r, .b], [.f, .r, .b, .b]] [[.b]] (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8]], [[8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [8, 0]], [[8], [8], [8], [8], [8], [0, 0, 8], [8, 0], [0, 8]], [[8], [8], [8], [8], [8], [0, 0, 8], [8, 0], [8, 0]]]))))))) (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f], [.b, .r], [.r, .b]] (.stop [[[8, 0, 0], [8], [8], [8], [8], [0, 0, 8], [8, 0], [8, 0]], [[0, 8, 0], [8], [8], [8], [8], [8, 0, 0], [0, 8], [8, 0]], [[0, 8, 0], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8]], [[8, 0, 0], [8], [8], [8], [8], [8, 0, 0], [8, 0], [8, 0]]]))))))))) (.go [[.r], [.f, .r, .b]] (.pick 4 [[.b]] [[.r, .b], [.f, .r, .b, .b]] (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8]], [[8], [8], [8], [8], [8], [8, 0, 0], [0, 8], [0, 8]], [[8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8]], [[8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [8, 0]]]))))))) (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f], [.b, .r], [.r, .b]] (.stop [[[0, 8, 0], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8]], [[0, 8, 0], [8], [8], [8], [8], [0, 8, 0], [0, 8], [0, 8]], [[0, 8, 0], [8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8]], [[0, 8, 0], [8], [8], [8], [8], [0, 0, 8], [8, 0], [8, 0]]]))))))))))),
  (⟨2, 4, 4, 1, true, false, false, 4, 37, 1, 182, 1235⟩, .right (.pick 0 [[.b]] [[.r, .b]] (.go [[.r], [.f, .r, .b]] (.pick 4 [[.r, .b], [.f, .r, .b, .b]] [[.b]] (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b]] (.left (.go [[.f]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8]], [[8], [8], [8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [8, 0]], [[8], [8], [8], [8], [8], [8], [8], [0, 0, 8], [8, 0], [8, 0]], [[8], [8], [8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [8, 0]]]))))))))) (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [0, 0, 8], [8, 0], [8, 0]], [[8], [8], [8], [8], [8], [8, 0, 0], [0, 8], [8, 0]], [[8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8]]]))))))))) (.go [[.r], [.f, .r, .b]] (.pick 4 [[.b]] [[.r, .b], [.f, .r, .b, .b]] (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f], [.b, .r], [.r, .b]] (.stop [[[8, 0, 0], [8], [8], [8], [8], [8, 0, 0], [8, 0], [8, 0]], [[8, 0, 0], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8]], [[8, 0, 0], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8]]]))))))) (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8]], [[8], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8]], [[8], [8], [8], [8], [8], [0, 0, 8], [8, 0], [8, 0]]]))))))))))),
  (⟨2, 4, 4, 2, false, false, false, 4, 37, 1, 182, 1235⟩, .go [[.r]] (.right (.pick (-4) [[.r, .b]] [[.b]] (.go [[.r], [.f, .r, .b]] (.pick 16 [[.r, .b], [.f, .r, .b, .b]] [[.b]] (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.stop [[[8], [8], [8], [8], [0, 8, 0], [0, 8], [0, 8], [8]], [[8], [8], [8], [8], [0, 0, 8], [8, 0], [0, 8], [8]], [[8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8], [8]]])))))) (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r], [.f, .r, .b]] (.stop [[[0, 0, 8, 0], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8], [8]], [[8, 0, 0, 0], [8], [8], [8], [8], [0, 8, 0], [8, 0], [8, 0], [8]], [[0, 8, 0, 0], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8], [8]], [[0, 8, 0, 0], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8], [8]], [[0, 8, 0, 0], [8], [8], [8], [8], [8, 0, 0], [0, 8], [0, 8], [8]], [[8, 0, 0, 0], [8], [8], [8], [8], [8, 0, 0], [8, 0], [8, 0], [8]], [[8, 0, 0, 0], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8], [8]]]))))))))) (.go [[.r], [.f, .r, .b]] (.pick 16 [[.b]] [[.r, .b], [.f, .r, .b, .b]] (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.stop [[[8], [8], [8], [8], [8, 0, 0], [8, 0], [8, 0], [8]], [[8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8], [8]], [[8], [8], [8], [8], [0, 0, 8], [8, 0], [8, 0], [8]]])))))) (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r], [.f, .r, .b]] (.stop [[[8, 0, 0, 0], [8], [8], [8], [8], [0, 0, 8], [0, 8], [8, 0], [8]], [[0, 8, 0, 0], [8], [8], [8], [8], [0, 0, 8], [8, 0], [8, 0], [8]], [[0, 8, 0, 0], [8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8], [8]], [[8, 0, 0, 0], [8], [8], [8], [8], [0, 8, 0], [8, 0], [8, 0], [8]]])))))))))))),
  (⟨2, 4, 4, 2, true, false, false, 4, 37, 1, 182, 1235⟩, .right (.pick 4 [[.b]] [[.r, .b]] (.go [[.r], [.f, .r, .b]] (.pick (-16) [[.r, .b], [.f, .r, .b, .b]] [[.b]] (.go [[.b]] (.go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.f]] (.go [[.b, .b]] (.left (.go [[.f, .f]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [0, 0, 8], [8, 0], [0, 8]], [[8], [8], [8], [8], [8], [8], [8], [0, 8, 0], [8, 0], [8, 0]], [[8], [8], [8], [8], [8], [8], [8], [8, 0, 0], [8, 0], [8, 0]]]))))))))) (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.stop [[[8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8]], [[8], [8], [8], [8], [8, 0, 0], [0, 8], [8, 0]], [[8], [8], [8], [8], [8, 0, 0], [8, 0], [8, 0]]])))))))) (.go [[.r], [.f, .r, .b]] (.pick (-16) [[.b]] [[.r, .b], [.f, .r, .b, .b]] (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r], [.f, .r, .b]] (.stop [[[8, 0, 0, 0], [8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8]], [[8, 0, 0, 0], [8], [8], [8], [8], [8, 0, 0], [8, 0], [8, 0]], [[0, 8, 0, 0], [8], [8], [8], [8], [0, 8, 0], [8, 0], [0, 8]]]))))))) (.go [[.b]] (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.stop [[[8], [8], [8], [8], [0, 8, 0], [0, 8], [0, 8]], [[8], [8], [8], [8], [8, 0, 0], [8, 0], [0, 8]], [[8], [8], [8], [8], [0, 0, 8], [0, 8], [0, 8]]]))))))))))]
/-- Trees: `s` on the left, `t` on the right, `q` in `[6, 8]`. -/
def fanAboveHumpSmallThreeA : List (FanAboveHumpSmallData × FanAboveHumpSmallTree) := [
  (⟨2, 4, 0, 4, false, false, false, 6, 8, 1, 217, 1112⟩, .go [[.f]] (.pick 0 [[.f]] [[.b, .r]] (.go [[.b, .b]] (.left (.go [[.f]] (.go [[.f]] (.pick (-4) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick 0 [[.r, .f]] [[.f]] (.right (.stop [[[0, 8], [8], [0, 0, 8, 0], [8], [8], [8], [0, 8], [8]], [[0, 8], [8], [8, 0, 0, 0], [8], [8], [8], [8, 0], [8]]])) (.right (.go [[.r]] (.stop [[[8], [0, 8], [8], [0, 8, 0, 0], [8], [8], [8], [8, 0], [8]], [[8], [8, 0], [8], [8, 0, 0, 0], [8], [8], [8], [8, 0], [8]], [[8], [8, 0], [8], [0, 0, 8, 0], [8], [8], [8], [0, 8], [8]]]))))) (.pick (-8) [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.right (.stop [[[0, 8], [8, 0], [8], [0, 8], [8, 0, 0, 0], [8], [8], [8], [8, 0], [8]], [[0, 8], [8, 0], [8], [8, 0], [0, 0, 0, 8], [8], [8], [8], [8, 0], [8]]]))))) (.go [[.f]] (.right (.stop [[[8], [8, 0], [8, 0, 0, 0], [8], [8], [8], [8, 0], [8]], [[8], [0, 8], [0, 0, 0, 8], [8], [8], [8], [8, 0], [8]]]))))))))) (.go [[.f]] (.pick (-4) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b]] (.left (.go [[.f, .f]] (.pick 4 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.pick (-8) [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.stop [[[0, 8], [8, 0], [8, 0], [0, 0, 0, 8], [8], [8], [8, 0, 0], [8], [0, 8], [8]], [[0, 8], [8, 0], [8, 0], [0, 0, 8, 0], [8], [8], [0, 0, 8], [8], [8, 0], [8]], [[0, 8], [8, 0], [8, 0], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8], [0, 8], [8]], [[0, 8], [8, 0], [0, 8], [0, 8, 0, 0], [8], [8], [0, 8, 0], [8], [0, 8], [8]], [[8, 0], [0, 8], [0, 8], [0, 8, 0, 0], [8], [8], [0, 8, 0], [8], [0, 8], [8]], [[8, 0], [0, 8], [0, 8], [0, 0, 8, 0], [8], [8], [8, 0, 0], [8], [0, 8], [8]]])))) (.pick (-4) [[.r, .f]] [[.f]] (.right (.stop [[[0, 8], [0, 8], [0, 0, 8, 0], [8], [8], [0, 0, 8], [8], [8, 0], [8]], [[0, 8], [0, 8], [0, 0, 0, 8], [8], [8], [8, 0, 0], [8], [0, 8], [8]], [[0, 8], [0, 8], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8], [0, 8], [8]], [[0, 8], [8, 0], [8, 0, 0, 0], [8], [8], [0, 8, 0], [8], [0, 8], [8]]])) (.right (.go [[.r]] (.stop [[[8], [8, 0], [0, 8], [0, 0, 8, 0], [8], [8], [0, 0, 8], [8], [8, 0], [8]], [[8], [8, 0], [8, 0], [0, 0, 0, 8], [8], [8], [8, 0, 0], [8], [0, 8], [8]], [[8], [8, 0], [0, 8], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8], [0, 8], [8]], [[8], [8, 0], [0, 8], [8, 0, 0, 0], [8], [8], [0, 8, 0], [8], [0, 8], [8]], [[8], [8, 0], [8, 0], [8, 0, 0, 0], [8], [8], [0, 8, 0], [8], [0, 8], [8]]]))))) (.go [[.r]] (.pick 0 [[.f]] [[.r, .f]] (.right (.stop [[[8, 0], [8], [0, 0, 0, 8], [8], [8], [0, 0, 8], [8], [8, 0], [8]], [[8, 0], [8], [8, 0, 0, 0], [8], [8], [8, 0, 0], [8], [0, 8], [8]], [[8, 0], [8], [0, 0, 8, 0], [8], [8], [0, 0, 8], [8], [0, 8], [8]], [[0, 8], [8], [0, 8, 0, 0], [8], [8], [0, 8, 0], [8], [0, 8], [8]]])) (.right (.go [[.r]] (.stop [[[8], [0, 8], [8], [0, 0, 0, 8], [8], [8], [0, 0, 8], [8], [8, 0], [8]], [[8], [0, 8], [8], [8, 0, 0, 0], [8], [8], [8, 0, 0], [8], [0, 8], [8]], [[8], [0, 8], [8], [0, 0, 8, 0], [8], [8], [0, 0, 8], [8], [0, 8], [8]], [[8], [0, 8], [8], [0, 8, 0, 0], [8], [8], [0, 8, 0], [8], [0, 8], [8]]]))))))))) (.go [[.b, .b]] (.left (.go [[.f, .f]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick (-4) [[.r, .f]] [[.f]] (.right (.stop [[[8, 0], [8], [0, 8, 0, 0], [8], [8], [8, 0, 0], [8], [0, 8], [8]], [[0, 8], [8], [8, 0, 0, 0], [8], [8], [0, 8, 0], [8], [8, 0], [8]], [[0, 8], [8], [0, 0, 8, 0], [8], [8], [0, 0, 8], [8], [8, 0], [8]], [[8, 0], [8], [0, 0, 0, 8], [8], [8], [0, 0, 8], [8], [8, 0], [8]], [[8, 0], [8], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8], [8, 0], [8]]])) (.go [[.r]] (.right (.stop [[[8], [8, 0], [8], [0, 8, 0, 0], [8], [8], [8, 0, 0], [8], [0, 8], [8]], [[8], [8, 0], [8], [8, 0, 0, 0], [8], [8], [0, 8, 0], [8], [8, 0], [8]], [[8], [8, 0], [8], [0, 0, 8, 0], [8], [8], [0, 0, 8], [8], [8, 0], [8]], [[8], [8, 0], [8], [0, 0, 0, 8], [8], [8], [0, 0, 8], [8], [8, 0], [8]], [[8], [0, 8], [8], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8], [8, 0], [8]], [[8], [8, 0], [8], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8], [8, 0], [8]]]))))) (.pick (-8) [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.right (.stop [[[0, 8], [8, 0], [8], [0, 8], [0, 0, 8, 0], [8], [8], [0, 0, 8], [8], [0, 8], [8]], [[0, 8], [8, 0], [8], [8, 0], [0, 0, 0, 8], [8], [8], [0, 8, 0], [8], [8, 0], [8]], [[0, 8], [8, 0], [8], [8, 0], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8], [8, 0], [8]], [[0, 8], [8, 0], [8], [0, 8], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8], [8, 0], [8]], [[8, 0], [8, 0], [8], [0, 8], [0, 0, 0, 8], [8], [8], [0, 0, 8], [8], [8, 0], [8]], [[8, 0], [0, 8], [8], [0, 8], [8, 0, 0, 0], [8], [8], [0, 0, 8], [8], [0, 8], [8]]]))))) (.go [[.f]] (.right (.stop [[[8], [8, 0], [8, 0, 0, 0], [8], [8], [8, 0, 0], [8], [0, 8], [8]], [[8], [0, 8], [0, 0, 0, 8], [8], [8], [0, 8, 0], [8], [8, 0], [8]], [[8], [0, 8], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8], [8, 0], [8]], [[8], [8, 0], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8], [8, 0], [8]], [[8], [8, 0], [0, 0, 0, 8], [8], [8], [0, 0, 8], [8], [8, 0], [8]]])))))))))))),
  (⟨2, 4, 0, 4, true, false, false, 6, 8, 1, 217, 1112⟩, .go [[.r]] (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.pick 4 [[.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.b, .b]] (.left (.go [[.f, .f]] (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.pick (-4) [[.r, .f]] [[.f]] (.right (.go [[.r]] (.stop [[[8], [0, 8], [8], [0, 0, 8, 0], [8], [8], [0, 0, 8], [0, 8], [8], [8]], [[8], [0, 8], [8], [0, 0, 0, 8], [8], [8], [0, 0, 8], [8, 0], [8], [8]], [[8], [0, 8], [8], [0, 8, 0, 0], [8], [8], [0, 0, 8], [0, 8], [8], [8]], [[8], [0, 8], [8], [8, 0, 0, 0], [8], [8], [0, 0, 8], [8, 0], [8], [8]]]))) (.right (.stop [[[8, 0], [8], [0, 0, 8, 0], [8], [8], [0, 0, 8], [0, 8], [8], [8]], [[8, 0], [8], [0, 0, 0, 8], [8], [8], [0, 0, 8], [8, 0], [8], [8]], [[8, 0], [8], [0, 8, 0, 0], [8], [8], [0, 0, 8], [0, 8], [8], [8]], [[8, 0], [8], [8, 0, 0, 0], [8], [8], [0, 0, 8], [8, 0], [8], [8]]])))) (.go [[.r]] (.pick 0 [[.f]] [[.r, .f]] (.right (.go [[.r]] (.stop [[[8], [8, 0], [8], [0, 0, 0, 8], [8], [8], [0, 0, 8], [0, 8], [8], [8]], [[8], [8, 0], [8], [8, 0, 0, 0], [8], [8], [0, 0, 8], [8, 0], [8], [8]], [[8], [8, 0], [8], [0, 0, 8, 0], [8], [8], [0, 0, 8], [0, 8], [8], [8]], [[8], [8, 0], [8], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8, 0], [8], [8]], [[8], [0, 8], [8], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8, 0], [8], [8]]]))) (.right (.stop [[[0, 8], [8], [0, 0, 0, 8], [8], [8], [0, 0, 8], [0, 8], [8], [8]], [[0, 8], [8], [8, 0, 0, 0], [8], [8], [0, 0, 8], [8, 0], [8], [8]], [[0, 8], [8], [0, 0, 8, 0], [8], [8], [0, 0, 8], [0, 8], [8], [8]], [[0, 8], [8], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8, 0], [8], [8]], [[8, 0], [8], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8, 0], [8], [8]]])))))))) (.go [[.b, .b]] (.left (.go [[.f, .f]] (.pick (-4) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick (-4) [[.r, .f]] [[.f]] (.go [[.r]] (.right (.stop [[[8], [0, 8], [8], [0, 8, 0, 0], [8], [8], [8, 0, 0], [8, 0], [8], [8]], [[8], [0, 8], [8], [8, 0, 0, 0], [8], [8], [8, 0, 0], [0, 8], [8], [8]], [[8], [8, 0], [8], [0, 0, 8, 0], [8], [8], [0, 0, 8], [8, 0], [8], [8]]]))) (.right (.stop [[[8, 0], [8], [0, 8, 0, 0], [8], [8], [8, 0, 0], [8, 0], [8], [8]], [[8, 0], [8], [8, 0, 0, 0], [8], [8], [8, 0, 0], [0, 8], [8], [8]], [[0, 8], [8], [0, 0, 8, 0], [8], [8], [0, 0, 8], [8, 0], [8], [8]], [[0, 8], [8], [0, 8, 0, 0], [8], [8], [0, 8, 0], [8, 0], [8], [8]]])))) (.pick (-8) [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.stop [[[8, 0], [8, 0], [0, 8], [0, 0, 0, 8], [8], [8], [8, 0, 0], [8, 0], [8], [8]], [[0, 8], [8, 0], [8, 0], [8, 0, 0, 0], [8], [8], [8, 0, 0], [8, 0], [8], [8]], [[0, 8], [8, 0], [0, 8], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8, 0], [8], [8]], [[0, 8], [8, 0], [0, 8], [0, 0, 8, 0], [8], [8], [0, 8, 0], [8, 0], [8], [8]], [[8, 0], [0, 8], [0, 8], [8, 0, 0, 0], [8], [8], [8, 0, 0], [8, 0], [8], [8]]])))) (.pick 0 [[.f]] [[.r, .f]] (.right (.go [[.r]] (.stop [[[8], [8, 0], [0, 8], [8, 0, 0, 0], [8], [8], [8, 0, 0], [8, 0], [8], [8]], [[8], [8, 0], [0, 8], [0, 0, 0, 8], [8], [8], [8, 0, 0], [0, 8], [8], [8]], [[8], [8, 0], [0, 8], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8, 0], [8], [8]], [[8], [8, 0], [8, 0], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8, 0], [8], [8]], [[8], [8, 0], [8, 0], [0, 0, 8, 0], [8], [8], [0, 8, 0], [8, 0], [8], [8]], [[8], [0, 8], [8, 0], [0, 0, 0, 8], [8], [8], [8, 0, 0], [8, 0], [8], [8]], [[8], [8, 0], [8, 0], [8, 0, 0, 0], [8], [8], [0, 8, 0], [8, 0], [8], [8]]]))) (.right (.stop [[[0, 8], [0, 8], [8, 0, 0, 0], [8], [8], [8, 0, 0], [8, 0], [8], [8]], [[0, 8], [0, 8], [0, 0, 0, 8], [8], [8], [8, 0, 0], [0, 8], [8], [8]], [[0, 8], [8, 0], [0, 8, 0, 0], [8], [8], [0, 0, 8], [8, 0], [8], [8]], [[0, 8], [8, 0], [0, 0, 8, 0], [8], [8], [0, 8, 0], [8, 0], [8], [8]], [[8, 0], [8, 0], [0, 0, 0, 8], [8], [8], [8, 0, 0], [8, 0], [8], [8]], [[8, 0], [8, 0], [8, 0, 0, 0], [8], [8], [0, 8, 0], [8, 0], [8], [8]], [[0, 8], [8, 0], [8, 0, 0, 0], [8], [8], [0, 8, 0], [8, 0], [8], [8]]])))))))))))),
  (⟨2, 4, 1, 4, false, false, false, 6, 8, 1, 122, 1112⟩, .go [[.b]] (.go [[.r]] (.left (.pick 4 [[.f, .f]] [[.r, .f], [.f, .r]] (.go [[.b, .b, .r, .f], [.b, .r]] (.go [[.f]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick (-4) [[.r, .f]] [[.f]] (.right (.stop [[[0, 8], [8], [0, 0, 8, 0], [8], [0, 8], [0, 8, 0], [8], [8]], [[0, 8], [8], [8, 0, 0, 0], [8], [8, 0], [8, 0, 0], [8], [8]], [[0, 8], [8], [0, 8, 0, 0], [8], [8, 0], [0, 8, 0], [8], [8]]])) (.right (.go [[.r]] (.stop [[[8], [8, 0], [8], [0, 0, 8, 0], [8], [0, 8], [0, 8, 0], [8], [8]], [[8], [8, 0], [8], [8, 0, 0, 0], [8], [8, 0], [8, 0, 0], [8], [8]], [[8], [8, 0], [8], [0, 8, 0, 0], [8], [8, 0], [0, 8, 0], [8], [8]]]))))) (.pick (-8) [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.right (.stop [[[0, 8], [8, 0], [8], [8, 0], [0, 8, 0, 0], [8], [0, 8], [0, 8, 0], [8], [8]], [[0, 8], [8, 0], [8], [8, 0], [0, 0, 0, 8], [8], [8, 0], [8, 0, 0], [8], [8]], [[0, 8], [8, 0], [8], [8, 0], [8, 0, 0, 0], [8], [8, 0], [8, 0, 0], [8], [8]], [[0, 8], [8, 0], [8], [0, 8], [8, 0, 0, 0], [8], [8, 0], [8, 0, 0], [8], [8]], [[8, 0], [0, 8], [8], [0, 8], [8, 0, 0, 0], [8], [8, 0], [8, 0, 0], [8], [8]], [[8, 0], [8, 0], [8], [0, 8], [0, 0, 0, 8], [8], [8, 0], [8, 0, 0], [8], [8]]]))))) (.go [[.f]] (.right (.stop [[[8], [0, 8], [0, 8, 0, 0], [8], [0, 8], [0, 8, 0], [8], [8]], [[8], [0, 8], [0, 0, 0, 8], [8], [8, 0], [8, 0, 0], [8], [8]], [[8], [0, 8], [8, 0, 0, 0], [8], [8, 0], [0, 8, 0], [8], [8]], [[8], [8, 0], [8, 0, 0, 0], [8], [8, 0], [0, 8, 0], [8], [8]]]))))))) (.pick (-4) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.go [[.f]] (.right (.go [[.r]] (.stop [[[8], [8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8]], [[8], [8], [8], [0, 0, 0, 8], [0, 8, 0], [8, 0, 0], [8, 0, 0], [8], [8]], [[8], [8], [8], [8, 0, 0, 0], [8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8]]]))))) (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8]], [[8], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8, 0, 0], [8], [8]], [[8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8]], [[8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8]]])))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.go [[.f]] (.right (.go [[.r]] (.stop [[[8], [8], [8], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8, 0, 0], [8], [8]], [[8], [8], [8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [0, 0, 8], [8], [8]], [[8], [8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8, 0, 0], [8], [8]], [[8], [8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8, 0, 0], [8], [8]], [[8], [8], [8], [0, 0, 0, 8], [8, 0, 0], [0, 0, 8], [8, 0, 0], [8], [8]]]))))) (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8, 0, 0], [8], [8]], [[8], [8], [0, 0, 0, 8], [8, 0, 0], [0, 0, 8], [0, 0, 8], [8], [8]], [[8], [8], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8, 0, 0], [8], [8]], [[8], [8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8, 0, 0], [8], [8]]]))))))))))),
  (⟨2, 4, 1, 4, true, false, false, 6, 8, 1, 122, 1112⟩, .go [[.b]] (.left (.go [[.f]] (.pick (-4) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 4 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8]], [[8], [8], [0, 0, 0, 8], [0, 8, 0], [8, 0, 0], [8], [8]]])))) (.go [[.r]] (.pick (-12) [[.f]] [[.r, .f]] (.right (.go [[.r]] (.stop [[[8], [8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8]], [[8], [8, 0], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8]], [[8], [0, 8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8, 0], [8], [8]]]))) (.right (.stop [[[0, 8], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8]], [[0, 8], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8]], [[0, 8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8, 0], [8], [8]], [[0, 8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8, 0], [8], [8]], [[8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8, 0], [8], [8]]])))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-4) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick (-4) [[.r, .f]] [[.f]] (.go [[.r]] (.right (.stop [[[8], [0, 8], [8], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8], [8]], [[8], [0, 8], [8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8]], [[8], [0, 8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8]], [[8], [8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8]]]))) (.right (.stop [[[8, 0], [8], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8], [8]], [[8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8]], [[8, 0], [8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8]], [[8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8]]])))) (.go [[.r]] (.pick 0 [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8, 0], [8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8]], [[8], [8, 0], [8], [0, 0, 0, 8], [8, 0, 0], [0, 0, 8], [8], [8]], [[8], [8, 0], [8], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8]], [[8], [8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8]]]))) (.right (.stop [[[0, 8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8]], [[0, 8], [8], [0, 0, 0, 8], [8, 0, 0], [0, 0, 8], [8], [8]], [[0, 8], [8], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8]], [[0, 8], [8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8]]])))))))))),
  (⟨2, 4, 0, 3, false, false, false, 6, 8, 1, 217, 423⟩, .go [[.f]] (.go [[.b]] (.left (.go [[.f]] (.pick (-4) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 8 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8]], [[8, 0], [8, 0], [0, 0, 0, 8], [8, 0, 0], [0, 8, 0], [8], [8], [8]], [[8, 0], [8, 0], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8]], [[8, 0], [8, 0], [8, 0, 0, 0], [8, 0, 0], [0, 8, 0], [8], [8], [8]]]))) (.go [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [0, 8, 0], [8], [8], [8]]])))))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r], [.f, .r, .b]] (.stop [[[0, 8], [8, 0], [8], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8], [8], [8]], [[0, 8], [8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[0, 8], [8, 0], [8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8]], [[0, 8], [8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8, 0], [8], [8], [8]]]))))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 4 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[8, 0], [8, 0], [8, 0, 0, 0], [0, 8, 0], [0, 8, 0], [8], [8], [8]]]))) (.go [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [8, 0, 0, 0], [0, 8, 0], [0, 8, 0], [8], [8], [8]], [[0, 8], [8], [8], [0, 8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8]], [[0, 8], [8], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8]], [[0, 8], [8], [8], [0, 8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8]]])))))) (.pick (-8) [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [0, 8], [8, 0], [8], [8, 0], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8], [8], [8]], [[8, 0], [0, 8], [8, 0], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[0, 8], [0, 8], [8, 0], [8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8]], [[8, 0], [8, 0], [0, 8], [8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8]], [[8, 0], [8, 0], [0, 8], [8], [0, 8], [0, 0, 8, 0], [0, 0, 8], [0, 0, 8], [8], [8], [8]]])))))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[8, 0], [8], [0, 8], [0, 0, 0, 8], [0, 8, 0], [0, 8, 0], [8], [8], [8]], [[8, 0], [8], [8, 0], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8]], [[0, 8], [8], [8, 0], [0, 0, 8, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8]], [[0, 8], [8], [8, 0], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[0, 8], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8]]])))))))))))),
  (⟨2, 4, 0, 3, true, false, false, 6, 8, 1, 217, 423⟩, .go [[.r]] (.go [[.f]] (.go [[.b]] (.left (.go [[.f]] (.pick 4 [[.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-4) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.pick (-4) [[.r, .f]] [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8], [0, 8], [8], [0, 0, 0, 8], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8], [0, 8], [8], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8], [0, 8], [8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]]])))) (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8, 0], [8], [0, 0, 0, 8], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8, 0], [8], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]]]))))) (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8, 0], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8, 0], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8, 0], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]]]))) (.go [[.f]] (.right (.go [[.b, .r], [.r, .b]] (.stop [[[0, 8], [8], [0, 8], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[0, 8], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]], [[0, 8], [8], [0, 8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[0, 8], [8], [0, 8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]]]))))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-12) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.pick (-8) [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r], [.f, .r, .b]] (.stop [[[0, 8], [8, 0], [8, 0], [0, 0, 8, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[0, 8], [8, 0], [8, 0], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [0, 8], [0, 0, 0, 8], [0, 0, 8], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [8, 0], [0, 0, 8, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]]])))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8], [0, 8], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8], [8], [8]], [[0, 8], [8], [8, 0], [0, 0, 8, 0], [0, 8, 0], [0, 8, 0], [8], [8], [8], [8]]]))))) (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [0, 0, 0, 8], [0, 8, 0], [8, 0, 0], [8], [8], [8], [8]]]))) (.go [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[0, 8], [8], [8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [0, 8, 0], [8], [8], [8], [8]]])))))))))))))),
  (⟨2, 4, 1, 3, false, false, false, 6, 8, 1, 122, 423⟩, .go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.b]] (.left (.pick (-4) [[.r, .f, .f], [.f, .r, .f]] [[.f, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 4 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8], [0, 0, 0, 8], [0, 8, 0], [8, 0, 0], [8], [8], [8], [8]], [[0, 8], [8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]]])))) (.go [[.r]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]]]))))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 8 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [0, 0, 0, 8], [0, 8, 0], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [0, 0, 8, 0], [0, 8, 0], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [0, 8, 0, 0], [8, 0, 0], [0, 8, 0], [8], [8], [8], [8]]]))) (.go [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8], [0, 0, 0, 8], [0, 8, 0], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [0, 0, 8, 0], [0, 8, 0], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [0, 8, 0, 0], [8, 0, 0], [0, 8, 0], [8], [8], [8], [8]], [[0, 8], [8], [8], [0, 8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]]])))))) (.go [[.r]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8, 0, 0], [0, 8, 0], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [8, 0, 0, 0], [8, 0, 0], [0, 8, 0], [8], [8], [8], [8]]]))))))))))))),
  (⟨2, 4, 1, 3, true, false, false, 6, 8, 1, 122, 423⟩, .go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.b]] (.left (.pick 0 [[.r, .f, .f], [.f, .r, .f]] [[.f, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-8) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 0, 0, 8], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]]]))))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8], [0, 0, 0, 8], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]]])))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-12) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.pick (-8) [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r], [.f, .r, .b]] (.stop [[[0, 8], [8, 0], [8, 0], [0, 0, 0, 8], [0, 0, 8], [0, 8, 0], [8], [8], [8], [8]], [[0, 8], [8, 0], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[0, 8], [8, 0], [8, 0], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[0, 8], [8, 0], [8, 0], [0, 0, 8, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [8, 0], [0, 0, 8, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]]])))) (.pick (-4) [[.r, .f]] [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 8], [0, 8], [0, 0, 0, 8], [0, 8, 0], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [8], [0, 8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8], [0, 8], [0, 8], [0, 0, 8, 0], [0, 8, 0], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [8], [8, 0], [8, 0], [0, 0, 8, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[0, 8], [8], [0, 8], [8, 0], [0, 0, 8, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]]])))) (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [0, 8], [0, 0, 0, 8], [0, 8, 0], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [0, 8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [0, 8], [0, 0, 8, 0], [0, 8, 0], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [0, 8], [8, 0], [0, 0, 8, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[0, 8], [8, 0], [8, 0], [0, 0, 8, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]]]))))) (.pick 8 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [0, 0, 8, 0], [0, 8, 0], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [0, 8, 0, 0], [0, 8, 0], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [8, 0, 0, 0], [8, 0, 0], [0, 8, 0], [8], [8], [8], [8]]]))) (.go [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [0, 0, 8, 0], [0, 8, 0], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [0, 8, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [0, 8, 0], [8], [8], [8], [8]]]))))))))))))))]
/-- Trees: the same for `q` in `[8, 14]`. -/
def fanAboveHumpSmallThreeB : List (FanAboveHumpSmallData × FanAboveHumpSmallTree) := [
  (⟨2, 4, 0, 4, false, false, false, 8, 14, 1, 163, 1059⟩, .go [[.f]] (.go [[.b, .r]] (.go [[.f]] (.go [[.b]] (.left (.pick 0 [[.r, .f, .f]] [[.f, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.pick (-4) [[.r, .f]] [[.f]] (.right (.stop [[[0, 8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8], [8], [8], [8], [8]], [[0, 8], [8], [0, 0, 0, 8], [8, 0, 0], [0, 8], [8], [8], [8], [8]], [[0, 8], [8], [0, 8, 0, 0], [0, 8, 0], [0, 8], [8], [8], [8], [8]]])) (.go [[.r]] (.right (.stop [[[8], [8, 0], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8], [8], [8], [8], [8]], [[8], [8, 0], [8], [0, 0, 0, 8], [8, 0, 0], [0, 8], [8], [8], [8], [8]], [[8], [8, 0], [8], [0, 8, 0, 0], [0, 8, 0], [0, 8], [8], [8], [8], [8]]]))))) (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [0, 0, 0, 8], [0, 8, 0], [0, 8], [8], [8], [8], [8]], [[8], [8], [8, 0, 0, 0], [8, 0, 0], [0, 8], [8], [8], [8], [8]], [[8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8], [8], [8], [8], [8]], [[8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8], [8], [8], [8], [8]]])))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick 0 [[.r, .f]] [[.f]] (.right (.stop [[[0, 8], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8], [8]], [[0, 8], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0], [8], [8], [8], [8]]])) (.go [[.r]] (.right (.stop [[[8], [8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8], [8]], [[8], [8, 0], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0], [8], [8], [8], [8]]]))))) (.pick (-4) [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.right (.stop [[[0, 8], [8, 0], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8], [8]], [[0, 8], [8, 0], [8], [8, 0], [0, 0, 0, 8], [0, 8, 0], [8, 0], [8], [8], [8], [8]], [[0, 8], [8, 0], [8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [0, 8], [8], [8], [8], [8]], [[8, 0], [0, 8], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8], [8]]]))))) (.go [[.f]] (.right (.stop [[[8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8], [8]], [[8], [0, 8], [0, 0, 0, 8], [0, 8, 0], [8, 0], [8], [8], [8], [8]], [[8], [8, 0], [0, 8, 0, 0], [0, 8, 0], [0, 8], [8], [8], [8], [8]]])))))))))))),
  (⟨2, 4, 0, 4, true, false, false, 8, 14, 1, 163, 1059⟩, .go [[.r]] (.go [[.f]] (.go [[.b, .r, .f], [.r]] (.go [[.b]] (.left (.pick 0 [[.f, .f]] [[.r, .f, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8], [8], [0, 8], [8], [8]], [[8], [8], [0, 0, 0, 8], [8, 0, 0], [8, 0], [8], [8, 0], [8], [8]], [[8], [8], [0, 8, 0, 0], [0, 8, 0], [0, 8], [8], [0, 8], [8], [8]], [[8], [8], [8, 0, 0, 0], [8, 0, 0], [0, 8], [8], [8, 0], [8], [8]]])))) (.go [[.r]] (.pick 0 [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8, 0], [8], [0, 0, 0, 8], [0, 8, 0], [0, 8], [8], [0, 8], [8], [8]], [[8], [8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8, 0], [8], [8]], [[8], [8, 0], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8], [8], [0, 8], [8], [8]], [[8], [8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8], [8], [8, 0], [8], [8]]]))) (.right (.stop [[[0, 8], [8], [0, 0, 0, 8], [0, 8, 0], [0, 8], [8], [0, 8], [8], [8]], [[0, 8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8, 0], [8], [8]], [[0, 8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8], [8], [0, 8], [8], [8]], [[0, 8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8], [8], [8, 0], [8], [8]]])))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-4) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick (-4) [[.r, .f]] [[.f]] (.go [[.r]] (.right (.stop [[[8], [0, 8], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0], [8], [8, 0], [8], [8]], [[8], [0, 8], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0], [8], [0, 8], [8], [8]]]))) (.right (.stop [[[8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0], [8], [8, 0], [8], [8]], [[8, 0], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0], [8], [0, 8], [8], [8]]])))) (.go [[.r]] (.pick 0 [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8, 0], [8], [8]], [[8], [8, 0], [8], [0, 0, 0, 8], [0, 8, 0], [8, 0], [8], [0, 8], [8], [8]], [[8], [0, 8], [8], [0, 0, 0, 8], [8, 0, 0], [0, 8], [8], [8, 0], [8], [8]]]))) (.right (.stop [[[0, 8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8, 0], [8], [8]], [[0, 8], [8], [0, 0, 0, 8], [0, 8, 0], [8, 0], [8], [0, 8], [8], [8]], [[8, 0], [8], [0, 0, 0, 8], [8, 0, 0], [0, 8], [8], [8, 0], [8], [8]]])))))))))))),
  (⟨2, 4, 1, 4, false, false, false, 8, 14, 1, 91, 1059⟩, .go [[.b]] (.go [[.r]] (.left (.go [[.r, .f]] (.pick (-4) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-4) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.go [[.f]] (.right (.go [[.r]] (.stop [[[8], [8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[8], [8], [8], [0, 0, 0, 8], [0, 8, 0], [8, 0, 0], [8], [8], [8]]]))))) (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[8], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8], [8]], [[8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8, 0], [8], [8], [8]]])))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick (-4) [[.r, .f]] [[.f]] (.right (.stop [[[0, 8], [8], [0, 0, 8, 0], [0, 8, 0], [8, 0, 0], [8], [8], [8]], [[0, 8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[0, 8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8]]])) (.right (.go [[.r]] (.stop [[[8], [8, 0], [8], [0, 0, 8, 0], [0, 8, 0], [8, 0, 0], [8], [8], [8]], [[8], [8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[8], [8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8]]]))))) (.pick (-4) [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.right (.stop [[[0, 8], [8, 0], [8], [8, 0], [0, 8, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8], [8]], [[0, 8], [8, 0], [8], [8, 0], [0, 0, 0, 8], [8, 0, 0], [0, 0, 8], [8], [8], [8]], [[0, 8], [8, 0], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[8, 0], [8, 0], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8]]]))))) (.go [[.f]] (.right (.stop [[[8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8], [8]], [[8], [0, 8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8]]]))))))))))),
  (⟨2, 4, 1, 4, true, false, false, 8, 14, 1, 91, 1059⟩, .go [[.b]] (.left (.go [[.f]] (.pick (-4) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-4) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8]], [[8], [8], [0, 0, 0, 8], [0, 8, 0], [8, 0, 0], [8], [8]]])))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8]], [[8], [8], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8]], [[8], [8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8, 0], [8], [8]]]))))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick (-4) [[.r, .f]] [[.f]] (.go [[.r]] (.right (.stop [[[8], [0, 8], [8], [0, 0, 8, 0], [0, 8, 0], [8, 0, 0], [8], [8]], [[8], [0, 8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8]], [[8], [0, 8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8]]]))) (.right (.stop [[[8, 0], [8], [0, 0, 8, 0], [0, 8, 0], [8, 0, 0], [8], [8]], [[8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8]], [[8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8]]])))) (.pick (-4) [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.stop [[[0, 8], [8, 0], [8, 0], [0, 0, 0, 8], [8, 0, 0], [0, 0, 8], [8], [8]], [[0, 8], [8, 0], [8, 0], [0, 8, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8]], [[0, 8], [8, 0], [0, 8], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8]], [[8, 0], [8, 0], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8]]])))) (.pick 0 [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8, 0], [0, 8], [0, 8, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8]], [[8], [8, 0], [0, 8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [8]], [[8], [8, 0], [0, 8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8]]]))) (.right (.stop [[[0, 8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8]], [[0, 8], [0, 8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [8]], [[0, 8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8]]])))))))))),
  (⟨2, 4, 0, 3, false, false, false, 8, 14, 1, 163, 403⟩, .go [[.f]] (.go [[.b, .r]] (.go [[.f]] (.go [[.b]] (.left (.pick 0 [[.r, .f, .f]] [[.f, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 4 [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8], [8], [8], [8], [8]], [[8, 0], [8], [0, 0, 0, 8], [8, 0, 0], [0, 8], [8], [8], [8], [8]], [[8, 0], [8], [0, 8, 0, 0], [0, 8, 0], [0, 8], [8], [8], [8], [8]]])))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r], [.f, .r, .b]] (.stop [[[0, 8], [8, 0], [8], [0, 0, 0, 8], [0, 8, 0], [0, 8], [8], [8], [8], [8]], [[0, 8], [8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [0, 8], [8], [8], [8], [8]], [[0, 8], [8, 0], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8], [8], [8], [8], [8]], [[8, 0], [8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8], [8], [8], [8], [8]]]))))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 4 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [0, 8, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [8, 0, 0, 0], [0, 8, 0], [8, 0], [8], [8], [8], [8]]]))) (.go [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8], [0, 8, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [8, 0, 0, 0], [0, 8, 0], [8, 0], [8], [8], [8], [8]]])))))) (.pick (-4) [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [0, 8], [8, 0], [8], [8, 0], [0, 0, 0, 8], [8, 0, 0], [8, 0], [8], [8], [8], [8]], [[8, 0], [0, 8], [8, 0], [8], [8, 0], [0, 8, 0, 0], [0, 8, 0], [8, 0], [8], [8], [8], [8]], [[8, 0], [0, 8], [8, 0], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8], [8]]])))))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8], [8]], [[8, 0], [8], [0, 8], [0, 0, 0, 8], [0, 8, 0], [8, 0], [8], [8], [8], [8]]]))))))))))))),
  (⟨2, 4, 0, 3, true, false, false, 8, 14, 1, 163, 403⟩, .go [[.r]] (.go [[.f]] (.go [[.b]] (.left (.go [[.f]] (.pick 4 [[.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-4) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.pick (-4) [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [0, 8], [8, 0], [8], [8, 0], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [0, 8], [8, 0], [8], [0, 8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [0, 8], [8, 0], [8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8, 0], [0, 8], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]]])))))) (.pick (-4) [[.r, .f]] [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 8], [0, 8], [0, 0, 0, 8], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8], [0, 8], [8, 0], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8], [0, 8], [8, 0], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]]])))) (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [8, 0], [0, 0, 0, 8], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8, 0], [0, 8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8, 0], [8, 0], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]]]))))) (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]]]))) (.go [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8], [8]]])))))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-8) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r], [.f, .r, .b]] (.stop [[[0, 8], [8, 0], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[0, 8], [8, 0], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8], [8], [8]]]))))) (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [0, 0, 0, 8], [0, 8, 0], [8, 0, 0], [8], [8], [8], [8]]]))) (.go [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8], [0, 0, 0, 8], [8, 0, 0], [0, 8, 0], [8], [8], [8], [8]], [[0, 8], [8], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8], [8]]])))))))))))))),
  (⟨2, 4, 1, 3, false, false, false, 8, 14, 1, 91, 403⟩, .go [[.b]] (.go [[.r]] (.left (.go [[.r, .f]] (.pick (-4) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-4) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[8, 0], [8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [8], [8]]])))) (.go [[.r]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[8, 0], [8], [8], [8, 0, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8], [8]], [[8, 0], [8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8, 0], [8], [8], [8]]]))))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick 4 [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [0, 0, 8, 0], [0, 8, 0], [8, 0, 0], [8], [8], [8]], [[8, 0], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[8, 0], [8, 0], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8]]]))) (.go [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8], [0, 0, 8, 0], [0, 8, 0], [8, 0, 0], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [0, 8, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8]]])))))) (.pick (-4) [[.f]] [[.r]] (.go [[.r]] (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [0, 8], [8, 0], [8], [8, 0], [0, 0, 0, 8], [0, 8, 0], [0, 0, 8], [8], [8], [8]], [[8, 0], [0, 8], [8, 0], [8], [0, 8], [0, 0, 8, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8]], [[8, 0], [0, 8], [8, 0], [8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [0, 0, 8], [8], [8], [8]], [[8, 0], [8, 0], [0, 8], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [8, 0, 0], [8], [8], [8]]])))))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [8, 0, 0], [8], [8], [8]], [[8, 0], [8], [0, 8], [0, 0, 0, 8], [8, 0, 0], [8, 0, 0], [8], [8], [8]], [[8, 0], [8], [8, 0], [8, 0, 0, 0], [8, 0, 0], [0, 0, 8], [8], [8], [8]]])))))))))))),
  (⟨2, 4, 1, 3, true, false, false, 8, 14, 1, 91, 403⟩, .go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.b]] (.left (.pick 0 [[.r, .f, .f]] [[.f, .f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-4) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 0, 0, 8], [0, 8, 0], [8, 0], [8], [8], [8], [8]]]))))) (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [0, 8, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [8, 0, 0, 0], [0, 8, 0], [8, 0], [8], [8], [8], [8]]]))) (.go [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8], [0, 8, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [8, 0, 0, 0], [0, 8, 0], [8, 0], [8], [8], [8], [8]]])))))))) (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-8) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.f]] (.go [[.r]] (.right (.go [[.b, .r], [.r, .b]] (.go [[.r], [.f, .r, .b]] (.stop [[[0, 8], [0, 8], [8], [8], [0, 0, 0, 8], [0, 8, 0], [0, 8], [8], [8], [8], [8]], [[0, 8], [0, 8], [8], [8], [8, 0, 0, 0], [8, 0, 0], [8, 0], [8], [8], [8], [8]], [[0, 8], [0, 8], [8], [8], [0, 0, 8, 0], [0, 8, 0], [0, 8], [8], [8], [8], [8]], [[8, 0], [8, 0], [8], [8], [0, 8, 0, 0], [8, 0, 0], [0, 8], [8], [8], [8], [8]]])))))) (.pick 4 [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [0, 0, 8, 0], [0, 8, 0], [0, 8], [8], [8], [8], [8]], [[8, 0], [8, 0], [0, 0, 0, 8], [8, 0, 0], [8, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [8, 0, 0, 0], [8, 0, 0], [0, 8], [8], [8], [8], [8]]]))) (.go [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 8], [0, 0, 8, 0], [0, 8, 0], [0, 8], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [0, 0, 0, 8], [8, 0, 0], [8, 0], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8], [0, 8, 0, 0], [0, 8, 0], [0, 8], [8], [8], [8], [8]], [[0, 8], [8], [8], [0, 8], [8, 0, 0, 0], [8, 0, 0], [0, 8], [8], [8], [8], [8]]]))))))))))))))]
/-- Trees: the same for `q` in `[14, 37]`. -/
def fanAboveHumpSmallThreeC : List (FanAboveHumpSmallData × FanAboveHumpSmallTree) := [
  (⟨2, 4, 0, 4, false, false, false, 14, 37, 1, 93, 998⟩, .go [[.f]] (.go [[.b]] (.left (.go [[.f]] (.pick 0 [[.f]] [[.b, .r, .f, .f]] (.go [[.b, .b, .r, .f, .f]] (.pick 0 [[.b, .b, .r, .f, .f, .f]] [[.f]] (.go [[.r]] (.pick 0 [[.r, .f]] [[.f]] (.right (.stop [[[0, 8], [8], [8, 0], [8], [8, 0], [8], [8], [8]], [[0, 8], [8], [0, 8], [8], [8, 0], [8], [8], [8]]])) (.go [[.r]] (.right (.stop [[[8], [8, 0], [8], [8, 0], [8], [8, 0], [8], [8], [8]], [[8], [8, 0], [8], [0, 8], [8], [8, 0], [8], [8], [8]]]))))) (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [0, 8], [8], [8, 0], [8], [8], [8]], [[8], [8], [8, 0], [8], [8, 0], [8], [8], [8]]])))))) (.go [[.b, .b, .r, .f, .f]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f]] (.go [[.r]] (.go [[.f]] (.right (.go [[.r]] (.stop [[[8], [8], [8], [0, 8], [8], [0, 8], [8], [8], [8]], [[8], [8], [8], [8, 0], [8], [8, 0], [8], [8], [8]]]))))) (.go [[.r]] (.pick 0 [[.f]] [[.r, .f]] (.right (.stop [[[8, 0], [8], [8, 0], [8], [0, 8], [8], [8], [8]], [[8, 0], [8], [0, 8], [8], [8, 0], [8], [8], [8]]])) (.go [[.r]] (.right (.stop [[[8], [0, 8], [8], [8, 0], [8], [0, 8], [8], [8], [8]], [[8], [0, 8], [8], [0, 8], [8], [8, 0], [8], [8], [8]]])))))))))))),
  (⟨2, 4, 0, 4, true, false, false, 14, 37, 1, 93, 998⟩, .go [[.r]] (.go [[.f]] (.go [[.b]] (.left (.go [[.f]] (.pick 0 [[.b, .r, .f, .f]] [[.f]] (.go [[.b, .b, .r, .f, .f]] (.pick 0 [[.b, .b, .r, .f, .f, .f]] [[.f]] (.go [[.r]] (.pick 0 [[.r, .f]] [[.f]] (.go [[.r]] (.right (.stop [[[8], [0, 8], [8], [8, 0], [8], [0, 8], [8], [8], [8], [8]], [[8], [0, 8], [8], [0, 8], [8], [0, 8], [8], [8], [8], [8]]]))) (.right (.stop [[[8, 0], [8], [8, 0], [8], [0, 8], [8], [8], [8], [8]], [[8, 0], [8], [0, 8], [8], [0, 8], [8], [8], [8], [8]]])))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [0, 8], [8], [0, 8], [8], [8], [8], [8]], [[8], [8], [8], [8, 0], [8], [0, 8], [8], [8], [8], [8]]]))))))) (.go [[.b, .b, .r, .f, .f]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f]] (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [0, 8], [8], [0, 8], [8], [8], [8], [8]], [[8], [8], [8, 0], [8], [8, 0], [8], [8], [8], [8]]])))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [8, 0], [8], [0, 8], [8], [8], [8], [8]], [[8], [8], [8], [0, 8], [8], [8, 0], [8], [8], [8], [8]]]))))))))))))),
  (⟨2, 4, 1, 4, false, false, false, 14, 37, 1, 52, 998⟩, .go [[.b]] (.go [[.r]] (.left (.go [[.r, .f]] (.pick 0 [[.f]] [[.b, .r, .f, .f]] (.go [[.b, .b, .r, .f, .f]] (.pick 4 [[.b, .b, .r, .f, .f, .f]] [[.f]] (.go [[.r]] (.pick 0 [[.r, .f]] [[.f]] (.right (.stop [[[0, 8], [8], [8, 0], [8], [0, 8], [8], [8], [8]], [[0, 8], [8], [0, 8], [8], [8, 0], [8], [8], [8]]])) (.go [[.r]] (.right (.stop [[[8], [8, 0], [8], [8, 0], [8], [0, 8], [8], [8], [8]], [[8], [8, 0], [8], [0, 8], [8], [8, 0], [8], [8], [8]]]))))) (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [0, 8], [8], [0, 8], [8], [8], [8]], [[8], [8], [8, 0], [8], [8, 0], [8], [8], [8]]])))))) (.go [[.b, .b, .r, .f, .f]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f]] (.go [[.r]] (.go [[.f]] (.right (.go [[.r]] (.stop [[[8], [8], [8], [0, 8], [8], [0, 8], [8], [8], [8]], [[8], [8], [8], [8, 0], [8], [0, 8], [8], [8], [8]]]))))) (.go [[.r]] (.pick 0 [[.f]] [[.r, .f]] (.right (.stop [[[8, 0], [8], [8, 0], [8], [0, 8], [8], [8], [8]], [[8, 0], [8], [0, 8], [8], [0, 8], [8], [8], [8]]])) (.go [[.r]] (.right (.stop [[[8], [0, 8], [8], [8, 0], [8], [0, 8], [8], [8], [8]], [[8], [0, 8], [8], [0, 8], [8], [0, 8], [8], [8], [8]]])))))))))))),
  (⟨2, 4, 1, 4, true, false, false, 14, 37, 1, 52, 998⟩, .go [[.b]] (.go [[.r]] (.left (.go [[.r, .f]] (.pick 0 [[.f]] [[.b, .r, .f, .f]] (.go [[.b, .b, .r, .f, .f]] (.pick 4 [[.b, .b, .r, .f, .f, .f]] [[.f]] (.go [[.r]] (.pick 0 [[.r, .f]] [[.f]] (.go [[.r]] (.right (.stop [[[8], [0, 8], [8], [8, 0], [8], [0, 8], [8], [8], [8]], [[8], [0, 8], [8], [0, 8], [8], [8, 0], [8], [8], [8]]]))) (.right (.stop [[[8, 0], [8], [8, 0], [8], [0, 8], [8], [8], [8]], [[8, 0], [8], [0, 8], [8], [8, 0], [8], [8], [8]]])))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [0, 8], [8], [0, 8], [8], [8], [8]], [[8], [8], [8], [8, 0], [8], [8, 0], [8], [8], [8]]]))))))) (.go [[.b, .b, .r, .f, .f]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f]] (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [0, 8], [8], [0, 8], [8], [8], [8]], [[8], [8], [8, 0], [8], [0, 8], [8], [8], [8]]])))) (.go [[.r]] (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [0, 8], [8], [8, 0], [8], [0, 8], [8], [8], [8]], [[8], [0, 8], [8], [0, 8], [8], [0, 8], [8], [8], [8]]]))) (.right (.stop [[[0, 8], [8], [8, 0], [8], [0, 8], [8], [8], [8]], [[8, 0], [8], [0, 8], [8], [0, 8], [8], [8], [8]]]))))))))))),
  (⟨2, 4, 0, 3, false, false, false, 14, 37, 1, 93, 380⟩, .go [[.f]] (.go [[.b, .r]] (.left (.go [[.r, .f]] (.pick 0 [[.f]] [[.b, .r, .f, .f]] (.go [[.b, .b, .r, .f, .f]] (.pick 4 [[.b, .b, .r, .f, .f, .f]] [[.f]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8, 0], [8], [8, 0], [8], [8], [8]], [[8, 0], [8], [0, 8], [8], [8, 0], [8], [8], [8]]])))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r], [.f, .r, .b]] (.stop [[[0, 8], [8, 0], [8], [0, 8], [8], [8, 0], [8], [8], [8]], [[8, 0], [8, 0], [8], [8, 0], [8], [8, 0], [8], [8], [8]]]))))))) (.go [[.b, .b, .r, .f, .f]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 8], [8], [0, 8], [8], [8], [8]], [[8, 0], [8], [8, 0], [8], [8, 0], [8], [8], [8]]])))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r], [.f, .r, .b]] (.stop [[[0, 8], [8, 0], [8], [8, 0], [8], [0, 8], [8], [8], [8]], [[0, 8], [8, 0], [8], [0, 8], [8], [8, 0], [8], [8], [8]]])))))))))))),
  (⟨2, 4, 0, 3, true, false, false, 14, 37, 1, 93, 380⟩, .go [[.r]] (.go [[.f]] (.go [[.b, .r]] (.left (.go [[.r, .f]] (.pick 0 [[.b, .r, .f, .f]] [[.f]] (.go [[.b, .b, .r, .f, .f]] (.pick 0 [[.b, .b, .r, .f, .f, .f]] [[.f]] (.go [[.r]] (.pick 0 [[.r, .f]] [[.f]] (.right (.go [[.b, .r], [.r, .b]] (.stop [[[0, 8], [0, 8], [8], [8, 0], [8], [0, 8], [8], [8], [8], [8]], [[0, 8], [0, 8], [8], [0, 8], [8], [0, 8], [8], [8], [8], [8]]]))) (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [8], [8, 0], [8], [0, 8], [8], [8], [8], [8]], [[8, 0], [8, 0], [8], [0, 8], [8], [0, 8], [8], [8], [8], [8]]]))))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 8], [8], [0, 8], [8], [8], [8], [8]], [[8, 0], [8], [8, 0], [8], [0, 8], [8], [8], [8], [8]]])))))) (.go [[.b, .b, .r, .f, .f]] (.pick (-4) [[.f]] [[.b, .b, .r, .f, .f, .f]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r], [.f, .r, .b]] (.stop [[[0, 8], [8, 0], [8], [0, 8], [8], [0, 8], [8], [8], [8], [8]], [[0, 8], [8, 0], [8], [8, 0], [8], [8, 0], [8], [8], [8], [8]]]))))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8, 0], [8], [0, 8], [8], [8], [8], [8]], [[8, 0], [8], [0, 8], [8], [8, 0], [8], [8], [8], [8]]])))))))))))),
  (⟨2, 4, 1, 3, false, false, false, 14, 37, 1, 52, 380⟩, .go [[.b]] (.go [[.r]] (.left (.go [[.r, .f]] (.pick 0 [[.f]] [[.b, .r, .f, .f]] (.go [[.b, .b, .r, .f, .f]] (.pick 4 [[.b, .b, .r, .f, .f, .f]] [[.f]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8, 0], [8], [0, 8], [8], [8], [8]], [[8, 0], [8], [0, 8], [8], [8, 0], [8], [8], [8]]])))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r], [.f, .r, .b]] (.stop [[[0, 8], [8, 0], [8], [0, 8], [8], [0, 8], [8], [8], [8]], [[0, 8], [8, 0], [8], [8, 0], [8], [8, 0], [8], [8], [8]]]))))))) (.go [[.b, .b, .r, .f, .f]] (.pick 0 [[.f]] [[.b, .b, .r, .f, .f, .f]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 8], [8], [0, 8], [8], [8], [8]], [[8, 0], [8], [8, 0], [8], [0, 8], [8], [8], [8]]])))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r], [.f, .r, .b]] (.stop [[[8, 0], [8, 0], [8], [8, 0], [8], [0, 8], [8], [8], [8]], [[0, 8], [8, 0], [8], [0, 8], [8], [0, 8], [8], [8], [8]]])))))))))))),
  (⟨2, 4, 1, 3, true, false, false, 14, 37, 1, 52, 380⟩, .go [[.b]] (.go [[.r]] (.go [[.f]] (.go [[.b]] (.left (.pick 0 [[.r, .f, .f]] [[.f, .f]] (.go [[.b, .b, .r, .f, .f]] (.pick 0 [[.b, .b, .r, .f, .f, .f]] [[.f]] (.go [[.r]] (.pick 0 [[.r, .f]] [[.f]] (.go [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 8], [8], [8, 0], [8], [0, 8], [8], [8], [8], [8]], [[8, 0], [8], [0, 8], [8], [0, 8], [8], [8, 0], [8], [8], [8], [8]]])))) (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8, 0], [8], [8, 0], [8], [0, 8], [8], [8], [8], [8]], [[8, 0], [8, 0], [8], [0, 8], [8], [8, 0], [8], [8], [8], [8]]]))))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 8], [8], [0, 8], [8], [8], [8], [8]], [[8, 0], [8], [8, 0], [8], [8, 0], [8], [8], [8], [8]]])))))) (.go [[.b, .b, .r, .f, .f]] (.pick (-4) [[.f]] [[.b, .b, .r, .f, .f, .f]] (.go [[.f]] (.go [[.r]] (.right (.go [[.b, .r], [.r, .b]] (.go [[.r], [.f, .r, .b]] (.stop [[[0, 8], [0, 8], [8], [8], [0, 8], [8], [8, 0], [8], [8], [8], [8]], [[8, 0], [8, 0], [8], [8], [8, 0], [8], [8, 0], [8], [8], [8], [8]]])))))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8, 0], [8], [8, 0], [8], [8], [8], [8]], [[8, 0], [8], [0, 8], [8], [8, 0], [8], [8], [8], [8]]]))))))))))))]
/-- Trees: the additional trees for `q` in `[4, 21/5]`. -/
def fanAboveHumpSmallFour : List (FanAboveHumpSmallData × FanAboveHumpSmallTree) := [
  (⟨1, 3, 1, 3, true, false, false, 20, 21, 5, 727, 1235⟩, .go [[.b]] (.left (.go [[.f]] (.ask 5 54 (.ask 1 40 (.ask 2 40 (.ask 4 40 (.ask 5 40 (.go [[.f]] (.go [[.r]] (.pick (-4) [[.r, .f]] [[.f]] (.go [[.r]] (.right (.stop [[[8], [0, 8], [8], [8], [8], [8]]]))) (.right (.stop [[[8, 0], [8], [8], [8], [8]]]))))) (.pick (-8) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick (-4) [[.r, .f]] [[.f]] (.go [[.r]] (.right (.stop [[[8], [0, 8], [8], [0, 8, 0], [8], [8]], [[8], [8, 0], [8], [0, 8, 0], [8], [8]]]))) (.right (.stop [[[8, 0], [8], [0, 8, 0], [8], [8]]])))) (.ask 0 40 (.pick (-8) [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.stop [[[0, 8], [8, 0], [8, 0], [8, 0, 0], [8], [8]], [[0, 8], [8, 0], [0, 8], [8, 0, 0], [8], [8]], [[8, 0], [8, 0], [0, 8], [0, 0, 8], [8], [8]]])))) (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8, 0], [0, 8], [8, 0, 0], [8], [8]], [[8], [8, 0], [8, 0], [8, 0, 0], [8], [8]], [[8], [0, 8], [8, 0], [0, 0, 8], [8], [8]]]))) (.right (.stop [[[0, 8], [0, 8], [8, 0, 0], [8], [8]], [[0, 8], [8, 0], [8, 0, 0], [8], [8]], [[8, 0], [8, 0], [0, 0, 8], [8], [8]]])))) (.ask 3 40 (.ask 7 40 (.ask 6 40 (.go [[.r]] (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8, 0], [8], [8, 0, 0], [8], [8]], [[8], [0, 8], [8], [8, 0, 0], [8], [8]]]))) (.right (.stop [[[0, 8], [8], [8, 0, 0], [8], [8]], [[8, 0], [8], [8, 0, 0], [8], [8]]])))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.stop [[[0, 8], [8, 0], [8], [8, 0, 0], [8], [8]], [[0, 8], [8, 0], [8], [0, 0, 8], [8], [8]]])))))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [8, 0, 0], [8], [8]], [[8], [8], [8], [0, 0, 8], [8], [8]]])))))) (.ask 6 54 (.go [[.r]] (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8, 0], [8], [8, 0, 0], [8], [8]], [[8], [0, 8], [8], [8, 0, 0], [8], [8]]]))) (.right (.stop [[[0, 8], [8], [8, 0, 0], [8], [8]], [[8, 0], [8], [8, 0, 0], [8], [8]]])))) (.pick 0 [[.f]] [[.r]] (.right (.go [[.b]] (.go [[.f]] (.stop [[[8], [8], [8, 0], [8, 0, 0], [8], [8]], [[8], [8], [8, 0], [0, 0, 8], [8], [8]]])))) (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [0, 8], [8, 0, 0], [8], [8]]])))))))))) (.go [[.f]] (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8]]])))))) (.pick (-4) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick (-8) [[.r, .f]] [[.f]] (.go [[.r]] (.right (.stop [[[8], [0, 8], [8], [8, 0, 0], [8], [8]]]))) (.right (.stop [[[8, 0], [8], [8, 0, 0], [8], [8]]])))) (.go [[.r]] (.pick (-8) [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [0, 8], [8], [0, 0, 8], [8], [8]], [[8], [8, 0], [8], [8, 0, 0], [8], [8]], [[8], [8, 0], [8], [0, 0, 8], [8], [8]]]))) (.right (.stop [[[0, 8], [8], [8, 0, 0], [8], [8]], [[0, 8], [8], [0, 0, 8], [8], [8]], [[8, 0], [8], [0, 0, 8], [8], [8]]])))))) (.pick (-4) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick (-8) [[.r, .f]] [[.f]] (.go [[.r]] (.right (.stop [[[8], [0, 8], [8], [8, 0, 0], [8], [8]]]))) (.right (.stop [[[8, 0], [8], [8, 0, 0], [8], [8]]])))) (.go [[.r]] (.pick (-8) [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [0, 8], [8], [0, 0, 8], [8], [8]], [[8], [8, 0], [8], [8, 0, 0], [8], [8]], [[8], [8, 0], [8], [0, 0, 8], [8], [8]]]))) (.right (.stop [[[0, 8], [8], [8, 0, 0], [8], [8]], [[0, 8], [8], [0, 0, 8], [8], [8]], [[8, 0], [8], [0, 0, 8], [8], [8]]])))))) (.ask 4 40 (.go [[.b, .r, .f, .f], [.r, .f]] (.ask 0 40 (.pick (-8) [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.stop [[[0, 8], [8, 0], [8, 0], [8, 0], [8], [8]], [[0, 8], [8, 0], [0, 8], [8, 0], [8], [8]]])))) (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8, 0], [0, 8], [8, 0], [8], [8]], [[8], [8, 0], [8, 0], [8, 0], [8], [8]]]))) (.right (.stop [[[0, 8], [0, 8], [8, 0], [8], [8]], [[0, 8], [8, 0], [8, 0], [8], [8]]])))) (.ask 3 40 (.ask 1 40 (.ask 2 40 (.ask 7 40 (.ask 6 40 (.go [[.r]] (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8, 0], [8], [8, 0], [8], [8]], [[8], [0, 8], [8], [8, 0], [8], [8]]]))) (.right (.stop [[[0, 8], [8], [8, 0], [8], [8]], [[8, 0], [8], [8, 0], [8], [8]]])))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.stop [[[0, 8], [8, 0], [8], [8, 0], [8], [8]]])))))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [8, 0], [8], [8]]])))))) (.pick (-8) [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.stop [[[0, 8], [8, 0], [0, 8], [8, 0], [8], [8]]])))) (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8, 0], [8, 0], [8, 0], [8], [8]]]))) (.right (.stop [[[0, 8], [8, 0], [8, 0], [8], [8]]]))))) (.pick (-8) [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.stop [[[0, 8], [8, 0], [0, 8], [8, 0], [8], [8]]])))) (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8, 0], [8, 0], [8, 0], [8], [8]]]))) (.right (.stop [[[0, 8], [8, 0], [8, 0], [8], [8]]]))))) (.ask 1 40 (.ask 2 40 (.ask 7 40 (.ask 6 54 (.go [[.r]] (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8, 0], [8], [8, 0], [8], [8]], [[8], [0, 8], [8], [8, 0], [8], [8]]]))) (.right (.stop [[[0, 8], [8], [8, 0], [8], [8]], [[8, 0], [8], [8, 0], [8], [8]]])))) (.go [[.f]] (.right (.go [[.b]] (.go [[.f]] (.stop [[[8], [8], [8], [8, 0], [8], [8]]])))))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [8, 0], [8], [8]]])))))) (.pick (-8) [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.stop [[[0, 8], [8, 0], [8, 0], [8, 0], [8], [8]], [[0, 8], [8, 0], [0, 8], [8, 0], [8], [8]]])))) (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8, 0], [0, 8], [8, 0], [8], [8]], [[8], [8, 0], [8, 0], [8, 0], [8], [8]]]))) (.right (.stop [[[0, 8], [0, 8], [8, 0], [8], [8]], [[0, 8], [8, 0], [8, 0], [8], [8]]]))))) (.pick (-8) [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.stop [[[0, 8], [8, 0], [8, 0], [8, 0], [8], [8]], [[0, 8], [8, 0], [0, 8], [8, 0], [8], [8]]])))) (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8, 0], [0, 8], [8, 0], [8], [8]], [[8], [8, 0], [8, 0], [8, 0], [8], [8]]]))) (.right (.stop [[[0, 8], [0, 8], [8, 0], [8], [8]], [[0, 8], [8, 0], [8, 0], [8], [8]]])))))))) (.pick (-12) [[.f]] [[.b, .r, .f, .f], [.r, .f]] (.go [[.r]] (.pick (-4) [[.r, .f]] [[.f]] (.go [[.r]] (.right (.stop [[[8], [0, 8], [8], [8, 0, 0], [8], [8]]]))) (.right (.stop [[[8, 0], [8], [8, 0, 0], [8], [8]]])))) (.pick (-8) [[.f]] [[.r]] (.right (.go [[.b], [.r, .b, .r]] (.go [[.r, .f, .r], [.f]] (.stop [[[0, 8], [8, 0], [0, 8], [8, 0, 0], [8], [8]], [[8, 0], [8, 0], [0, 8], [0, 0, 8], [8], [8]]])))) (.pick (-4) [[.f]] [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8, 0], [8, 0], [8, 0, 0], [8], [8]], [[8], [0, 8], [8, 0], [0, 0, 8], [8], [8]]]))) (.right (.stop [[[0, 8], [8, 0], [8, 0, 0], [8], [8]], [[8, 0], [8, 0], [0, 0, 8], [8], [8]]])))))))))),
  (⟨2, 4, 0, 3, false, false, false, 20, 21, 5, 326, 470⟩, .go [[.f]] (.go [[.b]] (.left (.go [[.f]] (.ask 5 40 (.go [[.f]] (.go [[.b, .b, .r, .f, .f]] (.ask 8 40 (.ask 7 40 (.ask 8 29 (.ask 4 40 (.ask 3 40 (.go [[.b, .r, .f, .f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.b, .b, .r, .f, .f, .f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))))) (.go [[.f]] (.go [[.f]] (.right (.go [[.b]] (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]]))))))) (.go [[.f]] (.go [[.f]] (.right (.go [[.b]] (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]]))))))) (.ask 3 40 (.go [[.b, .r, .f, .f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.b, .b, .r, .f, .f, .f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))))) (.ask 7 40 (.go [[.f]] (.go [[.f]] (.right (.go [[.b]] (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]])))))) (.ask 8 54 (.go [[.b, .r, .f, .f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.f]] (.go [[.f]] (.right (.go [[.b]] (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]]))))))))))) (.ask 4 40 (.go [[.b, .r, .f, .f]] (.go [[.b, .b, .r, .f, .f]] (.ask 8 40 (.go [[.f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))) (.ask 7 40 (.ask 7 29 (.ask 8 54 (.go [[.f]] (.ask 11 40 (.go [[.f]] (.right (.ask 10 40 (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])) (.go [[.r, .b, .r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.r]] (.go [[.f]] (.right (.ask 10 40 (.go [[.r, .b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]])) (.go [[.b, .r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]])))))))) (.ask 3 40 (.go [[.b, .r, .f, .f]] (.go [[.r]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]])))))) (.go [[.b, .b, .r, .f, .f, .f]] (.go [[.r]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]])))))))) (.ask 8 54 (.go [[.f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.b, .r, .f, .f]] (.go [[.r]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]])))))))) (.go [[.f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))))))) (.go [[.f]] (.go [[.b, .b, .r, .f, .f]] (.ask 8 40 (.ask 6 40 (.ask 7 40 (.ask 8 29 (.go [[.r, .f]] (.ask 11 40 (.go [[.f]] (.right (.ask 10 40 (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])) (.ask 9 40 (.ask 10 54 (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])) (.go [[.r, .b, .r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))) (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))))) (.ask 9 40 (.ask 9 29 (.ask 11 54 (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8], [8]]]))))))) (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))))) (.go [[.f]] (.go [[.f]] (.right (.go [[.b]] (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]]))))))) (.go [[.r, .f]] (.ask 8 29 (.ask 11 40 (.go [[.f]] (.right (.ask 10 40 (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])) (.ask 9 40 (.ask 10 54 (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])) (.go [[.r, .b, .r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))) (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))))) (.ask 9 40 (.ask 9 29 (.ask 11 54 (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))) (.go [[.r]] (.go [[.f]] (.go [[.r]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8], [8]]]))))))) (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))))) (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))))) (.ask 7 40 (.go [[.f]] (.go [[.f]] (.right (.go [[.b]] (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]])))))) (.ask 3 40 (.go [[.b, .r, .f, .f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.b, .b, .r, .f, .f, .f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))))))) (.ask 7 40 (.go [[.f]] (.go [[.f]] (.right (.go [[.b]] (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]])))))) (.ask 8 54 (.ask 6 40 (.go [[.r, .f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.b, .r, .f, .f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))))) (.go [[.f]] (.go [[.f]] (.right (.go [[.b]] (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]]))))))))))))))))),
  (⟨2, 4, 1, 3, false, false, false, 20, 21, 5, 182, 470⟩, .go [[.f]] (.go [[.b, .b]] (.left (.go [[.f]] (.go [[.f]] (.ask 8 40 (.go [[.f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8]]]))))) (.ask 7 40 (.go [[.b, .b, .r, .f, .f, .f]] (.go [[.r]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))))) (.go [[.f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8]]])))))))))))),
  (⟨2, 4, 1, 3, true, false, false, 20, 21, 5, 182, 470⟩, .go [[.f]] (.go [[.b, .b]] (.left (.go [[.f]] (.go [[.f]] (.ask 7 40 (.ask 6 40 (.ask 6 29 (.ask 8 40 (.ask 7 29 (.go [[.r, .f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.f]] (.go [[.f]] (.right (.go [[.b]] (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))))) (.go [[.r, .f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8]]])))))) (.go [[.b, .b, .r, .f, .f, .f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8]]])))))) (.go [[.b, .b, .r, .f, .f, .f]] (.go [[.f]] (.right (.go [[.b]] (.stop [[[8], [8], [8], [8], [8], [8], [8]]])))))) (.go [[.f]] (.go [[.f]] (.right (.go [[.b]] (.ask 8 40 (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])) (.ask 7 54 (.ask 8 54 (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])) (.ask 9 40 (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])) (.ask 9 54 (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])) (.go [[.f, .r, .b]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))))))))))))),
  (⟨2, 4, 1, 4, false, false, true, 20, 21, 5, 182, 470⟩, .ask 4 40 (.go [[.f]] (.go [[.b, .b]] (.left (.go [[.f]] (.go [[.f]] (.ask 8 40 (.go [[.f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))))) (.ask 7 40 (.go [[.b, .b, .r, .f, .f, .f]] (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.f]] (.go [[.r]] (.go [[.f]] (.right (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))))))))))) (.go [[.b]] (.left (.go [[.f]] (.ask 5 40 (.go [[.f]] (.go [[.b, .b, .r, .f, .f]] (.ask 7 40 (.go [[.f]] (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]]))))) (.ask 8 40 (.go [[.b, .b, .r, .f, .f, .f]] (.go [[.r]] (.ask 10 40 (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))) (.go [[.r, .f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]])))))) (.go [[.f]] (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]]))))))))) (.go [[.b, .r, .f, .f]] (.ask 6 40 (.go [[.r]] (.ask 8 40 (.go [[.f]] (.go [[.r]] (.ask 10 40 (.go [[.f]] (.right (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))) (.ask 9 40 (.go [[.r, .f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]]))) (.ask 7 40 (.ask 9 54 (.go [[.r, .f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]]))) (.go [[.f]] (.right (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))))))) (.ask 7 40 (.ask 6 29 (.go [[.r, .f]] (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.b, .b, .r, .f, .f, .f]] (.ask 9 40 (.go [[.r]] (.ask 11 40 (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]]))) (.ask 10 40 (.ask 10 29 (.go [[.r, .f]] (.right (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))) (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]])))) (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]])))))) (.ask 9 54 (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]])))) (.ask 10 40 (.ask 7 29 (.go [[.f]] (.go [[.r]] (.go [[.b]] (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8], [8], [8]]])))))) (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]]))))))))) (.go [[.f]] (.go [[.r]] (.ask 10 40 (.go [[.f]] (.right (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))) (.go [[.r, .f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]]))))))))) (.go [[.b, .b, .r, .f, .f]] (.ask 8 40 (.go [[.f]] (.go [[.r]] (.go [[.f]] (.right (.go [[.r]] (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))))) (.ask 7 40 (.ask 3 40 (.go [[.b, .r, .f, .f]] (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.b, .b, .r, .f, .f, .f]] (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]])))))) (.go [[.f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))))))))))))))),
  (⟨2, 4, 1, 4, true, false, true, 20, 21, 5, 182, 470⟩, .go [[.f]] (.go [[.b, .b]] (.left (.go [[.f]] (.go [[.f]] (.ask 7 40 (.ask 8 40 (.go [[.f]] (.go [[.r]] (.ask 7 29 (.ask 11 40 (.ask 9 40 (.go [[.r, .f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))) (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]])))) (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]])))) (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]])))))) (.ask 6 40 (.ask 6 29 (.go [[.r, .f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))))) (.go [[.b, .b, .r, .f, .f, .f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]]))))))) (.go [[.b, .b, .r, .f, .f, .f]] (.go [[.r]] (.go [[.f]] (.go [[.r]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8], [8]]])))))))) (.go [[.f]] (.go [[.r]] (.go [[.f]] (.right (.stop [[[8], [8], [8], [8], [8], [8], [8]]]))))))))))),
  (⟨2, 4, 0, 3, true, false, false, 20, 21, 5, 326, 470⟩, .go [[.r]] (.go [[.f]] (.ask 5 54 (.go [[.f]] (.go [[.b, .b]] (.left (.go [[.f]] (.go [[.f]] (.pick (-4) [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] [[.f]] (.go [[.r]] (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [8], [0, 0, 8, 0], [8], [8], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 0, 0, 8], [8], [8], [8], [8], [8], [8]], [[8, 0], [8], [8], [0, 8, 0, 0], [8], [8], [8], [8], [8], [8]], [[8, 0], [8], [8], [8, 0, 0, 0], [8], [8], [8], [8], [8], [8]]]))))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 0, 0, 8], [8], [8], [8], [8], [8], [8]], [[8, 0], [8], [8, 0, 0, 0], [8], [8], [8], [8], [8], [8]], [[8, 0], [8], [0, 0, 8, 0], [8], [8], [8], [8], [8], [8]], [[8, 0], [8], [0, 8, 0, 0], [8], [8], [8], [8], [8], [8]]])))))))))) (.go [[.b]] (.left (.go [[.f]] (.go [[.f]] (.go [[.b, .b, .r, .f, .f], [.b, .r, .f], [.r]] (.pick (-32) [[.f]] [[.b, .b, .r, .f, .f, .f], [.b, .r, .f, .f], [.r, .f]] (.go [[.f]] (.go [[.r]] (.right (.go [[.b, .r], [.r, .b]] (.go [[.r], [.f, .r, .b]] (.stop [[[0, 8], [0, 8], [8], [8], [0, 0, 0, 8], [0, 0, 8], [8], [8], [8], [8], [8]], [[8, 0], [0, 8], [8], [8], [8, 0, 0, 0], [8, 0, 0], [8], [8], [8], [8], [8]], [[0, 8], [0, 8], [8], [8], [0, 0, 8, 0], [0, 8, 0], [8], [8], [8], [8], [8]], [[8, 0], [8, 0], [8], [8], [0, 8, 0, 0], [8, 0, 0], [8], [8], [8], [8], [8]], [[0, 8], [0, 8], [8], [8], [0, 8, 0, 0], [8, 0, 0], [8], [8], [8], [8], [8]]])))))) (.go [[.f]] (.right (.go [[.b], [.r, .b, .r]] (.stop [[[8, 0], [8], [0, 0, 8, 0], [0, 0, 8], [8], [8], [8], [8], [8]], [[8, 0], [8], [0, 0, 0, 8], [8, 0, 0], [8], [8], [8], [8], [8]], [[8, 0], [8], [0, 8, 0, 0], [0, 8, 0], [8], [8], [8], [8], [8]], [[8, 0], [8], [8, 0, 0, 0], [8, 0, 0], [8], [8], [8], [8], [8]]])))))))))))))]

theorem fanAboveHumpSmall_good_closed : ∀ X ∈ fanAboveHumpSmallClosed, X.1.good X.2 = true := by decide +kernel
theorem fanAboveHumpSmall_good_oneA : ∀ X ∈ fanAboveHumpSmallOneA, X.1.good X.2 = true := by decide +kernel
theorem fanAboveHumpSmall_good_oneB : ∀ X ∈ fanAboveHumpSmallOneB, X.1.good X.2 = true := by decide +kernel
theorem fanAboveHumpSmall_good_two : ∀ X ∈ fanAboveHumpSmallTwo, X.1.good X.2 = true := by decide +kernel
theorem fanAboveHumpSmall_good_threeA : ∀ X ∈ fanAboveHumpSmallThreeA, X.1.good X.2 = true := by decide +kernel
theorem fanAboveHumpSmall_good_threeB : ∀ X ∈ fanAboveHumpSmallThreeB, X.1.good X.2 = true := by decide +kernel
theorem fanAboveHumpSmall_good_threeC : ∀ X ∈ fanAboveHumpSmallThreeC, X.1.good X.2 = true := by decide +kernel
theorem fanAboveHumpSmall_good_four : ∀ X ∈ fanAboveHumpSmallFour, X.1.good X.2 = true := by decide +kernel

/-! ### Certificates are sound -/

/-- The sum of the numbers in a list times the values of `g`, from place `i` on. -/
noncomputable def fanAboveHumpSmallDot (g : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 0
  | i, p :: P => p * g i + fanAboveHumpSmallDot g (i + 1) P

theorem fanAboveHumpSmall_dot_modify (g : ℕ → ℝ) (k : ℕ) : ∀ (P : List ℕ) (i j : ℕ), j < P.length → fanAboveHumpSmallDot g i (P.modify j (· + k)) = fanAboveHumpSmallDot g i P + k * g (i + j)
  | [], _, _, h => by simp at h
  | p :: P, i, 0, _ => by
    simp only [List.modify_zero_cons, fanAboveHumpSmallDot, Nat.add_zero]
    push_cast; ring
  | p :: P, i, j + 1, h => by
    simp only [List.modify_succ_cons, fanAboveHumpSmallDot]
    rw [fanAboveHumpSmall_dot_modify g k P (i + 1) j (by simpa using h), show i + 1 + j = i + (j + 1) by omega]; ring

theorem fanAboveHumpSmall_dot_zero (g : ℕ → ℝ) : ∀ k i, fanAboveHumpSmallDot g i (List.replicate k 0) = 0
  | 0, _ => rfl
  | k + 1, i => by simp [List.replicate_succ, fanAboveHumpSmallDot, fanAboveHumpSmall_dot_zero g k]

theorem fanAboveHumpSmall_add (N k : ℕ) (W : List ℝ) : ∀ (r : Wy) (p : Bool × ℕ) (P : List ℕ), In N P.length r p = true →
    (fanAboveHumpSmallAdd N k r p P).length = P.length ∧ fanAboveHumpSmallDot (fun i => W.getD i 0) 0 (fanAboveHumpSmallAdd N k r p P) = fanAboveHumpSmallDot (fun i => W.getD i 0) 0 P + k * Co N W r p
  | [], _, P, _ => ⟨rfl, by simp [fanAboveHumpSmallAdd, fanAboveHumpEvenBothCost]⟩
  | s :: r, p, P, h => by
    simp only [fanAboveHumpEvenBothIn, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, b⟩ := fanAboveHumpSmall_add N k W r (Nx s p) (P.modify (Lk N s p) (· + k)) (by simpa using h.2)
    refine ⟨by rw [fanAboveHumpSmallAdd, a]; simp, ?_⟩
    rw [fanAboveHumpSmallAdd, b, fanAboveHumpSmall_dot_modify _ k P 0 _ h.1, fanAboveHumpEvenBothCost, Nat.zero_add]; ring

/-- The value of a list of passages with an offset. -/
noncomputable def fanAboveHumpSmallWorth (W : List ℝ) (u : ℝ) (q : List ℕ × ℤ) : ℝ := fanAboveHumpSmallDot (fun i => W.getD i 0) 0 q.1 + q.2 * u

theorem fanAboveHumpSmall_mix {N : ℕ} {W : List ℝ} {u v : ℝ} {p : Bool × ℕ} : ∀ (A : List (Wy × ℤ)) (K : List ℕ) (q : List ℕ × ℤ), K.length = A.length → (∀ a ∈ A, In N q.1.length a.1 p = true ∧ v ≤ Co N W a.1 p + a.2 * u) →
    (fanAboveHumpSmallMix N p A K q).1.length = q.1.length ∧ fanAboveHumpSmallWorth W u q + K.sum * v ≤ fanAboveHumpSmallWorth W u (fanAboveHumpSmallMix N p A K q)
  | [], [], q, _, _ => ⟨rfl, by simp [fanAboveHumpSmallMix]⟩
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | a :: A, k :: K, q, h, hA => by
    obtain ⟨h1, h2⟩ := hA a (by simp)
    obtain ⟨a1, a2⟩ := fanAboveHumpSmall_add N k W a.1 p q.1 h1
    obtain ⟨b1, b2⟩ := fanAboveHumpSmall_mix (N := N) (W := W) (u := u) (v := v) (p := p) A K (fanAboveHumpSmallAdd N k a.1 p q.1, q.2 + k * a.2) (by simpa using h) fun a' ha' => by
      rw [show (fanAboveHumpSmallAdd N k a.1 p q.1, q.2 + (k : ℤ) * a.2).1.length = q.1.length from a1]
      exact hA a' (List.mem_cons_of_mem _ ha')
    refine ⟨b1.trans a1, le_trans ?_ b2⟩
    have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k)
    simp only [fanAboveHumpSmallWorth, a2, List.sum_cons]
    push_cast
    linarith

/-- **`V` is at most the price of the robot's walk against all compared walks**: it is a sum with one part for each move, and each part is at most the price (with offset) of each way compared at this move. -/
def FanAboveHumpSmallBelow (N len : ℕ) (W : List ℝ) (u : ℝ) : List ((Bool × ℕ) × List (Wy × ℤ)) → ℝ → Prop
  | [], V => V ≤ 0
  | h :: H, V => ∃ v, (∀ a ∈ h.2, In N len a.1 h.1 = true ∧ v ≤ Co N W a.1 h.1 + a.2 * u) ∧ FanAboveHumpSmallBelow N len W u H (V - v)

theorem fanAboveHumpSmall_eval {N : ℕ} {W : List ℝ} {u : ℝ} : ∀ (H : List ((Bool × ℕ) × List (Wy × ℤ))) (C : List (List ℕ)) (q : List ℕ × ℤ) (V : ℝ), fanAboveHumpSmallFit H C = true → FanAboveHumpSmallBelow N q.1.length W u H V →
    (fanAboveHumpSmallEval N H C q).1.length = q.1.length ∧ fanAboveHumpSmallWorth W u q + 8 * V ≤ fanAboveHumpSmallWorth W u (fanAboveHumpSmallEval N H C q)
  | [], [], q, V, _, h => ⟨rfl, by simp only [FanAboveHumpSmallBelow] at h; simp only [fanAboveHumpSmallEval]; linarith⟩
  | [], _ :: _, _, _, h, _ => by simp [fanAboveHumpSmallFit] at h
  | _ :: _, [], _, _, h, _ => by simp [fanAboveHumpSmallFit] at h
  | h :: H, K :: C, q, V, hF, hB => by
    simp only [fanAboveHumpSmallFit, Bool.and_eq_true, beq_iff_eq] at hF
    obtain ⟨v, v1, v2⟩ := hB
    obtain ⟨a1, a2⟩ := fanAboveHumpSmall_mix h.2 K q hF.1.2 v1
    obtain ⟨b1, b2⟩ := fanAboveHumpSmall_eval H C (fanAboveHumpSmallMix N h.1 h.2 K q) (V - v) hF.2 (by rw [a1]; exact v2)
    refine ⟨b1.trans a1, le_trans ?_ b2⟩
    rw [hF.1.1] at a2
    push_cast at a2
    linarith

/-! ### Tours of a window against a certificate -/

/-- The price of a tour in a window: `r i` are its passages at column `i`. -/
noncomputable def fanAboveHumpSmallTour (g : ℕ → ℝ) (r : ℕ → ℕ × ℕ × ℕ × ℕ) : ℕ → ℕ → ℝ
  | 0, i => (r i).1 * g (3 * i)
  | L + 1, i => (r i).1 * g (3 * i) + (r i).2.1 * g (3 * i + 1) + (r i).2.2.1 * g (3 * i + 2) + fanAboveHumpSmallTour g r L (i + 1)
/-- The excess of a tour. -/
def fanAboveHumpSmallTotal (r : ℕ → ℕ × ℕ × ℕ × ℕ) : List (List ℤ × List ℤ × List ℤ) → ℕ → ℤ
  | [], _ => 0
  | [c], i => c.1.getD (r i).1 0
  | c :: c' :: X, i => fanAboveHumpSmallVal c (r i) + fanAboveHumpSmallTotal r (c' :: X) (i + 1)
/-- The passages `r` are possible, from the state `y` before column `i` on; the list holds the changes by the nodes `s` and `t`. -/
def FanAboveHumpSmallRun (e : ℕ) (r : ℕ → ℕ × ℕ × ℕ × ℕ) : List ℕ → ℕ → ℕ → Prop
  | [], _, _ => False
  | [t], y, i => y < 8 ∧ (r i).1 ∈ fanAboveHumpSmallFin e (y ^^^ t)
  | t :: t' :: U, y, i => y < 8 ∧ r i ∈ fanAboveHumpSmallMoves.getD (y ^^^ t) [] ∧ FanAboveHumpSmallRun e r (t' :: U) (r i).2.2.2 (i + 1)

theorem fanAboveHumpSmall_top : ∀ (A : List ℤ), ∀ a ∈ A, a ≤ fanAboveHumpSmallTop A
  | [], a, h => by simp at h
  | [b], a, h => by rw [List.mem_singleton.1 h]; exact le_rfl
  | b :: b' :: A, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (fanAboveHumpSmall_top (b' :: A) a h).trans (le_max_right _ _)

theorem fanAboveHumpSmall_row (F : ℕ → ℤ) {y : ℕ} (h : y < 8) : ([0, 1, 2, 3, 4, 5, 6, 7].map F).getD y 0 = F y := by interval_cases y <;> rfl

theorem fanAboveHumpSmall_pack {e : ℕ} {r : ℕ → ℕ × ℕ × ℕ × ℕ} : ∀ (X : List (List ℤ × List ℤ × List ℤ)) (U : List ℕ) (y i : ℕ), X.length = U.length → FanAboveHumpSmallRun e r U y i →
    fanAboveHumpSmallTotal r X i ≤ (((fanAboveHumpSmallPack e X U).head?.map Prod.snd).getD []).getD y 0
  | [], [], _, _, _, h => h.elim
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | [_], _ :: _ :: _, _, _, h, _ => by simp at h
  | _ :: _ :: _, [_], _, _, h, _ => by simp at h
  | [c], [t], y, i, _, ⟨h1, h2⟩ => by
    simp only [fanAboveHumpSmallPack, List.head?_cons, Option.map_some, Option.getD_some, fanAboveHumpSmallTotal]
    rw [fanAboveHumpSmall_row _ h1]
    exact fanAboveHumpSmall_top _ _ (List.mem_map.2 ⟨_, h2, rfl⟩)
  | c :: c' :: X, t :: t' :: U, y, i, hl, ⟨h1, h2, h3⟩ => by
    have ih := fanAboveHumpSmall_pack (c' :: X) (t' :: U) _ (i + 1) (by simpa using hl) h3
    simp only [fanAboveHumpSmallPack, List.head?_cons, Option.map_some, Option.getD_some, fanAboveHumpSmallTotal]
    rw [fanAboveHumpSmall_row _ h1]
    exact (add_le_add_right ih _).trans (fanAboveHumpSmall_top _ _ (List.mem_map.2 ⟨_, h2, rfl⟩))

theorem fanAboveHumpSmall_cover {e : ℕ} {r : ℕ → ℕ × ℕ × ℕ × ℕ} : ∀ (U : List ℕ) (y i : ℕ) (Z : List (List (ℤ × List ((List ℤ × List ℤ × List ℤ) × List ℤ)))), fanAboveHumpSmallCover U y Z = true → FanAboveHumpSmallRun e r U y i →
    (∀ c ∈ Z, ∀ v ∈ c, ∃ X, X.length = U.length ∧ v.2 = fanAboveHumpSmallPack e X U) → ∃ c ∈ Z, ∀ v ∈ c, ∀ X, X.length = U.length → v.2 = fanAboveHumpSmallPack e X U → v.1 + fanAboveHumpSmallTotal r X i ≤ 0
  | [], _, _, _, _, h, _ => h.elim
  | t :: U, y, i, Z, h, hr, hZ => by
    rw [fanAboveHumpSmallCover, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨c, c1, c2⟩ := List.any_eq_true.1 h
      refine ⟨c, c1, fun v hv X hX e' => ?_⟩
      have a := of_decide_eq_true (List.all_eq_true.1 c2 v hv)
      rw [e'] at a
      linarith [fanAboveHumpSmall_pack X (t :: U) y i hX hr]
    · rw [Bool.and_eq_true] at h
      cases U with
      | nil => simp at h
      | cons t' U =>
        obtain ⟨h1, h2, h3⟩ := hr
        obtain ⟨c, c1, c2⟩ := fanAboveHumpSmall_cover (t' :: U) _ (i + 1) _ (List.all_eq_true.1 h.2 _ h2) h3 (fun c hc v hv => by
          obtain ⟨c, c1, rfl⟩ := List.mem_map.1 hc
          obtain ⟨v, v1, rfl⟩ := List.mem_map.1 hv
          obtain ⟨X, x1, x2⟩ := hZ c c1 v v1
          match X, x1, x2 with
          | [], x1, _ => simp at x1
          | [_], x1, _ => simp at x1
          | a :: a' :: X, x1, x2 => exact ⟨a' :: X, by simpa using x1, by rw [x2]; rfl⟩)
        obtain ⟨c, c3, rfl⟩ := List.mem_map.1 c1
        refine ⟨c, c3, fun v hv X x1 x2 => ?_⟩
        match X, x1, x2 with
        | [], x1, _ => simp at x1
        | [_], x1, _ => simp at x1
        | a :: a' :: X, x1, x2 =>
          have := c2 _ (List.mem_map.2 ⟨v, hv, rfl⟩) (a' :: X) (by simpa using x1) (by rw [x2]; rfl)
          rw [x2] at this
          simp only [fanAboveHumpSmallPack, List.head?_cons, Option.map_some, Option.getD_some] at this
          simp only [fanAboveHumpSmallTotal]
          linarith

/-- The bounds `R` hold for the weights `g`, against the sizes `σ`. -/
def FanAboveHumpSmallNear (g σ : ℕ → ℝ) (R : List (ℕ × ℕ)) : Prop := ∀ i r, R[i]? = some r → (r.1 : ℝ) / 20 * σ i ≤ g i ∧ g i ≤ (r.2 : ℝ) / 20 * σ i

theorem fanAboveHumpSmall_hinge (p t : ℕ) {r : ℕ × ℕ} {g σ : ℝ} (h : (r.1 : ℝ) / 20 * σ ≤ g ∧ g ≤ (r.2 : ℝ) / 20 * σ) : 20 * ((100 * p - 1592 * t) * g) ≤ fanAboveHumpSmallHinge p r t * σ := by
  unfold fanAboveHumpSmallHinge
  split_ifs with c
  · have c' : (0 : ℝ) ≤ 100 * p - 1592 * t := by have : ((1592 * t : ℕ) : ℝ) ≤ (100 * p : ℕ) := Nat.cast_le.2 c; push_cast at this; linarith
    rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_sub c]; push_cast
    linarith [mul_le_mul_of_nonneg_left h.2 c']
  · have c := (not_le.1 c).le
    have c' : (0 : ℝ) ≤ 1592 * t - 100 * p := by have : ((100 * p : ℕ) : ℝ) ≤ (1592 * t : ℕ) := Nat.cast_le.2 c; push_cast at this; linarith
    rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul, Nat.cast_sub c]; push_cast
    linarith [mul_le_mul_of_nonneg_left h.1 c']

theorem fanAboveHumpSmall_three (p : ℕ) (r : ℕ × ℕ) (s : ℤ) {t : ℕ} (h : t ≤ 2) : (fanAboveHumpSmallThree p r s).getD t 0 = fanAboveHumpSmallHinge p r t * s := by interval_cases t <;> rfl

/-- A size is one of the three entries. -/
theorem fanAboveHumpSmall_size (l i : ℕ) (h : ℤ) : ∃ a b c : ℤ, (∀ v : ℤ × ℤ × ℤ, h * fanAboveHumpSmallSize v l i = a * v.1 + b * v.2.1 + c * v.2.2) ∧ ∀ v : ℝ × ℝ × ℝ, h * fanAboveHumpSmallSize v l i = a * v.1 + b * v.2.1 + c * v.2.2 := by
  unfold fanAboveHumpSmallSize
  split_ifs
  exacts [⟨h, 0, 0, by simp, by simp⟩, ⟨0, h, 0, by simp, by simp⟩, ⟨0, 0, h, by simp, by simp⟩]

/-- **The excess of a tour is a polynomial in `q`**, with whole numbers as coefficients, and it bounds the real excess. -/
theorem fanAboveHumpSmall_cols {l : ℕ} {g : ℕ → ℝ} {r : ℕ → ℕ × ℕ × ℕ × ℕ} {z : ℝ × ℝ × ℝ} : ∀ (L i : ℕ) (P : List ℕ) (R : List (ℕ × ℕ)), P.length = 3 * L + 1 → R.length = 3 * L + 1 → (∀ j, (r j).1 ≤ 2 ∧ (r j).2.1 ≤ 2 ∧ (r j).2.2.1 ≤ 2) →
    FanAboveHumpSmallNear (fun j => g (3 * i + j)) (fun j => fanAboveHumpSmallSize z l (i + j / 3)) R →
    ∃ a b c : ℤ, (∀ v, (fanAboveHumpSmallCols v l i P R).length = L + 1 ∧ fanAboveHumpSmallTotal r (fanAboveHumpSmallCols v l i P R) i = a * v.1 + b * v.2.1 + c * v.2.2) ∧
      20 * (100 * fanAboveHumpSmallDot g (3 * i) P - 1592 * fanAboveHumpSmallTour g r L i) ≤ a * z.1 + b * z.2.1 + c * z.2.2
  | 0, i, P, R, hP, hR, h2, hN => by
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hP
    obtain ⟨ρ, rfl⟩ := List.length_eq_one_iff.1 hR
    obtain ⟨a, b, c, e1, e2⟩ := fanAboveHumpSmall_size l i (fanAboveHumpSmallHinge p ρ (r i).1)
    refine ⟨a, b, c, fun v => ⟨rfl, ?_⟩, ?_⟩
    · rw [← e1]
      exact fanAboveHumpSmall_three p ρ _ (h2 i).1
    · have := fanAboveHumpSmall_hinge p (r i).1 (hN 0 ρ rfl)
      simp only [Nat.add_zero, Nat.zero_div] at this
      rw [← e2]
      simp only [fanAboveHumpSmallDot, fanAboveHumpSmallTour]
      linarith
  | L + 1, i, P, R, hP, hR, h2, hN => by
    match P, R, hP, hR with
    | [], _, hP, _ => simp at hP
    | [_], _, hP, _ => simp at hP
    | [_, _], _, hP, _ => simp at hP
    | _, [], _, hR => simp at hR
    | _, [_], _, hR => simp at hR
    | _, [_, _], _, hR => simp at hR
    | p :: p₀ :: p₁ :: P, ρ :: ρ₀ :: ρ₁ :: R, hP, hR =>
      simp only [List.length_cons] at hP hR
      obtain ⟨a, b, c, e1, e2⟩ := fanAboveHumpSmall_cols (l := l) (g := g) (r := r) (z := z) L (i + 1) P R (by omega) (by omega) h2 fun j ρ' hj => by
        have := hN (j + 3) ρ' (by simpa using hj)
        beta_reduce at this ⊢
        rw [show 3 * i + (j + 3) = 3 * (i + 1) + j by ring, show i + (j + 3) / 3 = i + 1 + j / 3 by omega] at this
        exact this
      obtain ⟨a', b', c', e3, e4⟩ := fanAboveHumpSmall_size l i (fanAboveHumpSmallHinge p ρ (r i).1 + (fanAboveHumpSmallHinge p₀ ρ₀ (r i).2.1 + fanAboveHumpSmallHinge p₁ ρ₁ (r i).2.2.1))
      refine ⟨a + a', b + b', c + c', fun v => ?_, ?_⟩
      · obtain ⟨n1, n2⟩ := e1 v
        have k := e3 v
        obtain ⟨x, X, hx⟩ : ∃ x X, fanAboveHumpSmallCols v l (i + 1) P R = x :: X := List.exists_cons_of_length_pos (by omega)
        refine ⟨by rw [fanAboveHumpSmallCols, List.length_cons, n1], ?_⟩
        rw [fanAboveHumpSmallCols]
        rw [hx] at n2 ⊢
        rw [fanAboveHumpSmallTotal, n2, fanAboveHumpSmallVal]
        dsimp only
        rw [fanAboveHumpSmall_three p ρ _ (h2 i).1, fanAboveHumpSmall_three p₀ ρ₀ _ (h2 i).2.1, fanAboveHumpSmall_three p₁ ρ₁ _ (h2 i).2.2]
        linear_combination k
      · have k := e4 z
        have a0 := fanAboveHumpSmall_hinge p (r i).1 (hN 0 ρ rfl)
        have a1 := fanAboveHumpSmall_hinge p₀ (r i).2.1 (hN 1 ρ₀ rfl)
        have a2 := fanAboveHumpSmall_hinge p₁ (r i).2.2.1 (hN 2 ρ₁ rfl)
        simp only [Nat.add_zero, show 1 / 3 = 0 from rfl] at a0 a1 a2
        simp only [fanAboveHumpSmallDot, fanAboveHumpSmallTour]
        rw [show 3 * i + 1 + 1 + 1 = 3 * (i + 1) by ring, show 3 * i + 1 + 1 = 3 * i + 2 by ring]
        push_cast at k ⊢
        linarith

/-- Three values are enough for all `q` between `A` and `B`. -/
theorem fanAboveHumpSmall_between {A B D x a b c : ℝ} (hA : A ≤ x * D) (hB : x * D ≤ B) (hAB : A < B) (hD : 0 < D) (h1 : a * (A * A) + b * (A * D) + c * (D * D) ≤ 0) (h2 : a * (2 * (A * B)) + b * ((A + B) * D) + c * (2 * (D * D)) ≤ 0)
    (h3 : a * (B * B) + b * (B * D) + c * (D * D) ≤ 0) : a * x ^ 2 + b * x + c ≤ 0 := by
  have u : 0 ≤ x * D - A := by linarith
  have v : 0 ≤ B - x * D := by linarith
  have k : ((B - A) * D) ^ 2 * (a * x ^ 2 + b * x + c) = (B - x * D) ^ 2 * (a * (A * A) + b * (A * D) + c * (D * D)) + (x * D - A) * (B - x * D) * (a * (2 * (A * B)) + b * ((A + B) * D) + c * (2 * (D * D))) + (x * D - A) ^ 2 * (a * (B * B) + b * (B * D) + c * (D * D)) := by ring
  have p1 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (B - x * D)) h1
  have p2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg u v) h2
  have p3 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x * D - A)) h3
  have pos : 0 < ((B - A) * D) ^ 2 := pow_pos (mul_pos (by linarith) hD) 2
  by_contra hn
  have := mul_pos pos (not_le.1 hn)
  linarith

/-- **A leaf that passes the check is good against each tour.** -/
theorem fanAboveHumpSmall_leaf {X : FanAboveHumpSmallData} {W : List ℝ} {R : List (ℕ × ℕ)} {H : List ((Bool × ℕ) × List (Wy × ℤ))} {C : List (List (List ℕ))} {V Z x : ℝ} {r : ℕ → ℕ × ℕ × ℕ × ℕ} (hD : 0 < X.D) (hAB : X.A < X.B) (hA : (X.A : ℝ) ≤ x * X.D) (hB : x * X.D ≤ X.B)
    (hZ : 0 ≤ Z) (hR : R.length = 3 * X.L + 1) (hN : FanAboveHumpSmallNear (fun j => W.getD j 0) (fun j => fanAboveHumpSmallSize (x ^ 2 * Z, x * Z, Z) X.l (j / 3)) R) (hV : FanAboveHumpSmallBelow (3 * X.L + 3) (3 * X.L + 1) W (x ^ 2 * Z / 20) H V)
    (h2 : ∀ j, (r j).1 ≤ 2 ∧ (r j).2.1 ≤ 2 ∧ (r j).2.2.1 ≤ 2) (hr : ∃ y ∈ X.starts, FanAboveHumpSmallRun X.fin r X.tms y 0) (hC : X.leaf R H C = true) : V ≤ 199 / 100 * fanAboveHumpSmallTour (fun j => W.getD j 0) r X.L 0 - ((X.EL + X.ER : ℕ) : ℝ) / 100 * Z := by
  rw [FanAboveHumpSmallData.leaf, Bool.and_eq_true] at hC
  obtain ⟨y, y1, y2⟩ := hr
  have tl : X.tms.length = X.L + 1 := by simp [FanAboveHumpSmallData.tms]
  have len : ∀ K ∈ C, (fanAboveHumpSmallEval (3 * X.L + 3) H K (List.replicate (3 * X.L + 1) 0, 0)).1.length = 3 * X.L + 1 ∧ fanAboveHumpSmallWorth W (x ^ 2 * Z / 20) (List.replicate (3 * X.L + 1) 0, 0) + 8 * V ≤ fanAboveHumpSmallWorth W (x ^ 2 * Z / 20) (fanAboveHumpSmallEval (3 * X.L + 3) H K (List.replicate (3 * X.L + 1) 0, 0)) := fun K hK => by
    have := fanAboveHumpSmall_eval H K (List.replicate (3 * X.L + 1) 0, 0) V (List.all_eq_true.1 hC.1 K hK) (by simpa using hV)
    simpa using this
  have cols : ∀ K ∈ C, ∃ a b c : ℤ, (∀ v, (fanAboveHumpSmallCols v X.l 0 (fanAboveHumpSmallEval (3 * X.L + 3) H K (List.replicate (3 * X.L + 1) 0, 0)).1 R).length = X.L + 1 ∧ fanAboveHumpSmallTotal r (fanAboveHumpSmallCols v X.l 0 (fanAboveHumpSmallEval (3 * X.L + 3) H K (List.replicate (3 * X.L + 1) 0, 0)).1 R) 0 = a * v.1 + b * v.2.1 + c * v.2.2) ∧
      20 * (100 * fanAboveHumpSmallDot (fun j => W.getD j 0) (3 * 0) (fanAboveHumpSmallEval (3 * X.L + 3) H K (List.replicate (3 * X.L + 1) 0, 0)).1 - 1592 * fanAboveHumpSmallTour (fun j => W.getD j 0) r X.L 0) ≤ a * (x ^ 2 * Z) + b * (x * Z) + c * Z := fun K hK =>
    fanAboveHumpSmall_cols (z := (x ^ 2 * Z, x * Z, Z)) X.L 0 _ R (len K hK).1 hR h2 (by simpa only [Nat.mul_zero, Nat.zero_add] using hN)
  obtain ⟨Q, q1, q2⟩ := fanAboveHumpSmall_cover X.tms y 0 _ (List.all_eq_true.1 hC.2 y y1) y2 fun c hc v hv => by
    obtain ⟨K, k1, rfl⟩ := List.mem_map.1 hc
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hv
    obtain ⟨_, _, _, e, -⟩ := cols K k1
    exact ⟨_, by rw [(e v).1, tl], rfl⟩
  obtain ⟨K, k1, rfl⟩ := List.mem_map.1 q1
  obtain ⟨a, b, c, e1, e2⟩ := cols K k1
  have key : ∀ v ∈ X.vs, 100 * (fanAboveHumpSmallEval (3 * X.L + 3) H K (List.replicate (3 * X.L + 1) 0, 0)).2 * v.1 + 160 * ((X.EL + X.ER : ℕ) : ℤ) * v.2.2 + (a * v.1 + b * v.2.1 + c * v.2.2) ≤ 0 := fun v hv => by
    rw [← (e1 v).2]
    exact q2 _ (List.mem_map.2 ⟨v, hv, rfl⟩) _ (by rw [(e1 v).1, tl]) rfl
  have w := (len K k1).2
  generalize fanAboveHumpSmallEval (3 * X.L + 3) H K (List.replicate (3 * X.L + 1) 0, 0) = P at e2 key w
  generalize X.EL + X.ER = E at key ⊢
  have c1 := key _ (show _ ∈ X.vs by simp only [FanAboveHumpSmallData.vs, List.mem_cons]; exact Or.inl rfl)
  have c2 := key _ (show _ ∈ X.vs by simp only [FanAboveHumpSmallData.vs, List.mem_cons]; exact Or.inr (Or.inl rfl))
  have c3 := key _ (show _ ∈ X.vs by simp only [FanAboveHumpSmallData.vs, List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl)))
  dsimp only at c1 c2 c3
  have c1 : ((_ : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.2 c1
  have c2 : ((_ : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.2 c2
  have c3 : ((_ : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.2 c3
  push_cast at c1 c2 c3
  have f := fanAboveHumpSmall_between (A := X.A) (B := X.B) (D := X.D) (x := x) (a := a + 100 * P.2) (b := b) (c := c + 160 * E) hA hB (Nat.cast_lt.2 hAB) (Nat.cast_pos.2 hD) (by linarith) (by linarith) (by linarith)
  have f' := mul_nonpos_of_nonneg_of_nonpos hZ f
  simp only [fanAboveHumpSmallWorth, fanAboveHumpSmall_dot_zero, Nat.mul_zero] at w e2
  push_cast at w
  linarith

/-! ### The price of a tree -/

/-- **What the rule pays** inside the window; `σ` are the sizes of the links, `u` is the unit of the offsets. -/
noncomputable def fanAboveHumpSmallPay (N : ℕ) (σ : ℕ → ℝ) (u : ℝ) (W : List ℝ) : FanAboveHumpSmallTree → Bool × ℕ → ℝ
  | .go A T, p => Bt N W p A + fanAboveHumpSmallPay N σ u W T (En (A.headD []) p)
  | .ask i q T T', p => if W.getD i 0 ≤ (q : ℝ) / 20 * σ i then fanAboveHumpSmallPay N σ u W T p else fanAboveHumpSmallPay N σ u W T' p
  | .pick d A B T T', p => if Bt N W p A ≤ Bt N W p B + d * u then Bt N W p A + fanAboveHumpSmallPay N σ u W T (En (A.headD []) p) else Bt N W p B + fanAboveHumpSmallPay N σ u W T' (En (B.headD []) p)
  | .left T, p => fanAboveHumpSmallPay N σ u W T (!p.1, p.2)
  | .right T, p => fanAboveHumpSmallPay N σ u W T (!p.1, p.2)
  | .stop _, _ => 0

theorem fanAboveHumpSmall_near_ask {g σ : ℕ → ℝ} {R : List (ℕ × ℕ)} (h : FanAboveHumpSmallNear g σ R) (i q : ℕ) :
    (g i ≤ (q : ℝ) / 20 * σ i → FanAboveHumpSmallNear g σ (R.modify i fun r => (r.1, q))) ∧ (¬g i ≤ (q : ℝ) / 20 * σ i → FanAboveHumpSmallNear g σ (R.modify i fun r => (q, r.2))) := by
  constructor <;> intro hq k r hr <;> rw [List.getElem?_modify] at hr <;> obtain ⟨r', h1, rfl⟩ := Option.map_eq_some_iff.1 hr <;> obtain ⟨b, c⟩ := h k r' h1 <;> by_cases hk : i = k
  · subst hk; simp only [ite_true]; exact ⟨b, hq⟩
  · simp only [hk, ite_false]; exact ⟨b, c⟩
  · subst hk; simp only [ite_true]; exact ⟨(not_le.1 hq).le, c⟩
  · simp only [hk, ite_false]; exact ⟨b, c⟩

/-- **A tree that passes the check is good against each tour**, if each leaf is. -/
theorem fanAboveHumpSmall_tree_le {X : FanAboveHumpSmallData} {σ : ℕ → ℝ} {u Y : ℝ} {W : List ℝ}
    (leaf : ∀ R H C V, R.length = 3 * X.L + 1 → FanAboveHumpSmallNear (fun j => W.getD j 0) σ R → FanAboveHumpSmallBelow (3 * X.L + 3) (3 * X.L + 1) W u H V → X.leaf R H C = true → V ≤ Y) :
    ∀ T p R H V, R.length = 3 * X.L + 1 → FanAboveHumpSmallNear (fun j => W.getD j 0) σ R → FanAboveHumpSmallBelow (3 * X.L + 3) (3 * X.L + 1) W u H V → X.check T p R H = true → V + fanAboveHumpSmallPay (3 * X.L + 3) σ u W T p ≤ Y := by
  have low : ∀ {A : List Wy} {p : Bool × ℕ}, (A.all fun r => In (3 * X.L + 3) (3 * X.L + 1) r p) = true → ∀ (v : ℝ) (d : ℤ), v ≤ Bt (3 * X.L + 3) W p A + d * u → ∀ a ∈ A.map (·, d), In (3 * X.L + 3) (3 * X.L + 1) a.1 p = true ∧ v ≤ Co (3 * X.L + 3) W a.1 p + a.2 * u := fun {A p} hA v d hv a ha => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    exact ⟨List.all_eq_true.1 hA r hr, hv.trans (by linarith [fanAboveHumpEvenBoth_best_le (3 * X.L + 3) W p A r hr])⟩
  intro T
  induction T with
  | go A T ih =>
    intro p R H V hl hR hV hC
    simp only [FanAboveHumpSmallData.check, Bool.and_eq_true] at hC
    have := ih _ R ((p, A.map (·, 0)) :: H) (V + Bt (3 * X.L + 3) W p A) hl hR ⟨Bt (3 * X.L + 3) W p A, low hC.1.2 _ 0 (by simp), by rwa [add_sub_cancel_right]⟩ hC.2
    simp only [fanAboveHumpSmallPay]; linarith
  | ask i q T T' ih ih' =>
    intro p R H V hl hR hV hC
    simp only [FanAboveHumpSmallData.check, Bool.and_eq_true] at hC
    simp only [fanAboveHumpSmallPay]
    split_ifs with c
    · exact ih p _ H V (by simpa using hl) ((fanAboveHumpSmall_near_ask hR i q).1 c) hV hC.1
    · exact ih' p _ H V (by simpa using hl) ((fanAboveHumpSmall_near_ask hR i q).2 c) hV hC.2
  | pick d A B T T' ih ih' =>
    intro p R H V hl hR hV hC
    simp only [FanAboveHumpSmallData.check, Bool.and_eq_true] at hC
    obtain ⟨⟨hA, hB⟩, c1, c2⟩ := hC
    simp only [fanAboveHumpSmallPay]
    split_ifs with c
    · have := ih _ R ((p, A.map (·, 0) ++ B.map (·, d)) :: H) (V + Bt (3 * X.L + 3) W p A) hl hR ⟨Bt (3 * X.L + 3) W p A, fun a ha => (List.mem_append.1 ha).elim (low hA.2 _ 0 (by simp) a) (low hB.2 _ d c a), by rwa [add_sub_cancel_right]⟩ c1
      linarith
    · have := ih' _ R ((p, B.map (·, 0) ++ A.map (·, -d)) :: H) (V + Bt (3 * X.L + 3) W p B) hl hR ⟨Bt (3 * X.L + 3) W p B, fun a ha => (List.mem_append.1 ha).elim (low hB.2 _ 0 (by simp) a) (low hA.2 _ (-d) (by push_cast; linarith) a), by rwa [add_sub_cancel_right]⟩ c2
      linarith
  | left T ih =>
    intro p R H V hl hR hV hC
    exact ih _ R H V hl hR hV hC
  | right T ih =>
    intro p R H V hl hR hV hC
    exact ih _ R H V hl hR hV hC
  | stop C =>
    intro p R H V hl hR hV hC
    simp only [fanAboveHumpSmallPay, add_zero]
    exact leaf R H C V hl hR hV hC

/-! ### A tree is an online plan -/

section Plan

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {c : Bool → ℕ → V} {K : ℕ} {a : Bool} {j : ℕ} {q : V}

/-- The nodes that are still to be visited: of the window, on its left, on its right. -/
def FanAboveHumpSmallRest (c : Bool → ℕ → V) (K : ℕ) (a : Bool) (j L : ℕ) (S : List (Bool × ℕ)) (zl zr : Bool) (v : V) : Prop :=
  (∃ p : Bool × ℕ, p.2 ≤ L ∧ p ∉ S ∧ v = fanAboveHumpEvenBothNode c a j p) ∨ (zl = false ∧ ∃ e, ∃ i < j, v = c e i) ∨ (zr = false ∧ ∃ e i, j + L < i ∧ i ≤ K ∧ v = c e i)

local notation "Beh" => fanAboveHumpTwoBehind

/-- **A tree that passes the check is an online plan**, with the round trips over both ends and a last walk of price `post`. -/
theorem fanAboveHumpSmall_tree_plan {X : FanAboveHumpSmallData} {N : ℕ} {W : (Sym2 V → ℝ) → List ℝ} (H : RungsLadder G B K c) (I : FanAboveHumpEvenBothWeights c K a j X.L (X.L + 1) N W) (hL : j + X.L ≤ K) {σ : ℕ → ℝ} {u : ℝ} {post : (Sym2 V → ℝ) → ℝ}
    (hq : ∃ l, LooksWay G B (fanAboveHumpEvenBothNode c a j (X.d, X.T)) q l ∧ ∀ w, walkWeight w l = post w) :
    ∀ T p U zl zr (Kn : (Sym2 V → ℝ) → Prop) (ν : Sym2 V → ℝ), p.2 ≤ X.L → (∀ w, Kn w → ∀ e, (∃ z ∈ U, fanAboveHumpEvenBothNode c a j z ∈ e) → w e = ν e) → X.online T p U zl zr = true →
      FanAboveEndPlan G B Kn (fanAboveHumpEvenBothNode c a j p) q (FanAboveHumpSmallRest c K a j X.L U zl zr) fun w => fanAboveHumpSmallPay N σ u (W w) T p + (if zl then 0 else fanAboveHumpFactorLeft c j w) + (if zr then 0 else Beh K (rungsRung c w) (rungsSide c w) (j + X.L)) + post w := by
  classical
  have hM : j + (X.L + 1) ≤ K + 1 := by omega
  -- what is known after a walk
  have know : ∀ {U : List (Bool × ℕ)} {Kn : (Sym2 V → ℝ) → Prop} {ν μ : Sym2 V → ℝ} {k : List V} {p : Bool × ℕ}, (∀ w, Kn w → ∀ e, (∃ z ∈ U, fanAboveHumpEvenBothNode c a j z ∈ e) → w e = ν e) → fanAboveHumpEvenBothNode c a j p ∈ k →
      ∃ ν' : Sym2 V → ℝ, ∀ w, (Kn w ∧ ∀ e, (∃ x ∈ k, x ∈ e) → w e = μ e) → ∀ e, (∃ z ∈ p :: U, fanAboveHumpEvenBothNode c a j z ∈ e) → w e = ν' e := by
    intro U Kn ν μ k p hν hk
    by_cases h : ∃ w₀, Kn w₀ ∧ ∀ e, (∃ x ∈ k, x ∈ e) → w₀ e = μ e
    · obtain ⟨w₀, a1, a2⟩ := h
      refine ⟨w₀, fun w hw e ⟨z, hz, hze⟩ => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact (hw.2 e ⟨_, hk, hze⟩).trans (a2 e ⟨_, hk, hze⟩).symm
      · exact (hν w hw.1 e ⟨z, hz, hze⟩).trans (hν w₀ a1 e ⟨z, hz, hze⟩).symm
    · exact ⟨ν, fun w hw => absurd ⟨w, hw⟩ h⟩
  -- one more node of the window
  have next : ∀ {U : List (Bool × ℕ)} {zl zr : Bool} {k : List V} {p : Bool × ℕ}, fanAboveHumpEvenBothNode c a j p ∈ k → ∀ v, FanAboveHumpSmallRest c K a j X.L U zl zr v → v ∈ k ∨ FanAboveHumpSmallRest c K a j X.L (p :: U) zl zr v := by
    intro U zl zr k p hk v hv
    rcases hv with ⟨p', h1, h2, rfl⟩ | h | h
    · by_cases hh : p' = p
      · subst hh; exact Or.inl hk
      · exact Or.inr (Or.inl ⟨p', h1, by simp [hh, h2], rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  -- one move inside the window
  have move : ∀ {A : List Wy} {p : Bool × ℕ} {U : List (Bool × ℕ)} {zl zr : Bool} {Kn : (Sym2 V → ℝ) → Prop} {ν : Sym2 V → ℝ} {C : (Sym2 V → ℝ) → ℝ}, p.2 ≤ X.L → (∀ w, Kn w → ∀ e, (∃ z ∈ U, fanAboveHumpEvenBothNode c a j z ∈ e) → w e = ν e) →
      (!A.isEmpty && A.all fun r => fanAboveHumpEvenBothWay X.L (X.L + 1) U r p && En r p == En (A.headD []) p) = true →
      (∀ (Kn' : (Sym2 V → ℝ) → Prop) (ν' : Sym2 V → ℝ), (∀ w, Kn' w → Kn w) → (∀ w, Kn' w → ∀ e, (∃ z ∈ En (A.headD []) p :: U, fanAboveHumpEvenBothNode c a j z ∈ e) → w e = ν' e) → FanAboveEndPlan G B Kn' (fanAboveHumpEvenBothNode c a j (En (A.headD []) p)) q (FanAboveHumpSmallRest c K a j X.L (En (A.headD []) p :: U) zl zr) C) →
      FanAboveEndPlan G B Kn (fanAboveHumpEvenBothNode c a j p) q (FanAboveHumpSmallRest c K a j X.L U zl zr) fun w => Bt N (W w) p A + C w := by
    intro A p U zl zr Kn ν C hp hν hA P
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hA
    have hA1 := List.all_eq_true.1 hA.2
    simp only [Bool.and_eq_true, beq_iff_eq] at hA1
    obtain ⟨r, hr, hb⟩ := fanAboveHumpEvenBoth_best_mem N (W ν) p A hA.1
    obtain ⟨w1, w2⟩ := hA1 r hr
    have cost : ∀ w, Kn w → Bt N (W w) p A = Co N (W w) r p := fun w hw => by
      rw [fanAboveHumpEvenBoth_best_congr N (W w) (W ν) p A fun r' hr' => fanAboveHumpEvenBoth_way_known H I hL hM (hν w hw) r' p (hA1 r' hr').1, hb, fanAboveHumpEvenBoth_way_known H I hL hM (hν w hw) r p w1]
    obtain ⟨k, k1, k2⟩ := fanAboveHumpEvenBoth_way_walk H I hL hM r p (by omega) w1
    rw [w2] at k1
    refine fanAboveEnd_after k1 (fun μ => ?_) (next (fanAboveHumpEvenFar_ends k1).2)
    obtain ⟨ν', hν'⟩ := know (μ := μ) hν (fanAboveHumpEvenFar_ends k1).2
    refine (P _ ν' (fun _ h => h.1) hν').mono (fun _ h => h) (fun _ h => h) fun w hw => ?_
    rw [cost w hw.1, k2]; linarith
  intro T
  induction T with
  | go A T ih =>
    intro p U zl zr Kn ν hp hν hC
    simp only [FanAboveHumpSmallData.online] at hC
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hC
    refine (move hp hν hC.1.1 fun Kn' ν' _ hν' => ih _ _ zl zr Kn' ν' hC.1.2 hν' hC.2).mono (fun _ h => h) (fun _ h => h) fun w _ => ?_
    simp only [fanAboveHumpSmallPay]; linarith
  | ask i q' T T' ih ih' =>
    intro p U zl zr Kn ν hp hν hC
    simp only [FanAboveHumpSmallData.online, Bool.and_eq_true] at hC
    have s := fun w hw => fanAboveHumpEvenBoth_seen H I hL hM (hν w hw) hC.1
    by_cases hi : (W ν).getD i 0 ≤ (q' : ℝ) / 20 * σ i
    · refine (ih p U zl zr Kn ν hp hν hC.2.1).mono (fun _ h => h) (fun _ h => h) fun w hw => ?_
      simp only [fanAboveHumpSmallPay]
      rw [ite_eq_left (show (W w).getD i 0 ≤ _ by rw [s w hw]; exact hi)]
    · refine (ih' p U zl zr Kn ν hp hν hC.2.2).mono (fun _ h => h) (fun _ h => h) fun w hw => ?_
      simp only [fanAboveHumpSmallPay]
      rw [ite_eq_right (show ¬(W w).getD i 0 ≤ _ by rw [s w hw]; exact hi)]
  | pick d A B' T T' ih ih' =>
    intro p U zl zr Kn ν hp hν hC
    simp only [FanAboveHumpSmallData.online] at hC
    obtain ⟨hC1, hC2⟩ := (Bool.and_eq_true _ _).mp hC
    obtain ⟨hC1, hT⟩ := (Bool.and_eq_true _ _).mp hC1
    obtain ⟨hC2, hT'⟩ := (Bool.and_eq_true _ _).mp hC2
    obtain ⟨hA, hA'⟩ := (Bool.and_eq_true _ _).mp hC1
    obtain ⟨hB, hB'⟩ := (Bool.and_eq_true _ _).mp hC2
    have hA' := of_decide_eq_true hA'
    have hB' := of_decide_eq_true hB'
    have same : ∀ {A : List Wy}, (!A.isEmpty && A.all fun r => fanAboveHumpEvenBothWay X.L (X.L + 1) U r p && En r p == En (A.headD []) p) = true → ∀ w, Kn w → Bt N (W w) p A = Bt N (W ν) p A := fun hA w hw => by
      simp only [Bool.and_eq_true] at hA
      have hA1 := List.all_eq_true.1 hA.2
      simp only [Bool.and_eq_true] at hA1
      exact fanAboveHumpEvenBoth_best_congr N (W w) (W ν) p _ fun r' hr' => fanAboveHumpEvenBoth_way_known H I hL hM (hν w hw) r' p (hA1 r' hr').1
    by_cases hi : Bt N (W ν) p A ≤ Bt N (W ν) p B' + d * u
    · refine (move hp hν hA fun Kn' ν' _ hν' => ih _ _ zl zr Kn' ν' hA' hν' hT).mono (fun _ h => h) (fun _ h => h) fun w hw => ?_
      simp only [fanAboveHumpSmallPay]
      rw [ite_eq_left (show Bt N (W w) p A ≤ _ by rw [same hA w hw, same hB w hw]; exact hi)]; linarith
    · refine (move hp hν hB fun Kn' ν' _ hν' => ih' _ _ zl zr Kn' ν' hB' hν' hT').mono (fun _ h => h) (fun _ h => h) fun w hw => ?_
      simp only [fanAboveHumpSmallPay]
      rw [ite_eq_right (show ¬Bt N (W w) p A ≤ _ by rw [same hA w hw, same hB w hw]; exact hi)]; linarith
  | left T ih =>
    intro p U zl zr Kn ν hp hν hC
    simp only [FanAboveHumpSmallData.online, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hC
    obtain ⟨⟨h0, rfl⟩, hT⟩ := hC
    obtain ⟨k, k1, k2, k3⟩ := fanAboveHumpFactor_round_left H (xor p.1 a) (show j ≤ K by omega)
    have e1 : fanAboveHumpEvenBothNode c a j p = c (xor p.1 a) j := by simp only [fanAboveHumpEvenBothNode, h0, Nat.add_zero]
    have e2 : fanAboveHumpEvenBothNode c a j (!p.1, p.2) = c (!(xor p.1 a)) j := by simp [fanAboveHumpEvenBothNode, h0]
    rw [← e1, ← e2] at k1
    refine fanAboveEnd_after k1 (fun μ => ?_) (U₁ := FanAboveHumpSmallRest c K a j X.L ((!p.1, p.2) :: U) true zr) fun v hv => ?_
    · obtain ⟨ν', hν'⟩ := know (μ := μ) hν (fanAboveHumpEvenFar_ends k1).2
      refine (ih (!p.1, p.2) _ _ _ _ ν' hp hν' hT).mono (fun _ h => h) (fun _ h => h) fun w _ => ?_
      simp only [fanAboveHumpSmallPay, Bool.false_eq_true, ite_false, ite_true]
      rw [k2]; linarith
    · rcases next (fanAboveHumpEvenFar_ends k1).2 v hv with h | h | ⟨-, e, i, h1, rfl⟩ | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inl (k3 e i h1.le), Or.inr (Or.inr (Or.inr h))]
  | right T ih =>
    intro p U zl zr Kn ν hp hν hC
    simp only [FanAboveHumpSmallData.online, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hC
    obtain ⟨⟨h0, rfl⟩, hT⟩ := hC
    obtain ⟨k, k1, k2, k3⟩ := fanAboveHumpTwo_round_walk H hL (xor p.1 a)
    have e1 : fanAboveHumpEvenBothNode c a j p = c (xor p.1 a) (j + X.L) := by simp only [fanAboveHumpEvenBothNode, h0]
    have e2 : fanAboveHumpEvenBothNode c a j (!p.1, p.2) = c (!(xor p.1 a)) (j + X.L) := by simp [fanAboveHumpEvenBothNode, h0]
    rw [← e1, ← e2] at k1
    refine fanAboveEnd_after k1 (fun μ => ?_) (U₁ := FanAboveHumpSmallRest c K a j X.L ((!p.1, p.2) :: U) zl true) fun v hv => ?_
    · obtain ⟨ν', hν'⟩ := know (μ := μ) hν (fanAboveHumpEvenFar_ends k1).2
      refine (ih (!p.1, p.2) _ _ _ _ ν' hp hν' hT).mono (fun _ h => h) (fun _ h => h) fun w _ => ?_
      simp only [fanAboveHumpSmallPay, Bool.false_eq_true, ite_false, ite_true]
      rw [k2]; linarith
    · rcases next (fanAboveHumpEvenFar_ends k1).2 v hv with h | h | h | ⟨-, e, i, h1, h2, rfl⟩
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inl (k3 e i h1.le h2)]
  | stop C =>
    intro p U zl zr Kn ν hp hν hC
    simp only [FanAboveHumpSmallData.online, Bool.and_eq_true, beq_iff_eq] at hC
    obtain ⟨⟨rfl, rfl, rfl⟩, hall⟩ := hC
    obtain ⟨l, l1, l2⟩ := hq
    refine fanAboveEnd_fixed l1 (fun v hv => ?_) fun w _ => ?_
    · rcases hv with ⟨p', h1, h2, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd (fanAboveHumpEvenBoth_all hall _ (by omega)) h2
      · simp at h
      · simp at h
    · simp [fanAboveHumpSmallPay, l2]

end Plan

/-! ### Every tour of the ladder is a run of the states -/

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpSmall_step : ∀ (p p' J t t' : Fin 2) (k f g : Fin 3), (p.1 + t.1 + k.1 + f.1) % 2 = 0 → (p'.1 + t'.1 + k.1 + g.1) % 2 = 0 → 0 < f.1 + g.1 → (0 < k.1 ∨ J.1 = 1 ∨ (0 < f.1 ∧ 0 < g.1)) →
    (k.1, f.1, g.1, 4 * (f.1 % 2) + 2 * (g.1 % 2) + if 0 < f.1 ∧ 0 < g.1 ∧ (0 < k.1 ∨ J.1 = 1) then 1 else 0) ∈ fanAboveHumpSmallMoves.getD ((4 * p.1 + 2 * p'.1 + J.1) ^^^ (4 * t.1 + 2 * t'.1)) [] := by decide +kernel
theorem fanAboveHumpSmall_fin_open : ∀ (p p' J t t' : Fin 2) (k : Fin 3), k.1 ∈ fanAboveHumpSmallFin ((p.1 + p'.1 + t.1 + t'.1) % 2) ((4 * p.1 + 2 * p'.1 + J.1) ^^^ (4 * t.1 + 2 * t'.1)) := by decide +kernel
theorem fanAboveHumpSmall_fin_closed : ∀ (p p' J t t' : Fin 2) (k : Fin 3), (p.1 + t.1 + k.1) % 2 = 0 → (p'.1 + t'.1 + k.1) % 2 = 0 → (0 < k.1 ∨ J.1 = 1) → k.1 ∈ fanAboveHumpSmallFin 2 ((4 * p.1 + 2 * p'.1 + J.1) ^^^ (4 * t.1 + 2 * t'.1)) := by decide +kernel

section Tour

variable {K : ℕ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} {b b' : Bool} {x y j : ℕ}

/-- The states of a tour before the columns `j, j + 1, …`, from the state `y₀`. -/
def fanAboveHumpSmallSeq (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (b : Bool) (j y₀ : ℕ) : ℕ → ℕ
  | 0 => y₀
  | i + 1 => 4 * (m b (j + i) % 2) + 2 * (m (!b) (j + i) % 2) + if 0 < m b (j + i) ∧ 0 < m (!b) (j + i) ∧ (0 < n (j + i) ∨ fanAboveHumpSmallSeq m n b j y₀ i % 2 = 1) then 1 else 0
/-- The passages of a tour at column `j + i`. -/
def fanAboveHumpSmallPass (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (b : Bool) (j y₀ i : ℕ) : ℕ × ℕ × ℕ × ℕ := (n (j + i), m b (j + i), m (!b) (j + i), fanAboveHumpSmallSeq m n b j y₀ (i + 1))

local notation "Sq" => fanAboveHumpSmallSeq m n b j

theorem fanAboveHumpSmall_joined {y₀ : ℕ} (h0 : St m n j = true → 0 < n j ∨ y₀ % 2 = 1) : ∀ i, St m n (j + i) = true → 0 < n (j + i) ∨ Sq y₀ i % 2 = 1
  | 0, h => h0 h
  | i + 1, h => by
    have ih := fanAboveHumpSmall_joined h0 i
    rw [show j + (i + 1) = j + i + 1 by ring, fanAboveHumpAll_state_succ m n b, fanAboveHumpAllJoin] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨⟨h1, h2⟩, h3⟩
    · exact Or.inl h
    · right
      rw [fanAboveHumpSmallSeq, ite_eq_left ⟨h1, h2, ih h3⟩]; omega

/-- At the last column everything is joined. -/
theorem fanAboveHumpSmall_whole {s t : Bool × ℕ} (u : FanAboveHumpUse K s t m n) : St m n K = true := by
  by_contra h
  obtain ⟨U, h1, h2, h3, h4⟩ := fanAboveHumpAll_apart m n K (by simpa using h)
  exact h4 ((u.all U ⟨fun a i hi => h1 a i (u.inside.1 a i hi) hi, fun i hi => h2 i (u.inside.2 i hi) hi⟩ false K true K le_rfl le_rfl).1 h3)

/-- Where a node of column `x` is, if its place in the window is column `k`: in an end if `k` is the first or last column (unless the window is the whole ladder, or `o`), otherwise exactly there. -/
def FanAboveHumpSmallData.Pos (X : FanAboveHumpSmallData) (j k x : ℕ) : Prop := if X.cl = false ∧ k = 0 then x ≤ j else if X.cl = false ∧ k = X.L ∧ X.o = false then j + X.L ≤ x else x = j + k

variable {X : FanAboveHumpSmallData}

theorem fanAboveHumpSmall_pos_iff {k i : ℕ} (h : X.Pos j k x) (hi : i ≤ X.L) (hc : X.cl = false → 0 < i ∧ (i = X.L → X.o = true)) : j + i = x ↔ k = i := by
  unfold FanAboveHumpSmallData.Pos at h
  split_ifs at h with h1 h2
  · have := (hc h1.1).1; omega
  · have := hc h2.1
    have : i ≠ X.L := fun e => by rw [h2.2.2] at this; simp [e] at this
    omega
  · omega

theorem fanAboveHumpSmall_pos_low {k : ℕ} (h : X.Pos j k x) (hL : 0 < X.L) : x ≤ j ↔ k = 0 := by
  unfold FanAboveHumpSmallData.Pos at h
  split_ifs at h <;> omega

theorem fanAboveHumpSmall_pos_high {k : ℕ} (h : X.Pos j k x) (hL : 0 < X.L) (hk : k ≤ X.L) : j + X.L ≤ x ↔ k = X.L := by
  unfold FanAboveHumpSmallData.Pos at h
  split_ifs at h <;> omega

/-- The parities at a column of the window. -/
theorem fanAboveHumpSmall_column (hx : X.Pos j X.S x) (hy : X.Pos j X.T y) {i P P' : ℕ} (hi : i ≤ X.L) (hc : X.cl = false → 0 < i ∧ (i = X.L → X.o = true))
    (h1 : (n (j + i) + P + m b (j + i) + (if b = b ∧ j + i = x then 1 else 0) + if b = xor X.d b ∧ j + i = y then 1 else 0) % 2 = 0)
    (h2 : (n (j + i) + P' + m (!b) (j + i) + (if (!b) = b ∧ j + i = x then 1 else 0) + if (!b) = xor X.d b ∧ j + i = y then 1 else 0) % 2 = 0) :
    ∃ t < 2, ∃ t' < 2, X.tm i = 4 * t + 2 * t' ∧ (P % 2 + t + n (j + i) + m b (j + i)) % 2 = 0 ∧ (P' % 2 + t' + n (j + i) + m (!b) (j + i)) % 2 = 0 ∧ (t + t') % 2 = X.num i % 2 := by
  have e1 := fanAboveHumpSmall_pos_iff hx hi hc
  have e2 := fanAboveHumpSmall_pos_iff hy hi hc
  have e0 : ¬(X.cl = false ∧ (i = 0 ∨ i = X.L ∧ X.o = false)) := fun ⟨h, h'⟩ => by
    have := hc h
    rcases h' with h' | h'
    · omega
    · rw [this.2 h'.1] at h'; simp at h'
  refine ⟨_, Nat.mod_lt _ two_pos, if X.T = i ∧ X.d = true then 1 else 0, by split_ifs <;> omega, by rw [FanAboveHumpSmallData.tm, ite_eq_right e0], ?_, ?_, ?_⟩
  · simp only [e1, e2] at h1
    cases hd : X.d <;> simp only [hd] at h1 ⊢ <;> cases b <;> simp at h1 ⊢ <;> omega
  · simp only [e1, e2] at h2
    cases hd : X.d <;> simp only [hd] at h2 ⊢ <;> cases b <;> simp at h2 ⊢ <;> omega
  · unfold FanAboveHumpSmallData.num
    cases hd : X.d <;> simp

/-- **The passages of a tour are a run.** -/
theorem fanAboveHumpSmall_run (u : FanAboveHumpUse K (b, x) (xor X.d b, y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hL : 0 < X.L) (hK : j + X.L ≤ K) (hS : X.S ≤ X.L) (hT : X.T ≤ X.L) (hx : X.Pos j X.S x) (hy : X.Pos j X.T y)
    (hc : X.cl = true → j = 0 ∧ X.L = K) (ho : X.cl = false → 0 < j) : ∃ y₀ ∈ X.starts, FanAboveHumpSmallRun X.fin (fanAboveHumpSmallPass m n b j y₀) X.tms y₀ 0 := by
  -- it is enough to have the right states before each column
  have main : ∀ y₀, (St m n j = true → 0 < n j ∨ y₀ % 2 = 1) → (∃ p < 2, ∃ p' < 2, ∃ J < 2, ∃ t < 2, ∃ t' < 2, y₀ = 4 * p + 2 * p' + J ∧ X.tm 0 = 4 * t + 2 * t' ∧ (p + t + n (j + 0) + m b (j + 0)) % 2 = 0 ∧ (p' + t' + n (j + 0) + m (!b) (j + 0)) % 2 = 0) →
      FanAboveHumpSmallRun X.fin (fanAboveHumpSmallPass m n b j y₀) X.tms y₀ 0 := by
    intro y₀ hJ h0
    have join := fanAboveHumpSmall_joined (m := m) (n := n) (b := b) (j := j) (y₀ := y₀) hJ
    have bits : ∀ i, ∃ J < 2, Sq y₀ (i + 1) = 4 * (m b (j + i) % 2) + 2 * (m (!b) (j + i) % 2) + J := fun i => ⟨_, by split_ifs <;> omega, rfl⟩
    have inv : ∀ i < X.L, ∃ p < 2, ∃ p' < 2, ∃ J < 2, ∃ t < 2, ∃ t' < 2, Sq y₀ i = 4 * p + 2 * p' + J ∧ X.tm i = 4 * t + 2 * t' ∧ (p + t + n (j + i) + m b (j + i)) % 2 = 0 ∧ (p' + t' + n (j + i) + m (!b) (j + i)) % 2 = 0 := by
      intro i hi
      cases i with
      | zero => exact h0
      | succ i =>
        obtain ⟨J, J2, hs⟩ := bits i
        obtain ⟨t, t2, t', t2', e1, e2, e3, -⟩ := fanAboveHumpSmall_column (m := m) (n := n) (b := b) hx hy hi.le (fun _ => ⟨Nat.succ_pos i, fun e => absurd e hi.ne⟩) (fanAboveHumpAll_par u b (j + i)) (fanAboveHumpAll_par u (!b) (j + i))
        exact ⟨_, Nat.mod_lt _ two_pos, _, Nat.mod_lt _ two_pos, J, J2, t, t2, t', t2', hs, e1, e2, e3⟩
    have last : Sq y₀ X.L < 8 ∧ n (j + X.L) ∈ fanAboveHumpSmallFin X.fin (Sq y₀ X.L ^^^ X.tm X.L) := by
      obtain ⟨i, hi⟩ : ∃ i, X.L = i + 1 := ⟨X.L - 1, by omega⟩
      obtain ⟨J, J2, hs⟩ := bits i
      have big := Nat.mod_lt (m b (j + i)) two_pos
      have big' := Nat.mod_lt (m (!b) (j + i)) two_pos
      have n2' := n2 (j + X.L)
      refine ⟨by rw [hi, hs]; omega, ?_⟩
      have parb := fanAboveHumpAll_par u b (j + i)
      have parb' := fanAboveHumpAll_par u (!b) (j + i)
      rw [show j + i + 1 = j + X.L by omega] at parb parb'
      cases hcl : X.cl with
      | true =>
        obtain ⟨rfl, hLK⟩ := hc hcl
        obtain ⟨t, t2, t', t2', e1, e2, e3, -⟩ := fanAboveHumpSmall_column (m := m) (n := n) (b := b) hx hy le_rfl (fun h => by simp [hcl] at h) parb parb'
        have z : ∀ a, m a (0 + X.L) = 0 := fun a => by
          by_contra hz
          have := u.inside.1 a _ hz
          omega
        rw [z, Nat.add_zero] at e2 e3
        have w := join X.L (by rw [Nat.zero_add, hLK]; exact fanAboveHumpSmall_whole u)
        rw [show X.fin = 2 by simp [FanAboveHumpSmallData.fin, hcl], e1]
        rw [hi, hs, ← hi] at w ⊢
        exact fanAboveHumpSmall_fin_closed ⟨_, big⟩ ⟨_, big'⟩ ⟨J, J2⟩ ⟨t, t2⟩ ⟨t', t2'⟩ ⟨_, Nat.lt_succ_of_le n2'⟩ e2 e3 (w.imp id fun h => show J = 1 by omega)
      | false =>
        have gp := fanAboveHumpAll_gap_par u (j + i)
        have k1 := fanAboveHumpSmall_pos_high hx hL hS
        have k2 := fanAboveHumpSmall_pos_high hy hL hT
        have gp' : (m b (j + i) + m (!b) (j + i)) % 2 = X.num X.L % 2 := by
          have e : m false (j + i) + m true (j + i) = m b (j + i) + m (!b) (j + i) := by cases b <;> simp [Nat.add_comm]
          rw [e] at gp
          unfold FanAboveHumpSmallData.num
          by_cases a1 : X.S = X.L <;> by_cases a2 : X.T = X.L <;> simp only [a1, a2, iff_true, iff_false, ite_true, ite_false] at k1 k2 ⊢ <;> split_ifs at gp <;> omega
        cases hoo : X.o with
        | true =>
          obtain ⟨t, t2, t', t2', e1, -, -, e4⟩ := fanAboveHumpSmall_column (m := m) (n := n) (b := b) hx hy le_rfl (fun _ => ⟨hL, fun _ => hoo⟩) parb parb'
          have := fanAboveHumpSmall_fin_open ⟨_, big⟩ ⟨_, big'⟩ ⟨J, J2⟩ ⟨t, t2⟩ ⟨t', t2'⟩ ⟨_, Nat.lt_succ_of_le n2'⟩
          rw [show X.fin = (m b (j + i) % 2 + m (!b) (j + i) % 2 + t + t') % 2 by simp only [FanAboveHumpSmallData.fin, FanAboveHumpSmallData.numR, hcl, hoo]; simp; omega, e1]
          rw [hi, hs, ← hi]
          exact this
        | false =>
          have := fanAboveHumpSmall_fin_open ⟨_, big⟩ ⟨_, big'⟩ ⟨J, J2⟩ 0 0 ⟨_, Nat.lt_succ_of_le n2'⟩
          rw [show X.fin = (m b (j + i) % 2 + m (!b) (j + i) % 2 + 0 + 0) % 2 by simp only [FanAboveHumpSmallData.fin, FanAboveHumpSmallData.numR, hcl, hoo]; simp; omega,
            show X.tm X.L = 4 * 0 + 2 * 0 by simp [FanAboveHumpSmallData.tm, hcl, hoo]]
          rw [hi, hs, ← hi]
          exact this
    have go : ∀ k i, i + k = X.L → FanAboveHumpSmallRun X.fin (fanAboveHumpSmallPass m n b j y₀) ((List.range' i (k + 1)).map X.tm) (Sq y₀ i) i := by
      intro k
      induction k with
      | zero =>
        intro i hi
        obtain rfl : i = X.L := by omega
        simpa [FanAboveHumpSmallRun, fanAboveHumpSmallPass] using last
      | succ k ih =>
        intro i hi
        have ih := ih (i + 1) (by omega)
        obtain ⟨p, p2, p', p2', J, J2, t, t2, t', t2', e1, e2, e3, e4⟩ := inv i (by omega)
        rw [List.range'_succ, List.map_cons]
        rw [List.range'_succ, List.map_cons] at ih ⊢
        have fine := fanAboveHumpAll_fine u (show j + i < K by omega) b
        simp only [fanAboveHumpAllFine, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at fine
        have jn := join i
        have st := fanAboveHumpSmall_step ⟨p, p2⟩ ⟨p', p2'⟩ ⟨J, J2⟩ ⟨t, t2⟩ ⟨t', t2'⟩ ⟨_, Nat.lt_succ_of_le (n2 (j + i))⟩ ⟨_, Nat.lt_succ_of_le (m2 b (j + i))⟩ ⟨_, Nat.lt_succ_of_le (m2 (!b) (j + i))⟩ e3 e4 fine.1
          (fine.2.elim (fun h => (jn h).elim Or.inl fun h => Or.inr (Or.inl (show J = 1 by rw [e1] at h; omega))) fun h => Or.inr (Or.inr h))
        refine ⟨by rw [e1]; omega, ?_, ih⟩
        have odd : Sq y₀ i % 2 = 1 ↔ J = 1 := by rw [e1]; omega
        rw [e2]
        simp only [fanAboveHumpSmallPass, fanAboveHumpSmallSeq, odd]
        rw [e1]
        exact st
    have := go X.L 0 (by omega)
    rwa [← List.range_eq_range'] at this
  cases hcl : X.cl with
  | true =>
    obtain ⟨rfl, hLK⟩ := hc hcl
    refine ⟨0, by simp [FanAboveHumpSmallData.starts, hcl], main 0 (fun h => Or.inl (by simpa [fanAboveHumpAllState] using h)) ?_⟩
    have ev := fun a => Nat.even_iff.1 (u.even (a, 0))
    simp only [fanStatesDeg, ite_true, Prod.mk.injEq] at ev
    obtain ⟨t, t2, t', t2', e1, e2, e3, -⟩ := fanAboveHumpSmall_column (m := m) (n := n) (b := b) (P := 0) (P' := 0) hx hy (Nat.zero_le _) (fun h => by simp [hcl] at h) (by simpa using ev b) (by simpa using ev (!b))
    exact ⟨0, two_pos, 0, two_pos, 0, two_pos, t, t2, t', t2', rfl, e1, e2, e3⟩
  | false =>
    have j0 := ho hcl
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have parb := fanAboveHumpAll_par u b i
    have parb' := fanAboveHumpAll_par u (!b) i
    have gp := fanAboveHumpAll_gap_par u i
    have k1 := fanAboveHumpSmall_pos_low hx hL
    have k2 := fanAboveHumpSmall_pos_low hy hL
    have e : m false i + m true i = m b i + m (!b) i := by cases b <;> simp [Nat.add_comm]
    rw [e] at gp
    obtain ⟨p, hp⟩ : ∃ p, p = (n (i + 1) + m b (i + 1)) % 2 := ⟨_, rfl⟩
    obtain ⟨p', hp'⟩ : ∃ p', p' = (n (i + 1) + m (!b) (i + 1)) % 2 := ⟨_, rfl⟩
    have gp1 := fanAboveHumpAll_gap_par u (i + 1)
    have e' : m false (i + 1) + m true (i + 1) = m b (i + 1) + m (!b) (i + 1) := by cases b <;> simp [Nat.add_comm]
    rw [e'] at gp1
    simp only [k1, k2] at gp1
    have pp : (p + p') % 2 = X.num 0 % 2 := by unfold FanAboveHumpSmallData.num; omega
    refine ⟨4 * p + 2 * p' + 1, ?_, main _ (fun _ => Or.inr (by omega)) ⟨p, by omega, p', by omega, 1, by omega, 0, two_pos, 0, two_pos, rfl, by simp [FanAboveHumpSmallData.tm, hcl], by simp only [Nat.add_zero]; omega, by simp only [Nat.add_zero]; omega⟩⟩
    have a1 : p < 2 := by omega
    have a2 : p' < 2 := by omega
    simp only [FanAboveHumpSmallData.starts, hcl, ← pp]
    interval_cases p <;> interval_cases p' <;> simp

/-- The price of the run is the price of the tour in the window. -/
theorem fanAboveHumpSmall_price {V : Type} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {g : ℕ → ℝ} {L y₀ : ℕ} (h1 : ∀ l ≤ L, g (3 * l) = rungsRung c w (j + l)) (h2 : ∀ l < L, g (3 * l + 1) = rungsSide c w b (j + l)) (h3 : ∀ l < L, g (3 * l + 2) = rungsSide c w (!b) (j + l)) :
    ∀ k i, i + k = L → fanAboveHumpSmallTour g (fanAboveHumpSmallPass m n b j y₀) k i = ∑ t ∈ Finset.Ico (j + i) (j + L), ((m false t : ℝ) * rungsSide c w false t + (m true t : ℝ) * rungsSide c w true t) + ∑ t ∈ Finset.Ico (j + i) (j + L + 1), (n t : ℝ) * rungsRung c w t
  | 0, i, hi => by
    obtain rfl : i = L := by omega
    simp [fanAboveHumpSmallTour, fanAboveHumpSmallPass, h1 i le_rfl]
  | k + 1, i, hi => by
    rw [fanAboveHumpSmallTour, fanAboveHumpSmall_price h1 h2 h3 k (i + 1) (by omega), h1 i (by omega), h2 i (by omega), h3 i (by omega), Finset.sum_eq_sum_Ico_succ_bot (show j + i < j + L by omega), Finset.sum_eq_sum_Ico_succ_bot (show j + i < j + L + 1 by omega), show j + (i + 1) = j + i + 1 by ring]
    simp only [fanAboveHumpSmallPass]
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;> ring

end Tour

/-! ### The two ends -/

section Ends

/-- One gap of an end: the round trip uses both links once, `s` and `t` use a link once more if they are behind the gap; the tour passes it often enough. -/
theorem fanAboveHumpSmall_gap {s₀ s₁ s₂ s₃ z : ℝ} {k k' e e' : ℕ} (hz : 0 ≤ z) (h0 : z ≤ s₀) (h0' : s₀ ≤ 15 / 4 * z) (h1 : z ≤ s₁) (h1' : s₁ ≤ 15 / 4 * z) (h2 : s₂ ≤ 15 / 4 * z) (h3 : s₃ ≤ 15 / 4 * z) (he : e ≤ 1) (he' : e' ≤ 1) (hp : (k + k' + e + e') % 2 = 0) (h : 0 < k + k') :
    s₀ + s₁ + (e * s₂ + e' * s₃) ≤ 199 / 100 * (k * s₀ + k' * s₁) + (FanAboveHumpSmallData.rate (e + e') : ℝ) / 100 * z := by
  have low : ((k + k' : ℕ) : ℝ) * z ≤ k * s₀ + k' * s₁ := by
    push_cast
    linarith [mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α := ℝ) k), mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k')]
  have many : ∀ N : ℕ, N ≤ k + k' → (N : ℝ) * z ≤ k * s₀ + k' * s₁ := fun N hN => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) hz).trans low
  interval_cases e <;> interval_cases e' <;> simp only [FanAboveHumpSmallData.rate] <;> norm_num
  · have := many 2 (by omega); push_cast at this; linarith
  · have := many 1 (by omega); push_cast at this; linarith
  · have := many 1 (by omega); push_cast at this; linarith
  · have := many 2 (by omega); push_cast at this; linarith

/-- All gaps of an end. -/
theorem fanAboveHumpSmall_gaps {I : Finset ℕ} {s₀ s₁ s₂ s₃ z : ℕ → ℝ} {k k' e e' : ℕ → ℕ} {R : ℕ} (h : ∀ t ∈ I, 0 ≤ z t ∧ (z t ≤ s₀ t ∧ s₀ t ≤ 15 / 4 * z t) ∧ (z t ≤ s₁ t ∧ s₁ t ≤ 15 / 4 * z t) ∧ s₂ t ≤ 15 / 4 * z t ∧ s₃ t ≤ 15 / 4 * z t ∧ e t ≤ 1 ∧ e' t ≤ 1 ∧ (k t + k' t + e t + e' t) % 2 = 0 ∧ 0 < k t + k' t ∧ FanAboveHumpSmallData.rate (e t + e' t) ≤ R) :
    ∑ t ∈ I, (s₀ t + s₁ t) + (∑ t ∈ I, (e t : ℝ) * s₂ t + ∑ t ∈ I, (e' t : ℝ) * s₃ t) ≤ 199 / 100 * ∑ t ∈ I, ((k t : ℝ) * s₀ t + (k' t : ℝ) * s₁ t) + (R : ℝ) / 100 * ∑ t ∈ I, z t := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t ht => ?_
  obtain ⟨a0, ⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6, a7, a8, a9, a10, a11⟩ := h t ht
  have := fanAboveHumpSmall_gap a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  have r := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 a11) a0
  linarith

theorem fanAboveHumpSmall_sum_low (f : ℕ → ℝ) (x j : ℕ) : ∑ t ∈ Finset.Ico x j, f t = ∑ t ∈ Finset.Ico 0 j, ((if x ≤ t then 1 else 0 : ℕ) : ℝ) * f t := by
  rw [show Finset.Ico x j = (Finset.Ico 0 j).filter (x ≤ ·) by ext t; simp only [Finset.mem_Ico, Finset.mem_filter]; omega, Finset.sum_filter]
  exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
theorem fanAboveHumpSmall_sum_high (f : ℕ → ℝ) {i x K : ℕ} (hx : x ≤ K) : ∑ t ∈ Finset.Ico i x, f t = ∑ t ∈ Finset.Ico i K, ((if t < x then 1 else 0 : ℕ) : ℝ) * f t := by
  rw [show Finset.Ico i x = (Finset.Ico i K).filter (· < x) by ext t; simp only [Finset.mem_Ico, Finset.mem_filter]; omega, Finset.sum_filter]
  exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp

theorem fanAboveHumpSmall_grow {q R E : ℝ} (hq : 1 < q) (h2 : R * q ≤ E * (q - 1)) : ∀ N : ℕ, (R + 375 ≤ E → R * ∑ i ∈ Finset.range (N + 1), q ^ i + 375 ≤ E * q ^ N) ∧ (375 ≤ E → R * ∑ i ∈ Finset.range N, q ^ (i + 1) + 375 ≤ E * q ^ N)
  | 0 => by simp
  | N + 1 => by
    obtain ⟨a, b⟩ := fanAboveHumpSmall_grow hq h2 N
    have := mul_le_mul_of_nonneg_left h2 (pow_nonneg (show 0 ≤ q by linarith) N)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have a := a h
      rw [Finset.sum_range_succ, pow_succ]; linarith
    · have b := b h
      rw [Finset.sum_range_succ, pow_succ]; linarith

end Ends

/-! ### The window theorem -/

section Window

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {c : Bool → ℕ → V} {M x y j : ℕ} {X : FanAboveHumpSmallData} {q : ℝ}

/-- The weights of the links of a window, as a list. -/
noncomputable def fanAboveHumpSmallWeights (c : Bool → ℕ → V) (K : ℕ) (a : Bool) (j L : ℕ) (w : Sym2 V → ℝ) : List ℝ :=
  (List.range (3 * L + 4)).map fun i => if i = 3 * L + 3 then fanAboveHumpTwoBehind K (rungsRung c w) (rungsSide c w) (j + L) else if i % 3 = 0 then rungsRung c w (j + i / 3) else rungsSide c w (xor (decide (i % 3 = 2)) a) (j + i / 3)

theorem fanAboveHumpSmall_weights (K : ℕ) (a : Bool) (j L : ℕ) : FanAboveHumpEvenBothWeights c K a j L (L + 1) (3 * L + 3) (fanAboveHumpSmallWeights c K a j L) := by
  have get : ∀ (w : Sym2 V → ℝ) i, i < 3 * L + 4 → (fanAboveHumpSmallWeights c K a j L w).getD i 0 = if i = 3 * L + 3 then fanAboveHumpTwoBehind K (rungsRung c w) (rungsSide c w) (j + L) else if i % 3 = 0 then rungsRung c w (j + i / 3) else rungsSide c w (xor (decide (i % 3 = 2)) a) (j + i / 3) := fun w i hi => by
    simp [fanAboveHumpSmallWeights, List.getD_eq_getElem?_getD, hi]
  refine ⟨fun w l hl => ?_, fun w l s hl => ?_, fun _ w => ?_⟩
  · rw [get w _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 3 * l / 3 = l by omega]
  · cases s
    · rw [get w _ (by simp only [fanAboveHumpEvenBothSide]; simp; omega)]
      simp only [fanAboveHumpEvenBothSide, Bool.false_eq_true, ite_false]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), show (3 * l + 1) / 3 = l by omega, show decide ((3 * l + 1) % 3 = 2) = false from decide_eq_false (by omega)]
    · rw [get w _ (by simp only [fanAboveHumpEvenBothSide]; simp; omega)]
      simp only [fanAboveHumpEvenBothSide, ite_true]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), show (3 * l + 2) / 3 = l by omega, show decide ((3 * l + 2) % 3 = 2) = true from decide_eq_true (by omega)]
  · rw [get w _ (by omega), ite_eq_left rfl]

/-- The walk between a node and its place in the window, along its own side. -/
theorem fanAboveHumpSmall_reach (H : RungsLadder G B (2 * M) c) (e : Bool) {k : ℕ} (hx : x ≤ 2 * M) (hj : j + X.L ≤ 2 * M) (hk : k ≤ X.L) (h : X.Pos j k x) :
    ∃ l, LooksWay G B (c e x) (c e (j + k)) l ∧ ∀ w, walkWeight w l = ∑ t ∈ Finset.Ico x j, rungsSide c w e t + ∑ t ∈ Finset.Ico (j + X.L) x, rungsSide c w e t := by
  unfold FanAboveHumpSmallData.Pos at h
  split_ifs at h with h1 h2
  · obtain ⟨l, a1, a2, -⟩ := fanAbove_up H e h (show j ≤ 2 * M by omega)
    refine ⟨l, by rwa [h1.2, Nat.add_zero], fun w => ?_⟩
    rw [a2, Finset.Ico_eq_empty (show ¬j + X.L < x by omega)]; simp
  · obtain ⟨l, a1, a2, -⟩ := fanAbove_up H e h hx
    refine ⟨l.reverse, by rw [h2.2.1]; exact ladders_reverse a1, fun w => ?_⟩
    rw [looks_reverse, a2, Finset.Ico_eq_empty (show ¬x < j by omega)]; simp
  · subst h
    refine ⟨[c e (j + k)], ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node _ hx⟩, fun w => ?_⟩
    rw [Finset.Ico_eq_empty (show ¬j + k < j by omega), Finset.Ico_eq_empty (show ¬j + X.L < j + k by omega)]; simp [walkWeight]

/-- The weights are between the sizes `q ^ min(i, 2 M - i)` and `15/4` times the sizes. -/
def FanAboveHumpSmallOk (G : SimpleGraph V) (B : Finset V) (c : Bool → ℕ → V) (M : ℕ) (q : ℝ) (w : Sym2 V → ℝ) : Prop :=
  (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) ∧ (∀ i ≤ 2 * M, q ^ min i (2 * M - i) ≤ rungsRung c w i ∧ rungsRung c w i ≤ 15 / 4 * q ^ min i (2 * M - i)) ∧
    ∀ a, ∀ i < 2 * M, q ^ min i (2 * M - i) ≤ rungsSide c w a i ∧ rungsSide c w a i ≤ 15 / 4 * q ^ min i (2 * M - i)

/-- **A window**: a tree that passes the check gives a plan with ratio `199/100` for all nodes `s`, `t` with these places, all `q` in its interval, and every length of the ladder. -/
theorem fanAboveHumpSmall_window {T : FanAboveHumpSmallTree} (hg : X.good T = true) (H : RungsLadder G B (2 * M) c) (hM : j + X.l = M) (hj : X.cl = false → 1 ≤ j ∧ 2 ≤ M) (hj' : X.cl = true → j = 0) (hx : X.Pos j X.S x) (hy : X.Pos j X.T y) (hxK : x ≤ 2 * M) (hyK : y ≤ 2 * M)
    (hqA : (X.A : ℝ) ≤ q * X.D) (hqB : q * X.D ≤ X.B) (b : Bool) {Ok : (Sym2 V → ℝ) → Prop} (hOk : ∀ w, Ok w → FanAboveHumpSmallOk G B c M q w) : ∃ W, ModesPlan G Ok B (c b x) (c (xor X.d b) y) (199 / 100) W := by
  classical
  simp only [FanAboveHumpSmallData.good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨hS, hT, hD, hDA, hAB⟩, hE⟩, hC, hO⟩ := hg
  have D0 : (0 : ℝ) < X.D := Nat.cast_pos.2 hD
  have q1 : 1 < q := by
    have : (X.D : ℝ) < X.A := Nat.cast_lt.2 hDA
    by_contra hn
    have := mul_le_mul_of_nonneg_right (not_lt.1 hn) D0.le
    linarith
  have q0 : 0 < q := by linarith
  -- the shape of the window
  have dims : (X.l = 1 ∨ X.l = 2) ∧ 0 < X.L ∧ j + X.L ≤ 2 * M ∧ X.L ≤ X.l + 2 ∧ (X.cl = true → X.L = 2 * M) ∧ (X.cl = false → X.L = X.l + 2) := by
    unfold FanAboveHumpSmallData.ends at hE
    cases hcl : X.cl with
    | true =>
      have := hj' hcl
      simp only [hcl, ite_true, decide_eq_true_eq] at hE
      refine ⟨hE.2.2.2, by omega, by omega, by omega, fun _ => by omega, fun h => by simp at h⟩
    | false =>
      have := hj hcl
      simp only [hcl, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hE
      refine ⟨hE.1.2.imp (·.1) (·.1), by omega, by omega, by omega, fun h => by simp at h, fun _ => hE.1.1⟩
  obtain ⟨l12, L0, hjL, hL2, hLc, hLo⟩ := dims
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = q ^ M / q ^ 2 := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have pM : q ^ 2 * Z = q ^ M := by rw [hZ]; field_simp
  have size : ∀ i ≤ X.L, fanAboveHumpSmallSize (q ^ 2 * Z, q * Z, Z) X.l i = q ^ min (j + i) (2 * M - (j + i)) := fun i hi => by
    unfold fanAboveHumpSmallSize
    have near : ∀ N, N + 1 = M → q * Z = q ^ N := fun N hN => by
      have e : q ^ M = q ^ N * q := by rw [← hN, pow_succ]
      exact mul_right_cancel₀ q0.ne' (by linarith)
    split_ifs with h1 h2
    · rw [pM, show min (j + i) (2 * M - (j + i)) = M by omega]
    · exact near _ (by omega)
    · have := near (min (j + i) (2 * M - (j + i)) + 1) (by omega)
      rw [pow_succ] at this
      exact mul_right_cancel₀ q0.ne' (by linarith)
  have I := fanAboveHumpSmall_weights (c := c) (2 * M) b j X.L
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, σ = fun i => fanAboveHumpSmallSize (q ^ 2 * Z, q * Z, Z) X.l (i / 3) := ⟨_, rfl⟩
  -- the plan
  obtain ⟨l₁, a1, a2⟩ := fanAboveHumpSmall_reach H b hxK hjL hS hx
  obtain ⟨l₂, b1, b2⟩ := fanAboveHumpSmall_reach H (xor X.d b) hyK hjL hT hy
  have start : c b (j + X.S) = fanAboveHumpEvenBothNode c b j (false, X.S) := by simp [fanAboveHumpEvenBothNode]
  rw [start] at a1
  have plan : FanAboveEndPlan G B (fun _ => True) (c b x) (c (xor X.d b) y) (fun v => v ∈ B) fun w => (∑ t ∈ Finset.Ico x j, rungsSide c w b t + ∑ t ∈ Finset.Ico (j + X.L) x, rungsSide c w b t) +
      (fanAboveHumpSmallPay (3 * X.L + 3) σ (q ^ 2 * Z / 20) (fanAboveHumpSmallWeights c (2 * M) b j X.L w) T (false, X.S) + (if X.cl then 0 else fanAboveHumpFactorLeft c j w) + (if X.cl then 0 else fanAboveHumpTwoBehind (2 * M) (rungsRung c w) (rungsSide c w) (j + X.L)) +
        (∑ t ∈ Finset.Ico y j, rungsSide c w (xor X.d b) t + ∑ t ∈ Finset.Ico (j + X.L) y, rungsSide c w (xor X.d b) t)) := by
    refine fanAboveEnd_after a1 (fun ν => ?_) (U₁ := FanAboveHumpSmallRest c (2 * M) b j X.L [(false, X.S)] X.cl X.cl) fun v hv => ?_
    · refine (fanAboveHumpSmall_tree_plan H I hjL (σ := σ) (u := q ^ 2 * Z / 20) ⟨l₂.reverse, ladders_reverse b1, fun w => by rw [looks_reverse, b2]⟩ T (false, X.S) [(false, X.S)] X.cl X.cl _ ν hS (fun w hw e he => ?_) hO).mono (fun _ h => h) (fun _ h => h) fun w _ => ?_
      · obtain ⟨z, hz, hze⟩ := he
        rw [List.mem_singleton.1 hz] at hze
        exact hw.2 e ⟨_, (fanAboveHumpEvenFar_ends a1).2, hze⟩
      · rw [a2]; linarith
    · obtain ⟨e, i, hi, rfl⟩ := (H.mem v).1 hv
      by_cases h1 : i < j
      · cases hcl : X.cl with
        | true => have := hj' hcl; omega
        | false => exact Or.inr (Or.inr (Or.inl ⟨rfl, e, i, h1, rfl⟩))
      by_cases h2 : j + X.L < i
      · cases hcl : X.cl with
        | true => have := hLc hcl; omega
        | false => exact Or.inr (Or.inr (Or.inr ⟨rfl, e, i, h2, hi, rfl⟩))
      have hv : c e i = fanAboveHumpEvenBothNode c b j (xor e b, i - j) := by simp [fanAboveHumpEvenBothNode, show j + (i - j) = i by omega]
      by_cases h3 : (xor e b, i - j) = (false, X.S)
      · rw [hv, h3]; exact Or.inl (fanAboveHumpEvenFar_ends a1).2
      · exact Or.inr (Or.inl ⟨_, show i - j ≤ X.L by omega, by simpa using h3, hv⟩)
  obtain ⟨W, w1, w2⟩ := plan
  refine ⟨W, w1, fun w => (w2 w).1.tour (w2 w).2.1, fun w hw Q hQ => ((w2 w).2.2 trivial).trans ?_⟩
  beta_reduce
  obtain ⟨p0, pr, ps⟩ := hOk w hw
  obtain ⟨m, n, u, n2, m2, hcost⟩ := fanAboveHump_use H hxK hyK hQ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hcost w p0) (by norm_num))
  -- the window
  obtain ⟨y₀, y1, y2⟩ := fanAboveHumpSmall_run u n2 m2 L0 hjL hS hT hx hy (fun h => ⟨hj' h, hLc h⟩) fun h => (hj h).1
  have near : FanAboveHumpSmallNear (fun i => (fanAboveHumpSmallWeights c (2 * M) b j X.L w).getD i 0) σ (List.replicate (3 * X.L + 1) (20, 75)) := fun i r hr => by
    obtain ⟨hi, rfl⟩ : i < 3 * X.L + 1 ∧ r = (20, 75) := by
      rw [List.getElem?_replicate] at hr
      split_ifs at hr with h
      exact ⟨h, (Option.some.inj hr).symm⟩
    rw [hσ]
    beta_reduce
    rw [size (i / 3) (by omega)]
    have k : ∀ v : ℝ, q ^ min (j + i / 3) (2 * M - (j + i / 3)) ≤ v ∧ v ≤ 15 / 4 * q ^ min (j + i / 3) (2 * M - (j + i / 3)) → ((20 : ℕ) : ℝ) / 20 * q ^ min (j + i / 3) (2 * M - (j + i / 3)) ≤ v ∧ v ≤ ((75 : ℕ) : ℝ) / 20 * q ^ min (j + i / 3) (2 * M - (j + i / 3)) := fun v h => by
      push_cast; constructor <;> linarith [h.1, h.2]
    refine k _ ?_
    obtain h | h | h : i = 3 * (i / 3) ∨ i = 3 * (i / 3) + 1 ∨ i = 3 * (i / 3) + 2 := by omega
    · have := I.rung w (i / 3) (by omega)
      rw [← h] at this; rw [this]; exact pr _ (by omega)
    · have := I.side w (i / 3) false (by omega)
      rw [show 3 * (i / 3) + fanAboveHumpEvenBothSide false = i from h.symm] at this; rw [this]; exact ps _ _ (by omega)
    · have := I.side w (i / 3) true (by omega)
      rw [show 3 * (i / 3) + fanAboveHumpEvenBothSide true = i from h.symm] at this; rw [this]; exact ps _ _ (by omega)
  have win := fanAboveHumpSmall_tree_le (X := X) (σ := σ) (u := q ^ 2 * Z / 20) (W := fanAboveHumpSmallWeights c (2 * M) b j X.L w)
    (Y := 199 / 100 * fanAboveHumpSmallTour (fun i => (fanAboveHumpSmallWeights c (2 * M) b j X.L w).getD i 0) (fanAboveHumpSmallPass m n b j y₀) X.L 0 - ((X.EL + X.ER : ℕ) : ℝ) / 100 * Z)
    (fun R H' C V hR hN hV hc => fanAboveHumpSmall_leaf hD hAB hqA hqB Z0 hR (by rw [hσ] at hN; exact hN) hV (fun i => ⟨n2 _, m2 _ _, m2 _ _⟩) ⟨y₀, y1, y2⟩ hc) T (false, X.S) _ [] 0 (by simp) near (le_refl (0 : ℝ)) hC
  rw [fanAboveHumpSmall_price (c := c) (w := w) (L := X.L) (fun l hl => I.rung w l (by omega)) (fun l hl => (I.side w l false hl).trans (by rw [Bool.false_xor])) (fun l hl => (I.side w l true hl).trans (by rw [Bool.true_xor])) X.L 0 (by omega)] at win
  simp only [Nat.add_zero] at win
  -- the parts of the tour
  have rung0 : ∀ i ≤ 2 * M, 0 ≤ (n i : ℝ) * rungsRung c w i := fun i hi => mul_nonneg (Nat.cast_nonneg _) (p0 _ _ (H.rung false hi))
  have rungs : ∑ t ∈ Finset.Ico j (j + X.L + 1), (n t : ℝ) * rungsRung c w t ≤ ∑ i ∈ Finset.range (2 * M + 1), (n i : ℝ) * rungsRung c w i := by
    rw [Finset.range_eq_Ico]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (Nat.zero_le _) (by omega)) fun i hi _ => rung0 i (by have := (Finset.mem_Ico.1 hi).2; omega)
  have sides := Finset.sum_Ico_consecutive (fun t => (m false t : ℝ) * rungsSide c w false t + (m true t : ℝ) * rungsSide c w true t) (Nat.zero_le j) (show j ≤ j + X.L by omega)
  have sides' := Finset.sum_Ico_consecutive (fun t => (m false t : ℝ) * rungsSide c w false t + (m true t : ℝ) * rungsSide c w true t) (Nat.zero_le (j + X.L)) hjL
  unfold fanStatesCost
  rw [Finset.range_eq_Ico, ← sides', ← sides]
  cases hcl : X.cl with
  | true =>
    obtain rfl := hj' hcl
    have e0 := hLc hcl
    have E0 : X.EL = 0 ∧ X.ER = 0 := by
      unfold FanAboveHumpSmallData.ends at hE
      simp only [hcl, ite_true, decide_eq_true_eq] at hE
      exact ⟨hE.1, hE.2.1⟩
    rw [E0.1, E0.2] at win
    simp only [ite_true, Nat.zero_add, e0, Finset.Ico_self, Finset.sum_empty, Finset.Ico_eq_empty (Nat.not_lt_zero x |> fun h => h), Finset.Ico_eq_empty (Nat.not_lt_zero y |> fun h => h), Finset.Ico_eq_empty (not_lt.2 hxK), Finset.Ico_eq_empty (not_lt.2 hyK)] at win rungs ⊢
    push_cast at win
    linarith
  | false =>
    obtain ⟨j1, M2⟩ := hj hcl
    have eL := hLo hcl
    unfold FanAboveHumpSmallData.ends at hE
    simp only [hcl, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hE
    obtain ⟨⟨-, hEL⟩, hER1, hER2⟩ := hE
    have real : ∀ R E : ℕ, R * X.A + E * X.D ≤ E * X.A → (E : ℝ) ≤ (E - R) * q := fun R E h => by
      have h' : ((R * X.A + E * X.D : ℕ) : ℝ) ≤ (E * X.A : ℕ) := Nat.cast_le.2 h
      push_cast at h'
      have hRE : (0 : ℝ) ≤ E - R := by
        have a0 : (0 : ℝ) < X.A := Nat.cast_pos.2 (by omega)
        by_contra hn
        have := mul_neg_of_neg_of_pos (not_le.1 hn) a0
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) E) D0.le
        linarith
      have := mul_le_mul_of_nonneg_left hqA hRE
      refine le_of_mul_le_mul_right ?_ D0
      linarith
    have fine := fun t (ht : t < 2 * M) => fanAboveHumpAll_fine u ht false
    have pos : ∀ t < 2 * M, 0 < m false t + m true t := fun t ht => by
      have := fine t ht
      simp only [fanAboveHumpAllFine, Bool.and_eq_true, decide_eq_true_eq, Bool.not_false] at this
      exact this.1
    have par := fanAboveHumpAll_gap_par u
    have mono : ∀ {k k' : ℕ}, k ≤ k' → k' ≤ 2 → FanAboveHumpSmallData.rate k ≤ FanAboveHumpSmallData.rate k' := fun {k k'} h h' => by
      interval_cases k' <;> interval_cases k <;> decide
    -- the left end
    have left : fanAboveHumpFactorLeft c j w + (∑ t ∈ Finset.Ico x j, rungsSide c w b t + ∑ t ∈ Finset.Ico y j, rungsSide c w (xor X.d b) t) ≤ 199 / 100 * ∑ t ∈ Finset.Ico 0 j, ((m false t : ℝ) * rungsSide c w false t + (m true t : ℝ) * rungsSide c w true t) + (X.EL : ℝ) / 100 * Z := by
      have k1 := fanAboveHumpSmall_pos_low hx L0
      have k2 := fanAboveHumpSmall_pos_low hy L0
      have num2 : X.num 0 ≤ 2 := by unfold FanAboveHumpSmallData.num; split_ifs <;> omega
      have g := fanAboveHumpSmall_gaps (I := Finset.Ico 0 j) (s₀ := rungsSide c w false) (s₁ := rungsSide c w true) (s₂ := rungsSide c w b) (s₃ := rungsSide c w (xor X.d b)) (z := fun t => q ^ t) (k := m false) (k' := m true) (e := fun t => if x ≤ t then 1 else 0) (e' := fun t => if y ≤ t then 1 else 0) (R := FanAboveHumpSmallData.rate (X.num 0)) fun t ht => by
        have ht := (Finset.mem_Ico.1 ht).2
        have s := fun a => ps a t (by omega)
        rw [show min t (2 * M - t) = t by omega] at s
        refine ⟨by positivity, s false, s true, (s b).2, (s _).2, by split_ifs <;> omega, by split_ifs <;> omega, par t, pos t (by omega), mono ?_ num2⟩
        unfold FanAboveHumpSmallData.num
        split_ifs <;> omega
      rw [← fanAboveHumpSmall_sum_low, ← fanAboveHumpSmall_sum_low, Finset.sum_add_distrib] at g
      have r0 := (pr 0 (Nat.zero_le _)).2
      rw [Nat.zero_min, pow_zero] at r0
      obtain ⟨N, rfl⟩ : ∃ N, j = N + 1 := ⟨j - 1, by omega⟩
      have geo : (FanAboveHumpSmallData.rate (X.num 0) : ℝ) * ∑ i ∈ Finset.range (N + 1), q ^ i + 375 ≤ X.EL * Z := by
        rcases hEL with ⟨hl, h1, h2⟩ | ⟨hl, h1, h2⟩
        · have h1' : ((_ : ℕ) : ℝ) ≤ (_ : ℕ) := Nat.cast_le.2 h1
          push_cast at h1'
          have eZ : Z = q ^ N := by
            rw [show M = N + 2 by omega, pow_add] at pM
            exact mul_left_cancel₀ (pow_pos q0 2).ne' (by linarith)
          rw [eZ]
          exact (fanAboveHumpSmall_grow q1 (by linarith [real _ _ h2]) N).1 h1'
        · have h1' : ((_ : ℕ) : ℝ) ≤ (_ : ℕ) := Nat.cast_le.2 h1
          have h2' : ((_ : ℕ) : ℝ) ≤ (_ : ℕ) := Nat.cast_le.2 h2
          push_cast at h1' h2'
          have eA := mul_le_mul_of_nonneg_left hqA (Nat.cast_nonneg (α := ℝ) X.EL)
          have h1'' : (FanAboveHumpSmallData.rate (X.num 0) : ℝ) + 375 ≤ X.EL * q := le_of_mul_le_mul_right (by linarith) D0
          have h2'' : (FanAboveHumpSmallData.rate (X.num 0) : ℝ) + X.EL ≤ X.EL * q := le_of_mul_le_mul_right (by linarith) D0
          have eZ : Z = q * q ^ N := by
            rw [show M = N + 3 by omega, pow_add] at pM
            exact mul_left_cancel₀ (pow_pos q0 2).ne' (by linarith)
          have := (fanAboveHumpSmall_grow (q := q) (R := FanAboveHumpSmallData.rate (X.num 0)) (E := X.EL * q) q1 (by linarith [mul_le_mul_of_nonneg_right h2'' q0.le]) N).1 h1''
          rw [eZ]; linarith
      rw [← Finset.range_eq_Ico] at g ⊢
      unfold fanAboveHumpFactorLeft
      rw [← Finset.range_eq_Ico]
      linarith
    -- the right end
    have right : fanAboveHumpTwoBehind (2 * M) (rungsRung c w) (rungsSide c w) (j + X.L) + (∑ t ∈ Finset.Ico (j + X.L) x, rungsSide c w b t + ∑ t ∈ Finset.Ico (j + X.L) y, rungsSide c w (xor X.d b) t) ≤ 199 / 100 * ∑ t ∈ Finset.Ico (j + X.L) (2 * M), ((m false t : ℝ) * rungsSide c w false t + (m true t : ℝ) * rungsSide c w true t) + (X.ER : ℝ) / 100 * Z := by
      have k1 := fanAboveHumpSmall_pos_high hx L0 hS
      have k2 := fanAboveHumpSmall_pos_high hy L0 hT
      have num2 : X.numR ≤ 2 := by unfold FanAboveHumpSmallData.numR FanAboveHumpSmallData.num; split_ifs <;> omega
      have ex : X.o = true → x ≤ j + X.L ∧ y ≤ j + X.L := fun ho => by
        unfold FanAboveHumpSmallData.Pos at hx hy
        simp only [ho] at hx hy
        simp at hx hy
        constructor
        · split_ifs at hx <;> omega
        · split_ifs at hy <;> omega
      have g := fanAboveHumpSmall_gaps (I := Finset.Ico (j + X.L) (2 * M)) (s₀ := rungsSide c w false) (s₁ := rungsSide c w true) (s₂ := rungsSide c w b) (s₃ := rungsSide c w (xor X.d b)) (z := fun t => q ^ (2 * M - t)) (k := m false) (k' := m true) (e := fun t => if t < x then 1 else 0) (e' := fun t => if t < y then 1 else 0) (R := FanAboveHumpSmallData.rate X.numR) fun t ht => by
        obtain ⟨ht', ht⟩ := Finset.mem_Ico.1 ht
        have s := fun a => ps a t ht
        rw [show min t (2 * M - t) = 2 * M - t by omega] at s
        have pt := par t
        refine ⟨by positivity, s false, s true, (s b).2, (s _).2, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs at pt ⊢ <;> omega, pos t ht, mono ?_ num2⟩
        unfold FanAboveHumpSmallData.numR FanAboveHumpSmallData.num
        cases ho : X.o with
        | true => have := ex ho; simp; omega
        | false => simp only [Bool.false_eq_true, ite_false]; split_ifs <;> omega
      rw [← fanAboveHumpSmall_sum_high _ hxK, ← fanAboveHumpSmall_sum_high _ hyK] at g
      have r0 := (pr (2 * M) le_rfl).2
      rw [Nat.sub_self, Nat.min_zero, pow_zero] at r0
      have sum : ∑ t ∈ Finset.Ico (j + X.L) (2 * M), q ^ (2 * M - t) = ∑ i ∈ Finset.range (M - 2), q ^ (i + 1) := by
        rw [Finset.sum_Ico_eq_sum_range, show 2 * M - (j + X.L) = M - 2 by omega, ← Finset.sum_range_reflect]
        exact Finset.sum_congr rfl fun i hi => by congr 1; have := Finset.mem_range.1 hi; omega
      have eZ : Z = q ^ (M - 2) := by
        rw [show M = M - 2 + 2 by omega, pow_add] at pM
        exact mul_left_cancel₀ (pow_pos q0 2).ne' (by linarith)
      have h1' : ((375 : ℕ) : ℝ) ≤ X.ER := Nat.cast_le.2 hER1
      push_cast at h1'
      have geo := (fanAboveHumpSmall_grow (q := q) (R := FanAboveHumpSmallData.rate X.numR) (E := X.ER) q1 (by linarith [real _ _ hER2]) (M - 2)).2 h1'
      rw [← eZ] at geo
      rw [sum] at g
      unfold fanAboveHumpTwoBehind
      linarith
    simp only [Bool.false_eq_true, ite_false]
    push_cast at win
    linarith

end Window

/-! ### All pairs of nodes -/

section Pairs

/-- There is a tree that passes the check, with these data, for `q` from `lo` to `hi / 5`. -/
def FanAboveHumpSmallHas (l L S T : ℕ) (d cl o : Bool) (lo hi : ℕ) : Prop := ∃ X : FanAboveHumpSmallData, ∃ Tr : FanAboveHumpSmallTree, X.good Tr = true ∧ (X.l = l ∧ X.L = L ∧ X.S = S ∧ X.T = T ∧ X.d = d ∧ X.cl = cl ∧ X.o = o) ∧ X.A ≤ lo * X.D ∧ hi * X.D ≤ 5 * X.B

theorem fanAboveHumpSmall_has {Ls : List (FanAboveHumpSmallData × FanAboveHumpSmallTree)} (h : ∀ X ∈ Ls, X.1.good X.2 = true) {l L S T : ℕ} {d cl o : Bool} {lo hi : ℕ}
    (e : ∃ X ∈ Ls, (X.1.l = l ∧ X.1.L = L ∧ X.1.S = S ∧ X.1.T = T ∧ X.1.d = d ∧ X.1.cl = cl ∧ X.1.o = o) ∧ X.1.A ≤ lo * X.1.D ∧ hi * X.1.D ≤ 5 * X.1.B) : FanAboveHumpSmallHas l L S T d cl o lo hi := by
  obtain ⟨X, hX, e⟩ := e
  exact ⟨X.1, X.2, h X hX, e⟩

/-- `Ls` has a tree for these data. -/
def fanAboveHumpSmallFind (Ls : List (FanAboveHumpSmallData × FanAboveHumpSmallTree)) (l L S T : ℕ) (d cl o : Bool) (lo hi : ℕ) : Bool :=
  Ls.any fun X => decide ((X.1.l = l ∧ X.1.L = L ∧ X.1.S = S ∧ X.1.T = T ∧ X.1.d = d ∧ X.1.cl = cl ∧ X.1.o = o) ∧ X.1.A ≤ lo * X.1.D ∧ hi * X.1.D ≤ 5 * X.1.B)
theorem fanAboveHumpSmall_find {Ls : List (FanAboveHumpSmallData × FanAboveHumpSmallTree)} (h : ∀ X ∈ Ls, X.1.good X.2 = true) {l L S T : ℕ} {d cl o : Bool} {lo hi : ℕ} (e : fanAboveHumpSmallFind Ls l L S T d cl o lo hi = true) : FanAboveHumpSmallHas l L S T d cl o lo hi := by
  obtain ⟨X, h1, h2⟩ := List.any_eq_true.1 e
  exact fanAboveHumpSmall_has h ⟨X, h1, of_decide_eq_true h2⟩

/-- The trees for one column before the middle. -/
theorem fanAboveHumpSmall_good_one : ∀ X ∈ fanAboveHumpSmallOneA ++ (fanAboveHumpSmallOneB ++ fanAboveHumpSmallFour), X.1.good X.2 = true := fun X hX => by
  rcases List.mem_append.1 hX with h | h
  · exact fanAboveHumpSmall_good_oneA X h
  · exact (List.mem_append.1 h).elim (fanAboveHumpSmall_good_oneB X) (fanAboveHumpSmall_good_four X)

theorem fanAboveHumpSmall_find_closed_three : ∀ (S T : Fin 3) (d : Bool), ¬(S = T ∧ d = false) → fanAboveHumpSmallFind fanAboveHumpSmallClosed 1 2 S T d true false 4 185 = true := by decide +kernel
theorem fanAboveHumpSmall_find_closed_five : ∀ (S T : Fin 5) (d : Bool), ((S.1 ≤ 1 ∧ 3 ≤ T.1) ∨ (S.1 = 4 ∧ T.1 ≤ 2)) → fanAboveHumpSmallFind fanAboveHumpSmallClosed 2 4 S T d true false 4 185 = true := by decide +kernel
theorem fanAboveHumpSmall_find_one : ∀ (S T : Fin 4) (d : Bool), ¬(S.1 = 0 ∧ 2 ≤ T.1) → ¬(S.1 = 3 ∧ T.1 ≤ 1) → ¬((S.1 = 1 ∨ S.1 = 2) ∧ S = T ∧ d = false) →
    fanAboveHumpSmallFind (fanAboveHumpSmallOneA ++ (fanAboveHumpSmallOneB ++ fanAboveHumpSmallFour)) 1 3 S T d false false 6 185 = true ∧ fanAboveHumpSmallFind (fanAboveHumpSmallOneA ++ (fanAboveHumpSmallOneB ++ fanAboveHumpSmallFour)) 1 3 S T d false false 4 21 = true := by decide +kernel
theorem fanAboveHumpSmall_find_two : ∀ (T : Fin 3) (d : Bool), fanAboveHumpSmallFind fanAboveHumpSmallTwo 2 4 4 T d false false 4 185 = true := by decide +kernel
theorem fanAboveHumpSmall_find_three : ∀ (S : Fin 2) (T : Fin 5) (d : Bool), 3 ≤ T.1 → fanAboveHumpSmallFind fanAboveHumpSmallThreeA 2 4 S T d false false 6 40 = true ∧ fanAboveHumpSmallFind fanAboveHumpSmallThreeB 2 4 S T d false false 8 70 = true ∧ fanAboveHumpSmallFind fanAboveHumpSmallThreeC 2 4 S T d false false 14 185 = true := by decide +kernel
theorem fanAboveHumpSmall_find_four : ∀ (S : Fin 2) (d : Bool), fanAboveHumpSmallFind fanAboveHumpSmallFour 2 4 S 3 d false false 4 21 = true ∧ fanAboveHumpSmallFind fanAboveHumpSmallFour 2 4 1 4 d false true 4 21 = true := by decide +kernel

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {c : Bool → ℕ → V} {M x y : ℕ} {q : ℝ}

theorem fanAboveHumpSmall_apply {l L S T lo hi j : ℕ} {b b' cl o : Bool} (h : FanAboveHumpSmallHas l L S T (xor b' b) cl o lo hi) (H : RungsLadder G B (2 * M) c) (hM : j + l = M) (hj : cl = false → 1 ≤ j ∧ 2 ≤ M) (hj' : cl = true → j = 0) (hx : x ≤ 2 * M) (hy : y ≤ 2 * M)
    (px : if cl = false ∧ S = 0 then x ≤ j else if cl = false ∧ S = L ∧ o = false then j + L ≤ x else x = j + S) (py : if cl = false ∧ T = 0 then y ≤ j else if cl = false ∧ T = L ∧ o = false then j + L ≤ y else y = j + T)
    (h1 : (lo : ℝ) ≤ q) (h2 : q ≤ hi / 5) {Ok : (Sym2 V → ℝ) → Prop} (hOk : ∀ w, Ok w → FanAboveHumpSmallOk G B c M q w) : ∃ W, ModesPlan G Ok B (c b x) (c b' y) (199 / 100) W := by
  obtain ⟨X, Tr, g, ⟨rfl, rfl, rfl, rfl, e, rfl, rfl⟩, hA, hB⟩ := h
  have hA : ((_ : ℕ) : ℝ) ≤ (_ : ℕ) := Nat.cast_le.2 hA
  have hB : ((_ : ℕ) : ℝ) ≤ (_ : ℕ) := Nat.cast_le.2 hB
  push_cast at hA hB
  have D0 : (0 : ℝ) ≤ X.D := Nat.cast_nonneg _
  have a := mul_le_mul_of_nonneg_right h1 D0
  have a' := mul_le_mul_of_nonneg_right h2 D0
  have := fanAboveHumpSmall_window g H hM hj hj' px py hx hy (by linarith) (by linarith) b hOk
  rwa [e, show xor (xor b' b) b = b' by cases b <;> cases b' <;> rfl] at this

theorem fanAboveHumpSmall_diff {b b' : Bool} (hne : (b, x) ≠ (b', y)) (h : x = y) : xor b' b = true := by
  subst h
  cases b <;> cases b' <;> simp at hne ⊢

/-- Pairs that a window with one column before the middle, or the whole ladder with three columns, can treat: not from the left of the middle to beyond column `M`, and not from beyond column `M + 1` to column `M` or before. -/
theorem fanAboveHumpSmall_near (H : RungsLadder G B (2 * M) c) (hM : 1 ≤ M) (hx : x ≤ 2 * M) (hy : y ≤ 2 * M) {b b' : Bool} (hne : (b, x) ≠ (b', y)) (h1 : ¬(x < M ∧ M < y) ∨ M = 1) (h2 : ¬(M + 1 < x ∧ y ≤ M) ∨ M = 1) (hq : (6 ≤ q ∧ q ≤ 37) ∨ (4 ≤ q ∧ q ≤ 21 / 5)) {Ok : (Sym2 V → ℝ) → Prop} (hOk : ∀ w, Ok w → FanAboveHumpSmallOk G B c M q w) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) (199 / 100) W := by
  by_cases M1 : M = 1
  · subst M1
    have find := fanAboveHumpSmall_find_closed_three ⟨x, by omega⟩ ⟨y, by omega⟩ (xor b' b) fun ⟨e, h⟩ => by
      rw [fanAboveHumpSmall_diff hne (by simpa using e)] at h; simp at h
    exact fanAboveHumpSmall_apply (j := 0) (fanAboveHumpSmall_find fanAboveHumpSmall_good_closed find) H rfl (by simp) (fun _ => rfl) hx hy (by simp) (by simp) (by rcases hq with hq | hq <;> push_cast <;> linarith) (by rcases hq with hq | hq <;> push_cast <;> linarith) hOk
  · have h1 := h1.resolve_right M1
    have h2 := h2.resolve_right M1
    obtain ⟨S, hS⟩ : ∃ S, S = min (x - (M - 1)) 3 := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T, T = min (y - (M - 1)) 3 := ⟨_, rfl⟩
    have find := fanAboveHumpSmall_find_one ⟨S, by omega⟩ ⟨T, by omega⟩ (xor b' b) (fun h => by have : S = 0 ∧ 2 ≤ T := h; omega) (fun h => by have : S = 3 ∧ T ≤ 1 := h; omega) fun ⟨h, e, h'⟩ => by
      have h : S = 1 ∨ S = 2 := h
      have e : S = T := by simpa using e
      rw [fanAboveHumpSmall_diff hne (by omega)] at h'; simp at h'
    have px : if false = false ∧ S = 0 then x ≤ M - 1 else if false = false ∧ S = 3 ∧ false = false then M - 1 + 3 ≤ x else x = M - 1 + S := by simp only [true_and, and_true]; split_ifs <;> omega
    have py : if false = false ∧ T = 0 then y ≤ M - 1 else if false = false ∧ T = 3 ∧ false = false then M - 1 + 3 ≤ y else y = M - 1 + T := by simp only [true_and, and_true]; split_ifs <;> omega
    rcases hq with hq | hq
    · exact fanAboveHumpSmall_apply (j := M - 1) (fanAboveHumpSmall_find fanAboveHumpSmall_good_one find.1) H (by omega) (fun _ => by omega) (by simp) hx hy px py (by push_cast; linarith) (by push_cast; linarith) hOk
    · exact fanAboveHumpSmall_apply (j := M - 1) (fanAboveHumpSmall_find fanAboveHumpSmall_good_one find.2) H (by omega) (fun _ => by omega) (by simp) hx hy px py (by push_cast; linarith) (by push_cast; linarith) hOk

/-- The pairs on both sides of the middle that work for all `q` in `[4, 37]`: `s` beyond column `M + 1` and `t` in column `M` or before, and all of them if the ladder has five columns. -/
theorem fanAboveHumpSmall_across (H : RungsLadder G B (2 * M) c) (hM : 2 ≤ M) (hx : x ≤ 2 * M) (hy : y ≤ 2 * M) {b b' : Bool} (h : (M + 1 < x ∧ y ≤ M) ∨ (M = 2 ∧ x < M ∧ M < y)) (hq : 4 ≤ q ∧ q ≤ 37) {Ok : (Sym2 V → ℝ) → Prop} (hOk : ∀ w, Ok w → FanAboveHumpSmallOk G B c M q w) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) (199 / 100) W := by
  by_cases M2 : M = 2
  · subst M2
    exact fanAboveHumpSmall_apply (j := 0) (fanAboveHumpSmall_find fanAboveHumpSmall_good_closed (fanAboveHumpSmall_find_closed_five ⟨x, by omega⟩ ⟨y, by omega⟩ (xor b' b) (show (x ≤ 1 ∧ 3 ≤ y) ∨ (x = 4 ∧ y ≤ 2) by omega))) H rfl (by simp) (fun _ => rfl) hx hy (by simp) (by simp) (by push_cast; linarith) (by push_cast; linarith) hOk
  · obtain ⟨T, hT⟩ : ∃ T, T = y - (M - 2) := ⟨_, rfl⟩
    exact fanAboveHumpSmall_apply (j := M - 2) (fanAboveHumpSmall_find fanAboveHumpSmall_good_two (fanAboveHumpSmall_find_two ⟨T, by omega⟩ (xor b' b))) H (by omega) (fun _ => by omega) (by simp) hx hy (by simp; omega) (by simp only [true_and, and_true]; split_ifs <;> omega) (by push_cast; linarith) (by push_cast; linarith) hOk

/-- **All pairs, `6 ≤ q ≤ 37`.** -/
theorem fanAboveHumpSmall_middle (H : RungsLadder G B (2 * M) c) (hM : 1 ≤ M) (hx : x ≤ 2 * M) (hy : y ≤ 2 * M) {b b' : Bool} (hne : (b, x) ≠ (b', y)) (h1 : 6 ≤ q) (h2 : q ≤ 37) {Ok : (Sym2 V → ℝ) → Prop} (hOk : ∀ w, Ok w → FanAboveHumpSmallOk G B c M q w) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) (199 / 100) W := by
  by_cases M1 : M = 1
  · exact fanAboveHumpSmall_near H hM hx hy hne (Or.inr M1) (Or.inr M1) (Or.inl ⟨h1, h2⟩) hOk
  by_cases k1 : M + 1 < x ∧ y ≤ M
  · exact fanAboveHumpSmall_across H (by omega) hx hy (Or.inl k1) ⟨by linarith, h2⟩ hOk
  by_cases k2 : x < M ∧ M < y
  · by_cases M2 : M = 2
    · exact fanAboveHumpSmall_across H (by omega) hx hy (Or.inr ⟨M2, k2⟩) ⟨by linarith, h2⟩ hOk
    obtain ⟨S, hS⟩ : ∃ S, S = x - (M - 2) := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T, T = min (y - (M - 2)) 4 := ⟨_, rfl⟩
    have find := fanAboveHumpSmall_find_three ⟨S, by omega⟩ ⟨T, by omega⟩ (xor b' b) (show 3 ≤ T by omega)
    have px : if false = false ∧ S = 0 then x ≤ M - 2 else if false = false ∧ S = 4 ∧ false = false then M - 2 + 4 ≤ x else x = M - 2 + S := by simp only [true_and, and_true]; split_ifs <;> omega
    have py : if false = false ∧ T = 0 then y ≤ M - 2 else if false = false ∧ T = 4 ∧ false = false then M - 2 + 4 ≤ y else y = M - 2 + T := by simp only [true_and, and_true]; split_ifs <;> omega
    rcases le_total q 8 with h | h
    · exact fanAboveHumpSmall_apply (j := M - 2) (fanAboveHumpSmall_find fanAboveHumpSmall_good_threeA find.1) H (by omega) (fun _ => by omega) (by simp) hx hy px py (by push_cast; linarith) (by push_cast; linarith) hOk
    rcases le_total q 14 with h' | h'
    · exact fanAboveHumpSmall_apply (j := M - 2) (fanAboveHumpSmall_find fanAboveHumpSmall_good_threeB find.2.1) H (by omega) (fun _ => by omega) (by simp) hx hy px py (by push_cast; linarith) (by push_cast; linarith) hOk
    · exact fanAboveHumpSmall_apply (j := M - 2) (fanAboveHumpSmall_find fanAboveHumpSmall_good_threeC find.2.2) H (by omega) (fun _ => by omega) (by simp) hx hy px py (by push_cast; linarith) (by push_cast; linarith) hOk
  · exact fanAboveHumpSmall_near H hM hx hy hne (Or.inl k2) (Or.inl k1) (Or.inl ⟨h1, h2⟩) hOk

/-- **`4 ≤ q ≤ 21/5`**: all pairs but those with `s` well to the left and `t` well to the right of the middle. -/
theorem fanAboveHumpSmall_middle_four (H : RungsLadder G B (2 * M) c) (hM : 1 ≤ M) (hx : x ≤ 2 * M) (hy : y ≤ 2 * M) {b b' : Bool} (hne : (b, x) ≠ (b', y)) (h1 : 4 ≤ q) (h2 : q ≤ 21 / 5) (hr : M ≤ 2 ∨ ¬((x + 2 ≤ M ∧ M + 2 ≤ y) ∨ (x + 1 = M ∧ M + 3 ≤ y))) {Ok : (Sym2 V → ℝ) → Prop} (hOk : ∀ w, Ok w → FanAboveHumpSmallOk G B c M q w) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) (199 / 100) W := by
  by_cases M1 : M = 1
  · exact fanAboveHumpSmall_near H hM hx hy hne (Or.inr M1) (Or.inr M1) (Or.inr ⟨h1, h2⟩) hOk
  by_cases k1 : M + 1 < x ∧ y ≤ M
  · exact fanAboveHumpSmall_across H (by omega) hx hy (Or.inl k1) ⟨h1, by linarith⟩ hOk
  by_cases k2 : x < M ∧ M < y
  · by_cases M2 : M = 2
    · exact fanAboveHumpSmall_across H (by omega) hx hy (Or.inr ⟨M2, k2⟩) ⟨h1, by linarith⟩ hOk
    obtain ⟨S, hS⟩ : ∃ S, S = x - (M - 2) := ⟨_, rfl⟩
    have find := fanAboveHumpSmall_find_four ⟨S, by omega⟩ (xor b' b)
    by_cases hy3 : y = M + 1
    · exact fanAboveHumpSmall_apply (j := M - 2) (fanAboveHumpSmall_find fanAboveHumpSmall_good_four find.1) H (by omega) (fun _ => by omega) (by simp) hx hy (by simp only [true_and, and_true]; split_ifs <;> omega) (by simp; omega) (by push_cast; linarith) (by push_cast; linarith) hOk
    · exact fanAboveHumpSmall_apply (j := M - 2) (fanAboveHumpSmall_find fanAboveHumpSmall_good_four find.2) H (by omega) (fun _ => by omega) (by simp) hx hy (by simp; omega) (by simp; omega) (by push_cast; linarith) (by push_cast; linarith) hOk
  · exact fanAboveHumpSmall_near H hM hx hy hne (Or.inl k2) (Or.inl k1) (Or.inr ⟨h1, h2⟩) hOk

end Pairs

/-! ### Instances -/

/-- From a plan for all weights between the sizes and `15/4` times the sizes to instances. -/
theorem fanAboveHumpSmall_instance {M : ℕ} {q θ β : ℝ} (hq : 0 < q) (hβ : 1 ≤ β) (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ 2 * M) (hy : y ≤ 2 * M) (hne : (b, x) ≠ (b', y))
    (plan : ∀ {V : Type} {G : SimpleGraph V} {B : Finset V} {c : Bool → ℕ → V}, RungsLadder G B (2 * M) c → ∀ {Ok : (Sym2 V → ℝ) → Prop}, (∀ w, Ok w → FanAboveHumpSmallOk G B c M q w) → ∃ W, ModesPlan G Ok B (c b x) (c b' y) β W) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (2 * M) c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ 2 * M, rungsRung c I.lo i = q ^ min i (2 * M - i)) ∧ (∀ a, ∀ j < 2 * M, rungsSide c I.lo a j = q ^ min j (2 * M - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I β W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule β) J ∧ ratio (fanAboveLastRule β) J ≤ β := by
  have pos : ∀ i, 0 < q ^ min i (2 * M - i) := fun i => pow_pos hq _
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2⟩ := fanAboveHumpLook_instance (n := 2 * M) (r := fun i => q ^ min i (2 * M - i)) (α := fun i => q ^ min i (2 * M - i)) (β := fun i => q ^ min i (2 * M - i)) pos pos pos h1 hx hy hne
  have side : ∀ a, ∀ j < 2 * M, rungsSide c I.lo a j = q ^ min j (2 * M - j) := fun a j hj => by
    cases a
    exacts [e3 j hj, e2 j hj]
  have link : ∀ w : Sym2 (Fin I.n) → ℝ, (∀ E ∈ I.G.edgeSet, I.lo E ≤ w E ∧ w E ≤ I.hi E) → ∀ E ∈ I.G.edgeSet, ∀ z, I.lo E = z → 0 < z → z ≤ w E ∧ w E ≤ 15 / 4 * z := fun w hw E hE z hz z0 => by
    have k := hw E hE
    rw [hhi, hz] at k
    exact ⟨k.1, k.2.trans (mul_le_mul_of_nonneg_right h2 z0.le)⟩
  obtain ⟨W, hW⟩ := plan H (Ok := fun w => ∀ E ∈ I.G.edgeSet, I.lo E ≤ w E ∧ w E ≤ I.hi E) fun w hw =>
    ⟨fun u v huv => (I.lo_pos _ huv.1).le.trans (hw _ huv.1).1, fun i hi => link w hw _ (H.rung false hi).1 _ (e1 i hi) (pos i), fun a i hi => link w hw _ (H.side a hi).1 _ (side a i hi) (pos i)⟩
  rw [← g1, ← g2] at hW
  have gl : ModesGlobal I β W := opposite_global le_rfl hW fun w hw => hw
  refine ⟨I, c, H, hv, hhi, e1, side, g1, g2, ⟨W, gl⟩, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by linarith) ⟨_, gl⟩

/-- **Every real `q ≥ 6` with one constant**: rungs and side links `q ^ min(j, n - j)`, every even `n ≥ 2`, any two different nodes, `1 ≤ ϑ ≤ 15/4`: ratio at most `199/100`. -/
theorem fanAboveHumpSmall_all_pairs {n : ℕ} (hn : 2 ≤ n) (even : n % 2 = 0) {q θ : ℝ} (hq : 6 ≤ q) (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = q ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = q ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (199 / 100) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (199 / 100)) J ∧ ratio (fanAboveLastRule (199 / 100)) J ≤ 199 / 100 := by
  rcases le_total q 37 with h | h
  · obtain ⟨M, rfl⟩ : ∃ M, n = 2 * M := ⟨n / 2, by omega⟩
    exact fanAboveHumpSmall_instance (by linarith) (by norm_num) h1 h2 b b' hx hy hne fun H _ hOk => fanAboveHumpSmall_middle H (by omega) hx hy hne hq h hOk
  · exact fanAboveHumpFactor_ratio hn even (by linarith) h1 (by linarith) b b' hx hy hne

/-- The same as `min ϑ 2 - 1/100`, for `2 < ϑ < 941/251`, where row E2 is open. -/
theorem fanAboveHumpSmall_all_pairs_below {n : ℕ} (hn : 2 ≤ n) (even : n % 2 = 0) {q θ : ℝ} (hq : 6 ≤ q) (h1 : 2 < θ) (h2 : θ < 941 / 251) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = q ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = q ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (199 / 100)) J ∧ ratio (fanAboveLastRule (199 / 100)) J ≤ min θ 2 - 1 / 100 := by
  obtain ⟨I, c, H, hv, h0, e1, e2, g1, g2, -, k⟩ := fanAboveHumpSmall_all_pairs hn even hq (by linarith) (by linarith) b b' hx hy hne
  refine ⟨I, c, H, hv, h0, e1, e2, g1, g2, fun J hJ => ⟨(k J hJ).1, (k J hJ).2.trans ?_⟩⟩
  rw [min_eq_right h1.le]; norm_num

/-- **`4 ≤ q ≤ 21/5`, all pairs but one kind**: every even `n ≥ 2`, any two different nodes, `1 ≤ ϑ ≤ 15/4`; for `n ≥ 6` the pairs with `s` in a column `≤ n/2 - 2` and `t` in a column `≥ n/2 + 2`, or `s` in column `n/2 - 1` and `t` in a column `≥ n/2 + 3`, are left out. -/
theorem fanAboveHumpSmall_near_four {n : ℕ} (hn : 2 ≤ n) (even : n % 2 = 0) {q θ : ℝ} (hq : 4 ≤ q) (hq' : q ≤ 21 / 5) (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y))
    (hr : n ≤ 4 ∨ ¬((x + 2 ≤ n / 2 ∧ n / 2 + 2 ≤ y) ∨ (x + 1 = n / 2 ∧ n / 2 + 3 ≤ y))) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = q ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = q ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (199 / 100) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (199 / 100)) J ∧ ratio (fanAboveLastRule (199 / 100)) J ≤ 199 / 100 := by
  obtain ⟨M, rfl⟩ : ∃ M, n = 2 * M := ⟨n / 2, by omega⟩
  exact fanAboveHumpSmall_instance (by linarith) (by norm_num) h1 h2 b b' hx hy hne fun H _ hOk => fanAboveHumpSmall_middle_four H (by omega) hx hy hne hq hq' (by omega) hOk

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpSmall
