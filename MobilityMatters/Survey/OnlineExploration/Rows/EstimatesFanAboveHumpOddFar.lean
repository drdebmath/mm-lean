module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpEvenFar
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ min(j, n - j)`, odd `n ≥ 5`, both ends away from the middle columns: ratio `39/20` for all `ϑ ≤ 15/4` if `s` is in the right half, and for most pairs with `t` in column `(n + 3)/2`

Hub task #8056 (continues `EstimatesFanAboveHumpEvenFar`, #8035), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task is proved in part**: one constant below `2` for all odd `n ≥ 5` and all pairs except `FanAboveHumpOddFarLeft`, which stays open.
**Item (2)** (`n = 5`) is proved except for `t` in column `5` with `s` in column `0` or `1`.  **Item (3)** (another rule in place of `fanAboveLastRule`, or a family that forces `2`) is not touched: no failure of the rule was found.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  The size of column `i` and of gap `i` is `2 ^ min(i, n - i)`.  All lower ends are equal to the sizes, upper ends are `ϑ` times the lower ends, `1 ≤ ϑ ≤ 15/4`.  The middle columns are `(n - 1)/2` and `(n + 1)/2`.

* `fanAboveHumpOddFar_start`: `n ≥ 5` odd, any sides, ratio at most `39/20` in these cases (`FanAboveHumpOddFarDone`):
  * `s` in a column `≥ (n + 3)/2` and `t` in a column `≤ (n - 3)/2`;
  * `t` in column `(n + 3)/2` and `s` in a column `≤ (n - 3)/2`, except `s` in column `(n - 5)/2 ≥ 1` on the other side than `t`.
* `fanAboveHumpOddFar_rest`: the pairs still open (`FanAboveHumpOddFarLeft`) are among those open before (`FanAboveHumpOddFarOld`), and each pair that was open before and is not open now is settled by the first result.
* `fanAboveHumpOddFar_halves`: with `fanAboveHumpCross_odd` (one end in a middle column), all pairs in different halves outside `FanAboveHumpOddFarLeft`.
* `fanAboveHumpOddFar_halves_below`: for `2 < ϑ < 941/251` this bound is `min(ϑ, 2) - 1/20`.

## The rules

Write `n = 2 M + 1` and read the ladder so that `s` is to the left of `t` (from its other end if `s` is in the right half; then gap `j` has the size of column `j + 1`).  The robot goes column by column.  At a column it stands on a side `a`; the other node is not visited yet (`free`), or it is (`shut`).  In the column of `s` (`arrive`) the *left loop* around column `0` takes the place of the rung.  The moves (`FanAboveHumpOddFarRule`), with their passages of the rung, the side link on the side `a` and the one on the other side:
* `ways`: cross the rung, then leave on the other side `(1, 0, 1)`, or go back and leave on the side `a` `(2, 1, 0)`, whichever is cheaper up to an offset; from a `shut` column, leave on the side `a` `(0, 1, 0)` or on the other side `(1, 0, 1)`;
* `on` (only `free`): go on along the side `a`; the other node is visited by a detour from the next column, when the robot is on that side there, `(0, 1, 2)`;
* `look`: over the side link on the side `a` and back, over to the other side, and on, `(1, 2, 1)`; the next column is then `shut`.
Which move is taken depends on the rung, the side link on the side `a` (thresholds in twentieths of the sizes), and on whether `a` is the side of `t`.  All thresholds and offsets are in `fanAboveHumpOddFarTree`; for example, read from the end of `t`, before the middle only `ways` is used, and `look` in the last column before the middle columns if the side link is at most `5/4` of its size (the other reading also uses `on`, and `look` with other thresholds).  At the column of `t` the robot crosses the rung if it stands at `t`, and makes the round trip behind.

## Proof

The excess of a walk over a tour (walk minus `39/20` times tour) is counted link by link in units of `1/400` of the sizes; a tour is read column by column with a state: the parity of its passages, and whether its part so far joins the two sides (`EstimatesFanAboveHumpAll`).
* *Tables.*  For each kind of column, each mode and each side there is a vector (`fanAboveHumpOddFarTab`): how far the past must stay below `39/20` times the tour, for each state, so that the rest of the walk wins (`FanAboveHumpOddFarWin`: a rule that is online, together with its bound).
* *One column* (`fanAboveHumpOddFar_step`).  If the vectors of column `j + 1` are won and the rule passes the check `fanAboveHumpOddFarCheck`, the vector of column `j` is won.  In the check, a walk that was taken by a test may be compared with the other walk with weight `0`, `1/2`, `1` or `2` (`fanAboveHumpOddFar_price`); the check in `EstimatesFanAboveHumpEvenFar` compares with one walk of a list.
* *All columns.*  Between the middle and `t`, one vector is kept by the check, so the number of columns does not matter; the same holds before the middle.
* *At `s`*: the bound for the left loop of `EstimatesFanAboveHumpEven` and `EstimatesFanAboveHumpEvenFar`.

All finite checks are proofs by the kernel (`decide +kernel`); they do not depend on `n`.

## By computation (no theorem rests on this)

Local C++ and Python searches with one or a few cores: about 30 to 40 CPU-minutes in total, by estimate, the first part not measured; so probably **more than the 30 the task allows**.  Most of this went into a search for decision trees over several columns, which found no complete rule and was given up; the tables here come from evaluations column by column (a few CPU-minutes).
* They suggested the rules and tables above.
* *The open pairs*: with rules of this kind (tests only on the links of one column) and the start bounds used here, the evaluations left a positive excess: `s` in column `0`, `t` in column `5`, `n = 5`: about `370/400` of the size of column `0` (for `s` in column `1` the excess was negative, so that pair looks within reach; no proof was tried); `t` in column `≥ (n + 5)/2` in general: several hundred to about `1700` units of `1/400`; `t` in column `(n + 3)/2` and `s` two columns before the middle columns on the other side: about `210` units, only if the rung is at least `5/2` and the side link at most `5/4` of its size.  This says something about this kind of rule only; games on a few weights had negative values, so there is no sign of a counterexample.

## Status

"Ladder" means `RungsLadder`; "passages" means `FanAboveHumpUse`, with at most two passages of each link; "near" means `FanAboveHumpAllNear`: weights between the size and `15/4` times the size; "plan" means `ModesPlan`; "wins" means `FanAboveHumpOddFarWin`; "sizes" means `FanAboveHumpOddFarSizes`.

| source | Lean | status |
|---|---|---|
| (none) rules, modes | `FanAboveHumpOddFarRule`, `FanAboveHumpOddFarMode` | DEFINED |
| (none) excess of a link, the check for one column and for a rule | `fanAboveHumpOddFarEx`, `fanAboveHumpOddFarStep`, `fanAboveHumpOddFarCheck` | DEFINED |
| (none) one link | `fanAboveHumpOddFar_link` | PROVED (hypotheses: the weight is within the bounds) |
| (none) **price of one column** | `fanAboveHumpOddFar_price` | PROVED (CONDITIONAL: the check, the past, the test; also passages, bounds for the three links, `x ≤ j < y ≤ K`, unit `≥ 0`) |
| (none) bound for the future, sizes of a gap | `FanAboveHumpOddFarGood`, `FanAboveHumpOddFarSizes` | DEFINED |
| (none) one column, then a good rule | `fanAboveHumpOddFar_leaf` | PROVED (CONDITIONAL: the check, a good rule from the next column, the past, the test; also near, passages, sizes, bounds for two links, `x ≤ j < y ≤ K`) |
| (none) plans from a column on | `FanAboveHumpOddFarPlan` | DEFINED |
| (none) **the moves are online** | `fanAboveHumpOddFar_test`, `…_cut`, `…_free`, `…_alone`, `…_shut_plan`, `…_look_plan`, `…_on_plan` | PROVED (hypotheses: ladder, the columns exist (`…_test`: the node is in the set and the test depends on links at it; `…_cut`: the same for the test); a plan for the rest) |
| (none) nodes behind a column | `fanAboveHumpOddFar_cover` | PROVED (hypotheses: a node of column `j + 1` is on the walk, a node from there on) |
| (none) wins; sides | `FanAboveHumpOddFarWin`; `fanAboveHumpOddFar_flip` | DEFINED; PROVED (hypothesis: the side) |
| (none) **a rule that passes the check wins** | `fanAboveHumpOddFar_rule`, `…_step` | PROVED (CONDITIONAL: the vectors of column `j + 1` win, the check; also ladder, sizes, `x ≤ j < y ≤ K`; `…_rule`: the side) |
| (none) from `arrive` to `free` | `fanAboveHumpOddFar_win_free` | PROVED (hypotheses: ladder, `j ≤ K`, the vector wins for `arrive`) |
| (none) **the column of `t`** | `fanAboveHumpOddFar_base` | PROVED (CONDITIONAL: the finite checks for `y < K` and for `y = K`; also ladder, `x ≤ y ≤ K ≤ 2 y`) |
| (none) sizes before, at and behind the middle gap | `fanAboveHumpOddFar_grow`, `…_mid`, `…_fall` | PROVED (hypotheses: `K = 2 M + 1`; `j + 1 ≤ M`; none; `M + 1 ≤ j < K`) |
| (none) the tables | `fanAboveHumpOddFarVec`, `…Tab`, `…Tree` | DEFINED |
| (none) the finite checks | `fanAboveHumpOddFar_good_base`, `…_good_near`, `…_good_far`, `…_good_given`, `…_good_same`, `…_good_start` | PROVED (finite checks by the kernel) |
| (none) the columns before the middle | `fanAboveHumpOddFar_run` | PROVED (CONDITIONAL: the check for one growing column, the vector wins at column `J`; also ladder, `K = 2 M + 1`, `J ≤ M`, `J < y ≤ K`, `x ≤ j < J`) |
| (none) the columns between the middle and `t`; the last column before the middle columns | `fanAboveHumpOddFar_second`, `…_last` | PROVED (hypotheses: ladder, `K = 2 M + 1`, `x ≤ M`, `M + 1 ≤ j ≤ y - 2`, `y ≤ K`; `K = 2 (i + 1) + 1`, `1 ≤ i`, `x ≤ i`, `i + 3 ≤ y ≤ K`) |
| (none) **read from the other end** | `fanAboveHumpOddFar_turned` | PROVED (hypotheses: ladder, `K = 2 M + 1`, `2 ≤ M`, `x + 1 ≤ M`, `M + 2 ≤ y ≤ K`) |
| (none) **read as given** | `fanAboveHumpOddFar_given` | PROVED (hypotheses: ladder, `K = 2 (i + 2) + 1`, `t` in column `i + 4 ≤ K`; four cases for `x`: `x = i + 1`, `x = i`, `x = i` with both ends on one side, `x < i`) |
| (none) the past at `s` | `FanAboveHumpOddFarStart`; `fanAboveHumpOddFar_start_any`, `…_start_later`, `…_start_zero` | DEFINED; PROVED (hypotheses: the vector is within the bound; `x < y` and `2 x ≤ K`; the same and `x ≠ 0`; `x = 0 < y`) |
| (none) from a winning vector to a plan | `fanAboveHumpOddFar_modes` | PROVED (CONDITIONAL: the vector wins at `s`, the past at `s`; also ladder, weights `≥ 0` and near, `x < y ≤ K`) |
| (none) the pairs settled here; open before; open now | `FanAboveHumpOddFarDone`, `FanAboveHumpOddFarOld`, `FanAboveHumpOddFarLeft` | DEFINED |
| (none) **the plan** | `fanAboveHumpOddFar_plan` | PROVED (hypotheses: ladder, weights `≥ 0` and near, `5 ≤ K` odd, `x, y ≤ K`, the pair is in `FanAboveHumpOddFarDone`) |
| (none) **item (1) in part, `39/20`** | `fanAboveHumpOddFar_start` | PROVED (hypotheses: `5 ≤ n` odd, `1 ≤ θ ≤ 15/4`, `x, y ≤ n`, the pair is in `FanAboveHumpOddFarDone`) |
| (none) **the smaller rest** | `fanAboveHumpOddFar_rest` | PROVED (no hypotheses beyond the pair being in the old rest, or in the new one) |
| (none) different halves | `fanAboveHumpOddFar_halves` | PROVED (hypotheses: `5 ≤ n` odd, `1 ≤ θ ≤ 15/4`, `x, y ≤ n`, different halves, not in `FanAboveHumpOddFarLeft`) |
| (none) the same as `min θ 2 - 1/20` | `fanAboveHumpOddFar_halves_below` | PROVED (hypotheses: `5 ≤ n` odd, `2 < θ < 941/251`, `x, y ≤ n`, different halves, not in `FanAboveHumpOddFarLeft`) |
| (none) the pairs in `FanAboveHumpOddFarLeft`; item (3) | none | NOT STATED: no rule, no lower bound for `ϑ > 5997/1990` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Full-size links, odd `n ≥ 5`, `5997/1990 < ϑ ≤ 15/4`, the pairs `FanAboveHumpOddFarLeft`**: `s` in a column `≤ (n - 3)/2` and `t` in a column `≥ (n + 5)/2`, any sides; and, for `n ≥ 7`, `s` in column `(n - 5)/2` and `t` in column `(n + 3)/2` on different sides.  For `n = 5` this is `t` in column `5` and `s` in column `0` or `1`.
2. **Full-size links, even `n ≥ 6`, `s` and `t` in different halves, neither of them in column `n/2 - 1` or `n/2 + 1`**, and for `n = 4` the pairs with `s`, `t` in the columns `0` and `4`, `5997/1990 < ϑ ≤ 15/4` (see `EstimatesFanAboveHumpEvenFar`; not attempted here).
3. **A lower bound for every rule** at some `ϑ < 941/251`, or a family that forces ratios near `2`; another rule than `fanAboveLastRule`.
4. **Side links shorter than the size** for `n ≥ 3`, below `1990/5997 ϑ` times the size, or at all for `ϑ > 5997/1990`; for `n = 2` the configuration left out in `EstimatesFanAboveHumpLong`; two short side links in the same gap; rungs with other lower ends than the sizes.
5. `ϑ > 15/4`.
6. **Factors other than `2`** (`q ^ min(j, n - j)`, `q ≠ 2`).
7. The case `s = t`, and the ladder with one column (`n = 0`).
8. The constant `39/20`, the thresholds and the offsets are not optimised.
9. The growing ladder; graphs that are not ladders; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpOddFar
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

local notation "Sz" => fanAboveHumpAllSize
local notation "Gp" => fanAboveHumpAllGap
local notation "Od" => fanAboveHumpAllOdd
local notation "St" => fanAboveHumpAllState
local notation "Rc" => fanAboveHumpCrossRight
local notation "Bef" => fanAboveHumpTwoBefore
local notation "Beh" => fanAboveHumpTwoBehind

/-! ### Rules as trees, and the check -/

/-- What the robot does at a column: `ways d z`: cross the rung, then the cheaper side, with offset `d` (if both nodes of the column are visited: the cheaper of the two ways to the next column); `on z`: go on, and visit the other node by a detour from the next column; `look`: look ahead on this side, back, and over to the other side; `cut r θ A B`: `A` if the rung (`r`) or the side link here is at most `θ/20` times its size, otherwise `B`.  `z` names the table used at the next column. -/
inductive FanAboveHumpOddFarRule
  | ways (d : ℤ) (z : Bool)
  | on (z : Bool)
  | look
  | cut (r : Bool) (θ : ℤ) (A B : FanAboveHumpOddFarRule)
/-- How the robot stands at a column: `arrive`: at `s`, or as if there; `free`: the other node is not visited yet; `shut`: both nodes are visited. -/
inductive FanAboveHumpOddFarMode
  | arrive
  | free
  | shut

/-- Excess of a link in units of `1/400` of its size, weight between `l/20` and `h/20` times the size; the walk uses it `p/2` times, the tour `k` times. -/
def fanAboveHumpOddFarEx (l h p : ℤ) (k : ℕ) : ℤ := if 39 * (k : ℤ) < 10 * p then h * (10 * p - 39 * k) else l * (10 * p - 39 * k)

/-- **The check for one column.**  `N` is the bound the past must keep at this column, `N'` the one at the next column (reached on the side `a`, or on `!a` if `e`); the walk makes the passages `p`, a test says that it is not dearer than `q` up to the offset `d`; sizes: column `C`, next column `g`, gap `s`; bounds `r, r'` for the rung and `l, l'` for the side link on the side `a`. -/
def fanAboveHumpOddFarStep (C g s r r' l l' : ℤ) (N N' : Bool → Bool → ℤ) (e : Bool) (p q : ℤ × ℤ × ℤ) (d : ℤ) : Bool :=
  [false, true].all fun J => [0, 1].all fun o => fanAboveHumpEvenFarWalk (fun f h J' k => ([0, 1, 2, 4] : List ℤ).any fun v => decide (
    g * N' (if e then h else f) J' + C * fanAboveHumpOddFarEx r r' (2 * p.1 + v * (q.1 - p.1)) (k.getD 0 0) +
      s * (fanAboveHumpOddFarEx l l' (2 * p.2.1 + v * (q.2.1 - p.2.1)) (k.getD 1 0) + fanAboveHumpOddFarEx 20 75 (2 * p.2.2 + v * (q.2.2 - p.2.2)) (k.getD 2 0)) + v * d * C ≤ C * N (Od o) J)) 0 o (1 - o) J []

/-- **The check for a rule**, `S`: the robot stands on the side of `t`; `Nx` (for each `z` and side) and `Nh` are the bounds at the next column, for `free` and `shut`; `hs`: the second may be used. -/
def fanAboveHumpOddFarCheck (C g s : ℤ) (κ : FanAboveHumpOddFarMode) (N : Bool → Bool → ℤ) (Nx : Bool → Bool → Bool → Bool → ℤ) (hs : Bool) (Nh : Bool → Bool → Bool → ℤ) (S : Bool) : FanAboveHumpOddFarRule → ℤ → ℤ → ℤ → ℤ → Bool
  | .ways d z, r, r', l, l' =>
    let stay : ℤ × ℤ × ℤ := match κ with
      | .shut => (0, 1, 0)
      | _ => (2, 1, 0)
    fanAboveHumpOddFarStep C g s r r' l l' N (Nx z S) false stay (1, 0, 1) (-d) && fanAboveHumpOddFarStep C g s r r' l l' N (Nx z (!S)) true (1, 0, 1) stay d
  | .on z, r, r', l, l' => match κ with
    | .free => fanAboveHumpOddFarStep C g s r r' l l' N (Nx z S) false (0, 1, 2) (0, 1, 2) 0
    | _ => false
  | .look, r, r', l, l' => match κ with
    | .shut => false
    | _ => hs && fanAboveHumpOddFarStep C g s r r' l l' N (Nh (!S)) true (1, 2, 1) (1, 2, 1) 0
  | .cut true θ A B, r, r', l, l' => fanAboveHumpOddFarCheck C g s κ N Nx hs Nh S A r θ l l' && fanAboveHumpOddFarCheck C g s κ N Nx hs Nh S B θ r' l l'
  | .cut false θ A B, r, r', l, l' => fanAboveHumpOddFarCheck C g s κ N Nx hs Nh S A r r' l θ && fanAboveHumpOddFarCheck C g s κ N Nx hs Nh S B r r' θ l'

theorem fanAboveHumpOddFar_link {R w : ℝ} {l h : ℤ} (p : ℤ) (k : ℕ) (h1 : (l : ℝ) / 20 * R ≤ w) (h2 : w ≤ (h : ℝ) / 20 * R) : (p : ℝ) / 2 * w - 39 / 20 * (k * w) ≤ (fanAboveHumpOddFarEx l h p k : ℝ) * R / 400 := by
  unfold fanAboveHumpOddFarEx
  split_ifs with c
  · have c' : (39 * k : ℝ) < 10 * p := by exact_mod_cast c
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 10 * p - 39 * k by linarith)
    push_cast
    linear_combination this / 20
  · have c' : (10 * p : ℝ) ≤ 39 * k := by exact_mod_cast not_lt.1 c
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 39 * k - 10 * p by linarith)
    push_cast
    linear_combination this / 20

variable {V : Type} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {K : ℕ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} {b b' : Bool} {x y : ℕ} {t : Bool}

local notation "Ru" => rungsRung c w
local notation "Si" => rungsSide c w
local notation "Gn" => fanAboveHumpEvenGone c w m n

/-- **The price of one column.** -/
theorem fanAboveHumpOddFar_price {C g s r r' l l' : ℤ} {N N' : Bool → Bool → ℤ} {e : Bool} {p q : ℤ × ℤ × ℤ} {d : ℤ} (good : fanAboveHumpOddFarStep C g s r r' l l' N N' e p q d = true)
    (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hy : y ≤ K) {a : Bool} {j : ℕ} (hx : x ≤ j) (hj : j < y) {U : ℝ} (U0 : 0 ≤ U)
    (hr : (r : ℝ) / 20 * (C * U) ≤ Ru j ∧ Ru j ≤ (r' : ℝ) / 20 * (C * U)) (hl : (l : ℝ) / 20 * (s * U) ≤ Si a j ∧ Si a j ≤ (l' : ℝ) / 20 * (s * U)) (hb : ((20 : ℤ) : ℝ) / 20 * (s * U) ≤ Si (!a) j ∧ Si (!a) j ≤ ((75 : ℤ) : ℝ) / 20 * (s * U))
    {J : Bool} (hJ : St m n j = (decide (0 < n j) || J)) {W : ℝ} (past : W + (N (Od (n j + m a j)) J : ℝ) * (C * U) / 400 ≤ 39 / 20 * Gn j)
    (test : p.1 * Ru j + p.2.1 * Si a j + p.2.2 * Si (!a) j ≤ q.1 * Ru j + q.2.1 * Si a j + q.2.2 * Si (!a) j + d * (C * U) / 200) :
    ∃ J', St m n (j + 1) = (decide (0 < n (j + 1)) || J') ∧ W + (p.1 * Ru j + p.2.1 * Si a j + p.2.2 * Si (!a) j) + (N' (Od (m (if e then !a else a) j)) J' : ℝ) * (g * U) / 400 ≤ 39 / 20 * Gn (j + 1) := by
  have g0 := fanAboveHumpAll_gap_par u j
  rw [ite_eq_left (by omega), ite_eq_right (by omega)] at g0
  have g1 : (m a j + m (!a) j) % 2 = 1 := by cases a <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  have H := List.all_eq_true.1 (List.all_eq_true.1 good J (by cases J <;> simp)) ((n j + m a j) % 2) (by have := Nat.mod_two_eq_zero_or_one (n j + m a j); simpa using this)
  obtain ⟨J', r1, r2⟩ := fanAboveHumpEvenFar_walk u n2 m2 hy a _ 0 j _ _ _ _ hx (by omega) (by omega) (by omega) hJ H
  refine ⟨J', r1, ?_⟩
  obtain ⟨v, hv, z⟩ := List.any_eq_true.1 r2
  rw [decide_eq_true_eq, fanAboveHumpAll_odd (Nat.mod_mod (n j + m a j) 2)] at z
  simp only [List.nil_append, fanAboveHumpEvenFarCount, List.getD_cons_zero, List.getD_cons_succ, add_zero] at z
  have v0 : 0 ≤ v := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    omega
  have k1 := fanAboveHumpOddFar_link (2 * p.1 + v * (q.1 - p.1)) (n j) hr.1 hr.2
  have k2 := fanAboveHumpOddFar_link (2 * p.2.1 + v * (q.2.1 - p.2.1)) (m a j) hl.1 hl.2
  have k3 := fanAboveHumpOddFar_link (2 * p.2.2 + v * (q.2.2 - p.2.2)) (m (!a) j) hb.1 hb.2
  have v1 : (0 : ℝ) ≤ v := by exact_mod_cast v0
  have T := mul_le_mul_of_nonneg_left test (show (0 : ℝ) ≤ (v : ℝ) / 2 by linarith)
  have z' : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 z
  have z'' := mul_le_mul_of_nonneg_right z' U0
  have G := fanAboveHumpEvenFar_gone (c := c) (w := w) (m := m) (n := n) a 0 j
  simp only [add_zero, fanAboveHumpEvenFarLinks, fanAboveHumpEvenFarCount, fanAboveHumpEvenFarPay] at G
  have ee : (if e = true then Od (m (!a) j) else Od (m a j)) = Od (m (if e = true then !a else a) j) := by cases e <;> rfl
  rw [ee] at z''
  rw [G]
  push_cast at z'' k1 k2 k3 ⊢
  linear_combination past + k1 + k2 + k3 + z'' / 400 + T

/-- **The bound for the future**: `F` is good from the side `a` of column `j` on, for all weights with `P`, if the past keeps the bound `N` (parity of the last gap, sides joined). -/
def FanAboveHumpOddFarGood (t : Bool) (K : ℕ) (c : Bool → ℕ → V) (b b' : Bool) (x y : ℕ) (P : (Sym2 V → ℝ) → Prop) (N : Bool → Bool → ℤ) (a : Bool) (j : ℕ) (F : (Sym2 V → ℝ) → ℝ) : Prop :=
  ∀ w, P w → FanAboveHumpAllNear t K c w → ∀ m n, FanAboveHumpUse K (b, x) (b', y) m n → (∀ i, n i ≤ 2) → (∀ a j, m a j ≤ 2) → ∀ J W, St m n j = (decide (0 < n j) || J) →
    W + (N (Od (n j + m a j + if a = b' ∧ j = y then 1 else 0)) J : ℝ) * (Sz K j : ℝ) / 400 ≤ 39 / 20 * fanAboveHumpEvenGone c w m n j → W + F w ≤ 39 / 20 * fanStatesCost K c w m n

/-- Sizes of a column, the next column and the gap between them, in one unit. -/
def FanAboveHumpOddFarSizes (t : Bool) (K j : ℕ) (C g s : ℤ) : Prop := ∃ U : ℝ, 0 ≤ U ∧ (Sz K j : ℝ) = C * U ∧ (Sz K (j + 1) : ℝ) = g * U ∧ (Gp t K j : ℝ) = s * U

/-- One column, then a rule that is good. -/
theorem fanAboveHumpOddFar_leaf {C g s r r' l l' : ℤ} {N N' : Bool → Bool → ℤ} {e : Bool} {p q : ℤ × ℤ × ℤ} {d : ℤ} (good : fanAboveHumpOddFarStep C g s r r' l l' N N' e p q d = true) {j : ℕ} (sz : FanAboveHumpOddFarSizes t K j C g s) {a : Bool} {F : (Sym2 V → ℝ) → ℝ}
    (next : FanAboveHumpOddFarGood t K c b b' x y (fun _ => True) N' (if e then !a else a) (j + 1) F) (near : FanAboveHumpAllNear t K c w)
    (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hy : y ≤ K) (hx : x ≤ j) (hj : j < y)
    (hr : (r : ℝ) / 20 * Sz K j ≤ Ru j ∧ Ru j ≤ (r' : ℝ) / 20 * Sz K j) (hl : (l : ℝ) / 20 * Gp t K j ≤ Si a j ∧ Si a j ≤ (l' : ℝ) / 20 * Gp t K j)
    {J : Bool} (hJ : St m n j = (decide (0 < n j) || J)) {W : ℝ} (past : W + (N (Od (n j + m a j)) J : ℝ) * (Sz K j : ℝ) / 400 ≤ 39 / 20 * Gn j)
    (test : p.1 * Ru j + p.2.1 * Si a j + p.2.2 * Si (!a) j ≤ q.1 * Ru j + q.2.1 * Si a j + q.2.2 * Si (!a) j + d * (Sz K j : ℝ) / 200) :
    W + (p.1 * Ru j + p.2.1 * Si a j + p.2.2 * Si (!a) j) + F w ≤ 39 / 20 * fanStatesCost K c w m n := by
  obtain ⟨U, U0, z1, z2, z3⟩ := sz
  have hb := near.2 (!a) j (by omega)
  rw [z3] at hb hl
  rw [z1] at hr past test
  obtain ⟨J', q1, q2⟩ := fanAboveHumpOddFar_price good u n2 m2 hy hx hj U0 hr hl (by push_cast; constructor <;> linarith [hb.1, hb.2]) hJ past test
  refine next w trivial near m n u n2 m2 J' _ q1 ?_
  have h1 := fanAboveHumpAll_par u (if e then !a else a) j
  rw [ite_eq_right (show ¬((if e then !a else a) = b ∧ j + 1 = x) by omega)] at h1
  rw [z2, fanAboveHumpAll_odd (show (n (j + 1) + m (if e then !a else a) (j + 1) + if (if e then !a else a) = b' ∧ j + 1 = y then 1 else 0) % 2 = m (if e then !a else a) j % 2 by omega)]
  exact q2

/-! ### The rules are online -/

variable {G : SimpleGraph V} {B : Finset V} {Ok : (Sym2 V → ℝ) → Prop} {p q : V}

/-- A plan from the side `a` of column `j` on.  `free`: a given closed walk at the other node of the column is done on the way.  `shut`: the side link at the other node is known. -/
def FanAboveHumpOddFarPlan (G : SimpleGraph V) (B : Finset V) (K : ℕ) (c : Bool → ℕ → V) (q : V) : FanAboveHumpOddFarMode → ℕ → Bool → ((Sym2 V → ℝ) → ℝ) → Prop
  | .arrive, j, a, F => FanAboveHumpEvenFarArrive G B K c q j a F
  | .free, j, a, F => ∀ (l : List V) (C : (Sym2 V → ℝ) → ℝ), LooksWay G B (c (!a) j) (c (!a) j) l → (∀ w, walkWeight w l = C w) →
      FanAboveEndPlan G B (fun _ => True) (c a j) q (fun v => v ∈ l ∨ FanAboveHumpEvenFrom c K (j + 1) v) fun w => C w + F w
  | .shut, j, a, F => ∀ ν : ℝ, FanAboveEndPlan G B (fun w => rungsSide c w (!a) j = ν) (c a j) q (FanAboveHumpEvenFrom c K (j + 1)) F

/-- **A test on links at the node where the robot stands is online.** -/
theorem fanAboveHumpOddFar_test {Kn T : (Sym2 V → ℝ) → Prop} [DecidablePred T] {U : V → Prop} {F₁ F₂ : (Sym2 V → ℝ) → ℝ} (hp : p ∈ B) (hT : ∀ w ν : Sym2 V → ℝ, (∀ e, p ∈ e → w e = ν e) → (T w ↔ T ν))
    (h1 : FanAboveEndPlan G B Kn p q U F₁) (h2 : FanAboveEndPlan G B Kn p q U F₂) : FanAboveEndPlan G B Kn p q U fun w => if T w then F₁ w else F₂ w := by
  have L0 : LooksWay G B p p [p] := ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact hp⟩
  have w0 : ∀ w : Sym2 V → ℝ, walkWeight w [p] = 0 := fun w => by simp [walkWeight]
  refine fanAboveEnd_after L0 (U₁ := U) (fun ν => ?_) fun v hv => Or.inr hv
  have seen : ∀ w, (Kn w ∧ ∀ e, (∃ z ∈ [p], z ∈ e) → w e = ν e) → (T w ↔ T ν) := fun w hw => hT w ν fun e he => hw.2 e ⟨p, by simp, he⟩
  by_cases hν : T ν
  · exact h1.mono (fun _ h => h.1) (fun _ h => h) fun w hw => by rw [ite_eq_left ((seen w hw).2 hν), w0, sub_zero]
  · exact h2.mono (fun _ h => h.1) (fun _ h => h) fun w hw => by rw [ite_eq_right (fun h => hν ((seen w hw).1 h)), w0, sub_zero]

theorem fanAboveHumpOddFar_cut (H : RungsLadder G B K c) {j : ℕ} (hj : j ≤ K) {a : Bool} {T : (Sym2 V → ℝ) → Prop} [DecidablePred T] (hT : ∀ w ν : Sym2 V → ℝ, (∀ e, c a j ∈ e → w e = ν e) → (T w ↔ T ν)) {F₁ F₂ : (Sym2 V → ℝ) → ℝ} : ∀ κ : FanAboveHumpOddFarMode,
    FanAboveHumpOddFarPlan G B K c q κ j a F₁ → FanAboveHumpOddFarPlan G B K c q κ j a F₂ → FanAboveHumpOddFarPlan G B K c q κ j a fun w => if T w then F₁ w else F₂ w
  | .arrive, h1, h2 => fun l C l1 l2 => (fanAboveHumpOddFar_test (H.node a hj) hT (h1 l C l1 l2) (h2 l C l1 l2)).mono (fun _ h => h) (fun _ h => h) fun w _ => by beta_reduce; split_ifs <;> exact le_rfl
  | .free, h1, h2 => fun l C l1 l2 => (fanAboveHumpOddFar_test (H.node a hj) hT (h1 l C l1 l2) (h2 l C l1 l2)).mono (fun _ h => h) (fun _ h => h) fun w _ => by beta_reduce; split_ifs <;> exact le_rfl
  | .shut, h1, h2 => fun ν => fanAboveHumpOddFar_test (H.node a hj) hT (h1 ν) (h2 ν)

theorem fanAboveHumpOddFar_free (H : RungsLadder G B K c) {j : ℕ} (hj : j ≤ K) {a : Bool} {F : (Sym2 V → ℝ) → ℝ} (h : FanAboveHumpOddFarPlan G B K c q .arrive j a F) : FanAboveHumpOddFarPlan G B K c q .free j a F := by
  intro l C l1 l2
  obtain ⟨M, m1, m2, m3⟩ := longRungs_glue (rungs_pair (H.rung a hj)) l1
  refine (h M _ m1 m2).mono (fun _ h => h) (fun v hv => hv.imp (fun e => (m3 v).2 (Or.inr e)) id) fun w _ => ?_
  rw [rungs_pair_weight, rungs_rung (c := c) w a j, l2]
  linarith

theorem fanAboveHumpOddFar_alone (H : RungsLadder G B K c) {j : ℕ} (hj : j ≤ K) {a : Bool} {F : (Sym2 V → ℝ) → ℝ} (h : FanAboveHumpOddFarPlan G B K c q .free j a F) : FanAboveHumpEvenFarAlone G B K c q j a F :=
  (h [c (!a) j] (fun _ => 0) ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node _ hj⟩ fun w => by simp [walkWeight]).mono (fun _ h => h) (fun v hv => hv.imp (fun e => by simp [e]) id) fun w _ => by linarith

/-- The nodes behind a column, if one node of the next column is on the walk. -/
theorem fanAboveHumpOddFar_cover {j : ℕ} {e : Bool} {P : List V} (hP : c e (j + 1) ∈ P) {v : V} (hv : FanAboveHumpEvenFrom c K (j + 1) v) : v ∈ P ∨ (v = c (!e) (j + 1) ∨ FanAboveHumpEvenFrom c K (j + 1 + 1) v) := by
  rcases fanAboveHumpEvenFar_split e hv with rfl | h
  exacts [Or.inl hP, Or.inr h]

/-- Both nodes of the column are visited: the cheaper way to the next column. -/
theorem fanAboveHumpOddFar_shut_plan (H : RungsLadder G B K c) {j : ℕ} (hj : j < K) (a : Bool) {F : Bool → (Sym2 V → ℝ) → ℝ} (ih : ∀ e, FanAboveHumpEvenFarAlone G B K c q (j + 1) e (F e)) (D : ℝ) :
    FanAboveHumpOddFarPlan G B K c q .shut j a fun w => if rungsRung c w j + rungsSide c w (!a) j ≤ rungsSide c w a j + D then rungsRung c w j + rungsSide c w (!a) j + F (!a) w else rungsSide c w a j + F a w := by
  classical
  intro ν
  have go : ∀ (e : Bool) (L : List V) (C : (Sym2 V → ℝ) → ℝ), LooksWay G B (c a j) (c e (j + 1)) L → (∀ w, walkWeight w L = C w) → FanAboveEndPlan G B (fun w => rungsSide c w (!a) j = ν) (c a j) q (FanAboveHumpEvenFrom c K (j + 1)) fun w => C w + F e w := fun e L C h1 h2 =>
    fanAboveEnd_after h1 (fun μ => (ih e).mono (fun _ _ => trivial) (fun _ h => h) fun w _ => by rw [h2]; linarith) fun v hv => fanAboveHumpOddFar_cover (fanAboveHumpEvenFar_ends h1).2 hv
  obtain ⟨M, m1, m2, -, -⟩ := fanAboveHumpEvenFar_cons (H.rung a hj.le) (rungs_pair (H.side (!a) hj))
  refine (fanAboveHumpOddFar_test (T := fun w => rungsRung c w j + ν ≤ rungsSide c w a j + D) (H.node a hj.le) (fun w μ h => ?_)
    (go (!a) M (fun w => rungsRung c w j + rungsSide c w (!a) j) m1 fun w => by rw [m2, rungs_pair_weight, rungs_rung (c := c) w a j]; rfl)
    (go a _ (fun w => rungsSide c w a j) (rungs_pair (H.side a hj)) fun w => by rw [rungs_pair_weight]; rfl)).mono (fun _ h => h) (fun _ h => h) fun w hw => ?_
  · rw [show rungsRung c w j = rungsRung c μ j from h _ (by cases a <;> simp), show rungsSide c w a j = rungsSide c μ a j from h _ (by simp)]
  · rw [show rungsSide c w (!a) j = ν from hw]

/-- Look ahead on this side, back, over, and on. -/
theorem fanAboveHumpOddFar_look_plan (H : RungsLadder G B K c) {j : ℕ} (hj : j < K) (a : Bool) {F : (Sym2 V → ℝ) → ℝ} (h : FanAboveHumpOddFarPlan G B K c q .shut (j + 1) (!a) F) :
    FanAboveHumpOddFarPlan G B K c q .arrive j a fun w => rungsRung c w j + 2 * rungsSide c w a j + rungsSide c w (!a) j + F w := by
  intro l C l1 l2
  obtain ⟨M1, a1, a2, a3⟩ := longRungs_glue l1 (rungs_pair (H.side (!a) hj))
  obtain ⟨M2, b1, b2, b3, b4⟩ := fanAboveHumpEvenFar_cons (looks_symm (H.side a hj)) a1
  obtain ⟨M3, d1, d2, d3, d4⟩ := fanAboveHumpEvenFar_cons (H.side a hj) b1
  refine fanAboveEnd_after d1 (U₁ := FanAboveHumpEvenFrom c K (j + 1 + 1)) (fun ν => (h (rungsSide c ν a (j + 1))).mono (fun w hw => ?_) (fun _ h => h) fun w _ => ?_) fun v hv => ?_
  · rw [Bool.not_not]
    exact hw.2 _ ⟨_, d4 _ b3, by simp⟩
  · beta_reduce
    rw [d2, b2, a2, l2, rungs_pair_weight]
    simp only [fanAboveHumpEvenFar_side_back w, fanAboveHumpEvenFar_side_on w]
    linarith
  · rcases hv with hv | hv
    · exact Or.inl (d4 _ (b4 _ ((a3 _).2 (Or.inl hv))))
    · rcases fanAboveHumpEvenFar_split a hv with rfl | rfl | hv
      · exact Or.inl (d4 _ b3)
      · exact Or.inl (d4 _ (b4 _ ((a3 _).2 (Or.inr (by simp)))))
      · exact Or.inr hv

/-- Go on; the other node of the column is visited later. -/
theorem fanAboveHumpOddFar_on_plan (H : RungsLadder G B K c) {j : ℕ} (hj : j < K) (a : Bool) {F : (Sym2 V → ℝ) → ℝ} (h : FanAboveHumpOddFarPlan G B K c q .free (j + 1) a F) :
    FanAboveHumpOddFarPlan G B K c q .free j a fun w => rungsSide c w a j + 2 * rungsSide c w (!a) j + F w := by
  intro l C l1 l2
  obtain ⟨M1, a1, a2, a3⟩ := longRungs_glue l1 (rungs_pair (H.side (!a) hj))
  obtain ⟨M2, b1, b2, b3, b4⟩ := fanAboveHumpEvenFar_cons (looks_symm (H.side (!a) hj)) a1
  refine fanAboveEnd_after (rungs_pair (H.side a hj)) (fun ν => (h M2 _ b1 b2).mono (fun _ _ => trivial) (fun _ h => h) fun w _ => ?_) fun v hv => ?_
  · beta_reduce
    rw [a2, l2, rungs_pair_weight, rungs_pair_weight]
    simp only [fanAboveHumpEvenFar_side_back w, fanAboveHumpEvenFar_side_on w]
    linarith
  · rcases hv with hv | hv
    · exact Or.inr (Or.inl (b4 _ ((a3 _).2 (Or.inl hv))))
    · rcases fanAboveHumpEvenFar_split a hv with rfl | rfl | hv
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl b3)
      · exact Or.inr (Or.inr hv)

/-! ### The tables -/

/-- A bound by parity of the last gap and "sides joined". -/
def fanAboveHumpOddFarVec (p q r s : ℤ) : Bool → Bool → ℤ
  | false, false => p
  | false, true => q
  | true, false => r
  | true, true => s
/-- **The bounds**, by number of the table and side (`true`: the robot stands on the side of `t`), in units of `1/400` of the size of the column.  `0`-`13`: the ladder read from its other end; `14`-`24`: read as given. -/
def fanAboveHumpOddFarTab : ℕ → Bool → Bool → Bool → ℤ
  | 0, _ => fanAboveHumpOddFarVec 55 1350 (-188) 1865
  | 1, false => fanAboveHumpOddFarVec (-1350) (-240) (-570) (-570)
  | 1, true => fanAboveHumpOddFarVec 930 930 (-240) 1260
  | 2, false => fanAboveHumpOddFarVec (-145) 535 (-55) 1025
  | 2, true => fanAboveHumpOddFarVec (-77) 1025 (-645) 1190
  | 3, false => fanAboveHumpOddFarVec 245 245 (-535) 1025
  | 3, true => fanAboveHumpOddFarVec (-77) 1025 (-645) 1190
  | 4, false => fanAboveHumpOddFarVec (-1255) (-315) (-1095) (-475)
  | 4, true => fanAboveHumpOddFarVec (-505) 825 (-855) (-65)
  | 5, false => fanAboveHumpOddFarVec (-358) 752 (-515) 2145
  | 5, true => fanAboveHumpOddFarVec (-673) 1227 (-780) 1777
  | 6, false => fanAboveHumpOddFarVec (-1343) 1317 (-695) 1065
  | 6, true => fanAboveHumpOddFarVec (-1528) 667 (-813) (-748)
  | 7, false => fanAboveHumpOddFarVec (-1160) 1500 (-380) (-380)
  | 7, true => fanAboveHumpOddFarVec 930 930 (-240) 3000
  | 8, false => fanAboveHumpOddFarVec 340 350 (-295) 1120
  | 8, true => fanAboveHumpOddFarVec (-77) 1120 (-550) 1190
  | 9, false => fanAboveHumpOddFarVec (-1160) (-220) (-1000) (-380)
  | 9, true => fanAboveHumpOddFarVec (-505) 825 (-760) 530
  | 10, false => fanAboveHumpOddFarVec (-4) 961 (-390) 1166
  | 10, true => fanAboveHumpOddFarVec (-43) 768 (-370) 1127
  | 11, false => fanAboveHumpOddFarVec (-797) 533 (-597) (-63)
  | 11, true => fanAboveHumpOddFarVec (-834) 340 (-714) (-54)
  | 12, false => fanAboveHumpOddFarVec (-543) 755 (-478) 2182
  | 12, true => fanAboveHumpOddFarVec (-504) 735 (-439) 2221
  | 13, false => fanAboveHumpOddFarVec (-1473) 721 (-759) (-493)
  | 13, true => fanAboveHumpOddFarVec (-1525) 682 (-798) (-654)
  | 14, false => fanAboveHumpOddFarVec (-1730) (-240) (-950) (-950)
  | 14, true => fanAboveHumpOddFarVec 550 550 (-1330) 1260
  | 15, false => fanAboveHumpOddFarVec 195 455 (-665) 2145
  | 15, true => fanAboveHumpOddFarVec (-915) 645 (-1230) 1355
  | 16, false => fanAboveHumpOddFarVec (-1630) (-145) (-1425) (-850)
  | 16, true => fanAboveHumpOddFarVec (-1225) 645 (-1235) (-445)
  | 17, false => fanAboveHumpOddFarVec (-972) 918 (-962) 1308
  | 17, true => fanAboveHumpOddFarVec (-552) 563 (-952) 1393
  | 18, false => fanAboveHumpOddFarVec (-962) 118 (-962) 208
  | 18, true => fanAboveHumpOddFarVec (-1362) (-192) (-1422) (-582)
  | 19, false => fanAboveHumpOddFarVec (-1548) 282 (-1598) 332
  | 19, true => fanAboveHumpOddFarVec (-758) 802 (-1078) 1122
  | 20, false => fanAboveHumpOddFarVec (-98) 672 (-308) 682
  | 20, true => fanAboveHumpOddFarVec 72 702 (-478) 852
  | 21, _ => fanAboveHumpOddFarVec 1160 970 0 2140
  | 22, _ => fanAboveHumpOddFarVec (-890) 440 (-890) 440
  | 23, _ => fanAboveHumpOddFarVec 1160 970 810 2140
  | 24, _ => fanAboveHumpOddFarVec 9000 9000 0 9000
  | _, _ => fanAboveHumpOddFarVec 0 0 0 0
/-- **The rules**, by number and side.  The number is mostly that of the table, but not always: some tables are used with a rule of another number (tree `14` for table `10`, `25` for `11`, `26` for `22`, `1` and `7` for `0`). -/
def fanAboveHumpOddFarTree : ℕ → Bool → FanAboveHumpOddFarRule
  | 0, _ => .ways (-250) false
  | 1, false => .ways 0 false
  | 1, true => .cut false 25 .look (.ways 0 false)
  | 2, false => .cut true 30 (.ways (-350) false) (.on false)
  | 2, true => .cut true 50 (.ways 50 false) (.cut false 50 (.on false) (.ways 0 false))
  | 3, false => .on false
  | 3, true => .cut true 50 (.ways 50 false) (.cut false 50 (.on false) (.ways 0 false))
  | 4, false => .ways (-200) false
  | 4, true => .ways 350 false
  | 5, false => .ways 0 false
  | 5, true => .cut true 50 (.ways (-100) false) (.cut false 30 .look (.ways 0 false))
  | 6, false => .cut false 30 (.ways 0 true) (.ways 0 false)
  | 6, true => .ways 0 false
  | 7, _ => .cut false 25 .look (.ways 0 false)
  | 8, false => .on false
  | 8, true => .cut true 50 (.ways 50 false) (.cut false 50 (.on false) (.ways 0 false))
  | 9, false => .ways (-200) false
  | 9, true => .ways 300 false
  | 10, false => .cut true 30 (.ways 0 false) (.cut true 50 (.cut false 50 (.on false) (.ways 0 false)) (.on false))
  | 10, true => .cut true 30 (.ways 0 false) (.on false)
  | 11, false => .ways 50 false
  | 11, true => .cut true 30 (.ways 100 false) (.ways 0 false)
  | 12, _ => .ways (-100) false
  | 13, false => .ways 0 false
  | 13, true => .cut false 50 (.ways 0 false) (.ways 0 false)
  | 14, false => .cut true 30 (.ways 0 false) (.cut true 50 (.cut false 50 (.on false) (.ways 0 false)) (.on false))
  | 14, true => .cut true 30 (.cut false 30 .look (.ways 0 false)) (.on false)
  | 25, false => .ways 100 false
  | 25, true => .cut true 30 (.cut false 45 (.ways 0 false) (.ways 100 false)) (.ways 0 false)
  | 15, false => .cut true 50 (.ways 0 false) (.cut false 50 (.on false) (.ways 0 false))
  | 15, true => .ways 100 false
  | 16, false => .ways (-100) false
  | 16, true => .ways 400 false
  | 17, false => .cut true 50 (.ways 100 false) (.ways 50 false)
  | 17, true => .cut true 30 (.cut false 30 (.ways (-450) false) (.ways (-150) false)) (.cut true 50 (.cut false 30 .look (.ways (-150) false)) (.cut false 50 (.on false) (.ways 0 false)))
  | 18, false => .cut false 30 (.ways 350 false) (.ways 600 false)
  | 18, true => .cut true 40 (.cut false 50 (.ways (-150) false) (.ways 0 false)) (.ways (-150) false)
  | 19, false => .cut false 50 .look (.ways 0 false)
  | 19, true => .cut false 40 .look (.ways 0 false)
  | 20, _ => .ways 0 false
  | 21, false => .cut false 50 .look (.ways 0 false)
  | 21, true => .cut false 40 .look (.ways 0 false)
  | 22, false => .on false
  | 22, true => .ways 150 false
  | 23, _ => .ways 0 false
  | 24, _ => .ways 0 false
  | 26, _ => .ways 0 false
  | _, _ => .look

/-! ### One column of a rule: plan and bound together -/

/-- From the side `a` of column `j` on there is a rule that is online and good for the bound `N`. -/
def FanAboveHumpOddFarWin (G : SimpleGraph V) (B : Finset V) (t : Bool) (K : ℕ) (c : Bool → ℕ → V) (b b' : Bool) (x y : ℕ) (κ : FanAboveHumpOddFarMode) (N : Bool → Bool → ℤ) (a : Bool) (j : ℕ) : Prop :=
  ∃ F, FanAboveHumpOddFarPlan G B K c (c b' y) κ j a F ∧ FanAboveHumpOddFarGood t K c b b' x y (fun _ => True) N a j F

theorem fanAboveHumpOddFar_flip {a b' S : Bool} (h : (a == b') = S) : ((!a) == b') = !S := by subst h; cases a <;> cases b' <;> rfl

/-- **A rule that passes the check wins**, if the bounds at the next column are won. -/
theorem fanAboveHumpOddFar_rule (H : RungsLadder G B K c) (hy : y ≤ K) {j : ℕ} (hx : x ≤ j) (hj : j < y) {C g s : ℤ} (sz : FanAboveHumpOddFarSizes t K j C g s) {κ : FanAboveHumpOddFarMode} {N : Bool → Bool → ℤ} {Nx : Bool → Bool → Bool → Bool → ℤ} {hs : Bool} {Nh : Bool → Bool → Bool → ℤ}
    (next : ∀ z e, FanAboveHumpOddFarWin G B t K c b b' x y .free (Nx z (e == b')) e (j + 1)) (nexth : hs = true → ∀ e, FanAboveHumpOddFarWin G B t K c b b' x y .shut (Nh (e == b')) e (j + 1)) {a S : Bool} (ha : (a == b') = S) :
    ∀ (T : FanAboveHumpOddFarRule) (r r' l l' : ℤ), fanAboveHumpOddFarCheck C g s κ N Nx hs Nh S T r r' l l' = true →
      ∃ F, FanAboveHumpOddFarPlan G B K c (c b' y) κ j a F ∧ FanAboveHumpOddFarGood t K c b b' x y (fun w => ((r : ℝ) / 20 * Sz K j ≤ rungsRung c w j ∧ rungsRung c w j ≤ (r' : ℝ) / 20 * Sz K j) ∧ (l : ℝ) / 20 * Gp t K j ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ (l' : ℝ) / 20 * Gp t K j) N a j F := by
  classical
  have ha' := fanAboveHumpOddFar_flip ha
  have noty : ∀ i : ℕ, (i + if a = b' ∧ j = y then 1 else 0) = i := fun i => by rw [ite_eq_right (by omega), add_zero]
  intro T
  induction T with
  | ways d z =>
    intro r r' l l' h
    choose F hF using next z
    have al : ∀ e, FanAboveHumpEvenFarAlone G B K c (c b' y) (j + 1) e (F e) := fun e => fanAboveHumpOddFar_alone H (by omega) (hF e).1
    have g0 := (hF a).2
    have g1 := (hF (!a)).2
    rw [ha] at g0
    rw [ha'] at g1
    have two : κ ≠ .shut → ∃ F, FanAboveHumpEvenFarArrive G B K c (c b' y) j a F ∧ FanAboveHumpOddFarGood t K c b b' x y (fun w => ((r : ℝ) / 20 * Sz K j ≤ rungsRung c w j ∧ rungsRung c w j ≤ (r' : ℝ) / 20 * Sz K j) ∧ (l : ℝ) / 20 * Gp t K j ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ (l' : ℝ) / 20 * Gp t K j) N a j F := fun hκ => by
      have h' : (fanAboveHumpOddFarStep C g s r r' l l' N (Nx z S) false (2, 1, 0) (1, 0, 1) (-d) && fanAboveHumpOddFarStep C g s r r' l l' N (Nx z (!S)) true (1, 0, 1) (2, 1, 0) d) = true := by
        cases κ with
        | shut => exact absurd rfl hκ
        | arrive => exact h
        | free => exact h
      obtain ⟨k0, k1⟩ := (Bool.and_eq_true _ _).mp h'
      refine ⟨_, fanAboveHumpEvenFar_step_plan H (by omega) a al ((d : ℝ) * Sz K j / 200), fun w hw near m n u n2 m2 J W hJ past => ?_⟩
      rw [noty] at past
      split_ifs with e
      · have := fanAboveHumpOddFar_leaf k1 sz g1 near u n2 m2 hy hx hj hw.1 hw.2 hJ past (by push_cast; linarith)
        push_cast at this
        linarith
      · have := fanAboveHumpOddFar_leaf k0 sz g0 near u n2 m2 hy hx hj hw.1 hw.2 hJ past (by push_cast; linarith)
        push_cast at this
        linarith
    cases κ with
    | arrive => exact two (by simp)
    | free =>
      obtain ⟨F', p1, p2⟩ := two (by simp)
      exact ⟨F', fanAboveHumpOddFar_free H (by omega) p1, p2⟩
    | shut =>
      obtain ⟨k0, k1⟩ := (Bool.and_eq_true _ _).mp h
      refine ⟨_, fanAboveHumpOddFar_shut_plan H (by omega) a al ((d : ℝ) * Sz K j / 200), fun w hw near m n u n2 m2 J W hJ past => ?_⟩
      rw [noty] at past
      split_ifs with e
      · have := fanAboveHumpOddFar_leaf k1 sz g1 near u n2 m2 hy hx hj hw.1 hw.2 hJ past (by push_cast; linarith)
        push_cast at this
        linarith
      · have := fanAboveHumpOddFar_leaf k0 sz g0 near u n2 m2 hy hx hj hw.1 hw.2 hJ past (by push_cast; linarith)
        push_cast at this
        linarith
  | on z =>
    intro r r' l l' h
    cases κ with
    | arrive => exact absurd h Bool.false_ne_true
    | shut => exact absurd h Bool.false_ne_true
    | free =>
      obtain ⟨F, p0, g0⟩ := next z a
      rw [ha] at g0
      refine ⟨_, fanAboveHumpOddFar_on_plan H (by omega) a p0, fun w hw near m n u n2 m2 J W hJ past => ?_⟩
      rw [noty] at past
      have := fanAboveHumpOddFar_leaf h sz g0 near u n2 m2 hy hx hj hw.1 hw.2 hJ past (by push_cast; linarith)
      push_cast at this
      linarith
  | look =>
    intro r r' l l' h
    have two : κ ≠ .shut → ∃ F, FanAboveHumpEvenFarArrive G B K c (c b' y) j a F ∧ FanAboveHumpOddFarGood t K c b b' x y (fun w => ((r : ℝ) / 20 * Sz K j ≤ rungsRung c w j ∧ rungsRung c w j ≤ (r' : ℝ) / 20 * Sz K j) ∧ (l : ℝ) / 20 * Gp t K j ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ (l' : ℝ) / 20 * Gp t K j) N a j F := fun hκ => by
      have h' : (hs && fanAboveHumpOddFarStep C g s r r' l l' N (Nh (!S)) true (1, 2, 1) (1, 2, 1) 0) = true := by
        cases κ with
        | shut => exact absurd rfl hκ
        | arrive => exact h
        | free => exact h
      obtain ⟨k0, k1⟩ := (Bool.and_eq_true _ _).mp h'
      obtain ⟨F, p1, g1⟩ := nexth k0 (!a)
      rw [ha'] at g1
      refine ⟨_, fanAboveHumpOddFar_look_plan H (by omega) a p1, fun w hw near m n u n2 m2 J W hJ past => ?_⟩
      rw [noty] at past
      have := fanAboveHumpOddFar_leaf k1 sz g1 near u n2 m2 hy hx hj hw.1 hw.2 hJ past (by push_cast; linarith)
      push_cast at this
      linarith
    cases κ with
    | arrive => exact two (by simp)
    | free =>
      obtain ⟨F', p1, p2⟩ := two (by simp)
      exact ⟨F', fanAboveHumpOddFar_free H (by omega) p1, p2⟩
    | shut => exact absurd h Bool.false_ne_true
  | cut q θ A B ihA ihB =>
    intro r r' l l' h
    cases q with
    | true =>
      obtain ⟨k0, k1⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨F₁, p1, g1⟩ := ihA _ _ _ _ k0
      obtain ⟨F₂, p2, g2⟩ := ihB _ _ _ _ k1
      refine ⟨_, fanAboveHumpOddFar_cut H (by omega) (T := fun w => rungsRung c w j ≤ (θ : ℝ) / 20 * Sz K j) (fun w ν h => ?_) κ p1 p2, fun w hw near m n u n2 m2 J W hJ past => ?_⟩
      · rw [show rungsRung c w j = rungsRung c ν j from h _ (by cases a <;> simp)]
      · split_ifs with e
        · exact g1 w ⟨⟨hw.1.1, e⟩, hw.2⟩ near m n u n2 m2 J W hJ past
        · exact g2 w ⟨⟨(not_le.1 e).le, hw.1.2⟩, hw.2⟩ near m n u n2 m2 J W hJ past
    | false =>
      obtain ⟨k0, k1⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨F₁, p1, g1⟩ := ihA _ _ _ _ k0
      obtain ⟨F₂, p2, g2⟩ := ihB _ _ _ _ k1
      refine ⟨_, fanAboveHumpOddFar_cut H (by omega) (T := fun w => rungsSide c w a j ≤ (θ : ℝ) / 20 * Gp t K j) (fun w ν h => ?_) κ p1 p2, fun w hw near m n u n2 m2 J W hJ past => ?_⟩
      · rw [show rungsSide c w a j = rungsSide c ν a j from h _ (by simp)]
      · split_ifs with e
        · exact g1 w ⟨hw.1, hw.2.1, e⟩ near m n u n2 m2 J W hJ past
        · exact g2 w ⟨hw.1, (not_le.1 e).le, hw.2.2⟩ near m n u n2 m2 J W hJ past

/-- The same for all weights. -/
theorem fanAboveHumpOddFar_step (H : RungsLadder G B K c) (hy : y ≤ K) {j : ℕ} (hx : x ≤ j) (hj : j < y) {C g s : ℤ} (sz : FanAboveHumpOddFarSizes t K j C g s) {κ : FanAboveHumpOddFarMode} {N : Bool → Bool → ℤ} {Nx : Bool → Bool → Bool → Bool → ℤ} {hs : Bool} {Nh : Bool → Bool → Bool → ℤ}
    (next : ∀ z e, FanAboveHumpOddFarWin G B t K c b b' x y .free (Nx z (e == b')) e (j + 1)) (nexth : hs = true → ∀ e, FanAboveHumpOddFarWin G B t K c b b' x y .shut (Nh (e == b')) e (j + 1)) {a : Bool} {T : FanAboveHumpOddFarRule}
    (h : fanAboveHumpOddFarCheck C g s κ N Nx hs Nh (a == b') T 20 75 20 75 = true) : FanAboveHumpOddFarWin G B t K c b b' x y κ N a j := by
  obtain ⟨F, p1, g1⟩ := fanAboveHumpOddFar_rule H hy hx hj sz next nexth rfl T _ _ _ _ h
  refine ⟨F, p1, fun w _ near m n u n2 m2 J W hJ past => g1 w ⟨?_, ?_⟩ near m n u n2 m2 J W hJ past⟩
  · have := near.1 j (by omega)
    push_cast
    constructor <;> linarith [this.1, this.2]
  · have := near.2 a j (by omega)
    push_cast
    constructor <;> linarith [this.1, this.2]

theorem fanAboveHumpOddFar_win_free (H : RungsLadder G B K c) {j : ℕ} (hj : j ≤ K) {N : Bool → Bool → ℤ} {a : Bool} (h : FanAboveHumpOddFarWin G B t K c b b' x y .arrive N a j) : FanAboveHumpOddFarWin G B t K c b b' x y .free N a j :=
  h.imp fun _ k => ⟨fanAboveHumpOddFar_free H hj k.1, k.2⟩

/-! ### The column of `t` -/

/-- **The column of `t`**: over the rung if the robot stands at `t`, then the round trip behind. -/
theorem fanAboveHumpOddFar_base (H : RungsLadder G B K c) (hxy : x ≤ y) (hy : y ≤ K) (hK : K ≤ 2 * y) {N : Bool → Bool → Bool → ℤ}
    (h1 : y < K → ∀ S J : Bool, ∀ o < 2, ∀ k < 3, fanAboveHumpOddFarEx 20 75 (if S then 2 else 0) k + 5 * Rc t (Od o) (decide (0 < k) || J) ≤ N S (Od (k + o + if S then 1 else 0)) J)
    (h2 : y = K → ∀ S J : Bool, ∀ k < 3, (decide (0 < k) || J) = true → fanAboveHumpOddFarEx 20 75 (if S then 4 else 2) k ≤ N S (Od (k + if S then 1 else 0)) J) (a : Bool) :
    FanAboveHumpOddFarWin G B t K c b b' x y .free (N (a == b')) a y := by
  refine ⟨fun w => (if a = b' then rungsRung c w y else 0) + Beh K (rungsRung c w) (rungsSide c w) y, fun l C l1 l2 => ?_, fun w _ near m n u n2 m2 J W hJ past => ?_⟩
  · by_cases hb : a = b'
    · subst hb
      obtain ⟨g, g1, g2, g3⟩ := fanAboveHumpTwo_round_walk H hy (!a)
      rw [Bool.not_not] at g1
      obtain ⟨M, m1, m2, m3⟩ := longRungs_glue l1 g1
      obtain ⟨M', k1, k2, -, k4⟩ := fanAboveHumpEvenFar_cons (H.rung a hy) m1
      refine fanAboveEnd_fixed k1 (fun v hv => ?_) fun w _ => ?_
      · rcases hv with hv | ⟨e, k, q1, q2, rfl⟩
        exacts [k4 _ ((m3 _).2 (Or.inl hv)), k4 _ ((m3 _).2 (Or.inr (g3 e k (by omega) q2)))]
      · beta_reduce
        rw [k2, m2, l2, g2, rungs_rung (c := c) w a y, ite_eq_left rfl]
        linarith
    · obtain rfl : b' = !a := by revert hb; cases a <;> cases b' <;> simp
      obtain ⟨g, g1, g2, g3⟩ := fanAboveHumpTwo_round_walk H hy a
      obtain ⟨M, m1, m2, m3⟩ := longRungs_glue g1 l1
      refine fanAboveEnd_fixed m1 (fun v hv => ?_) fun w _ => ?_
      · rcases hv with hv | ⟨e, k, q1, q2, rfl⟩
        exacts [(m3 _).2 (Or.inr hv), (m3 _).2 (Or.inl (g3 e k (by omega) q2))]
      · beta_reduce
        rw [m2, l2, g2, ite_eq_right hb]
        linarith
  · beta_reduce
    have q := near.1 y hy
    have z0 : (0 : ℝ) ≤ (Sz K y : ℝ) := by
      unfold fanAboveHumpAllSize
      push_cast
      positivity
    have ee : (if a = b' ∧ y = y then 1 else 0) = if (a == b') = true then 1 else 0 := by simp
    rw [ee] at past
    rw [fanAboveHumpEven_cost hy]
    rcases Nat.lt_or_eq_of_le hy with lt | rfl
    · have R := fanAboveHumpEven_right near u n2 m2 hxy a (K - y - 1) y (by omega) le_rfl hK
      have k := h1 lt (a == b') J (m a y % 2) (by omega) (n y) (by have := n2 y; omega)
      rw [fanAboveHumpAll_odd (Nat.mod_mod (m a y) 2), ← hJ, fanAboveHumpAll_odd (show (n y + m a y % 2 + if (a == b') = true then 1 else 0) % 2 = (n y + m a y + if (a == b') = true then 1 else 0) % 2 by omega)] at k
      have k' : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 k
      have k'' := mul_le_mul_of_nonneg_right k' z0
      have l := fanAboveHumpOddFar_link (R := Sz K y) (l := 20) (h := 75) (w := rungsRung c w y) (if (a == b') = true then 2 else 0) (n y) (by push_cast; linarith [q.1]) (by push_cast; linarith [q.2])
      have er : (if a = b' then rungsRung c w y else 0) = (((if (a == b') = true then 2 else 0 : ℤ)) : ℝ) / 2 * rungsRung c w y := by by_cases he : a = b' <;> simp [he]
      rw [er]
      push_cast at k'' l R ⊢
      linear_combination past + l + k'' / 400 + R
    · have mK : m a y = 0 := by
        by_contra h
        have := u.inside.1 a y h
        omega
      have wh := fanAboveHumpAll_whole u
      rw [hJ] at wh
      have k := h2 rfl (a == b') J (n y) (by have := n2 y; omega) wh
      rw [mK, add_zero] at past
      have k' : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 k
      have k'' := mul_le_mul_of_nonneg_right k' z0
      have l := fanAboveHumpOddFar_link (R := Sz y y) (l := 20) (h := 75) (w := rungsRung c w y) (if (a == b') = true then 4 else 2) (n y) (by push_cast; linarith [q.1]) (by push_cast; linarith [q.2])
      have er : (if a = b' then rungsRung c w y else 0) + rungsRung c w y = (((if (a == b') = true then 4 else 2 : ℤ)) : ℝ) / 2 * rungsRung c w y := by
        by_cases he : a = b'
        · simp [he]; ring
        · simp [he]
      rw [fanAboveHumpEven_behind_last, fanAboveHumpEven_ahead_last, er]
      linear_combination past + l + k'' / 400

/-! ### Sizes -/

theorem fanAboveHumpOddFar_grow {M j : ℕ} (hK : K = 2 * M + 1) (hj : j + 1 ≤ M) : FanAboveHumpOddFarSizes t K j 1 2 (if t then 2 else 1) := by
  have e1 : Sz K j = 2 ^ j := by simp only [fanAboveHumpAllSize, show min j (K - j) = j by omega]
  have e2 : Sz K (j + 1) = 2 * 2 ^ j := by simp only [fanAboveHumpAllSize, show min (j + 1) (K - (j + 1)) = j + 1 by omega, pow_succ']
  refine ⟨2 ^ j, by positivity, ?_, ?_, ?_⟩
  · rw [e1]; push_cast; ring
  · rw [e2]; push_cast; ring
  · cases t <;> simp only [fanAboveHumpAllGap, Bool.false_eq_true, ite_false, ite_true] <;> simp only [e1, e2] <;> push_cast <;> ring
theorem fanAboveHumpOddFar_mid {M : ℕ} (hK : K = 2 * M + 1) : FanAboveHumpOddFarSizes t K M 1 1 1 := by
  have e1 : Sz K M = 2 ^ M := by simp only [fanAboveHumpAllSize, show min M (K - M) = M by omega]
  have e2 : Sz K (M + 1) = 2 ^ M := by simp only [fanAboveHumpAllSize, show min (M + 1) (K - (M + 1)) = M by omega]
  refine ⟨2 ^ M, by positivity, ?_, ?_, ?_⟩
  · rw [e1]; push_cast; ring
  · rw [e2]; push_cast; ring
  · cases t <;> simp only [fanAboveHumpAllGap, Bool.false_eq_true, ite_false, ite_true] <;> simp only [e1, e2] <;> push_cast <;> ring
theorem fanAboveHumpOddFar_fall {M j : ℕ} (hK : K = 2 * M + 1) (h1 : M + 1 ≤ j) (h2 : j < K) : FanAboveHumpOddFarSizes t K j 2 1 (if t then 1 else 2) := by
  obtain ⟨i, rfl⟩ : ∃ i, K = j + i + 1 := ⟨K - j - 1, by omega⟩
  have e1 : Sz (j + i + 1) j = 2 * 2 ^ i := by simp only [fanAboveHumpAllSize, show min j (j + i + 1 - j) = i + 1 by omega, pow_succ']
  have e2 : Sz (j + i + 1) (j + 1) = 2 ^ i := by simp only [fanAboveHumpAllSize, show min (j + 1) (j + i + 1 - (j + 1)) = i by omega]
  refine ⟨2 ^ i, by positivity, ?_, ?_, ?_⟩
  · rw [e1]; push_cast; ring
  · rw [e2]; push_cast; ring
  · cases t <;> simp only [fanAboveHumpAllGap, Bool.false_eq_true, ite_false, ite_true] <;> simp only [e1, e2] <;> push_cast <;> ring

local notation "Tb" => fanAboveHumpOddFarTab
local notation "Tr" => fanAboveHumpOddFarTree
local notation "Ck" => fanAboveHumpOddFarCheck

/-- The bounds at `t`: tables `1`, `7`, `14`. -/
theorem fanAboveHumpOddFar_good_base :
    (∀ S J : Bool, ∀ o < 2, ∀ k < 3, fanAboveHumpOddFarEx 20 75 (if S then 2 else 0) k + 5 * Rc true (Od o) (decide (0 < k) || J) ≤ Tb 1 S (Od (k + o + if S then 1 else 0)) J) ∧
    (∀ S J : Bool, ∀ o < 2, ∀ k < 3, fanAboveHumpOddFarEx 20 75 (if S then 2 else 0) k + 5 * Rc true (Od o) (decide (0 < k) || J) ≤ Tb 7 S (Od (k + o + if S then 1 else 0)) J) ∧
    (∀ S J : Bool, ∀ k < 3, (decide (0 < k) || J) = true → fanAboveHumpOddFarEx 20 75 (if S then 4 else 2) k ≤ Tb 7 S (Od (k + if S then 1 else 0)) J) ∧
    ∀ S J : Bool, ∀ o < 2, ∀ k < 3, fanAboveHumpOddFarEx 20 75 (if S then 2 else 0) k + 5 * Rc false (Od o) (decide (0 < k) || J) ≤ Tb 14 S (Od (k + o + if S then 1 else 0)) J := by decide +kernel

/-- Read from the other end, `t` in column `M + 2`: columns `M + 1`, `M`, `M - 1`, and the columns before. -/
theorem fanAboveHumpOddFar_good_near : ∀ S : Bool,
    Ck 2 1 1 .free (Tb 2 S) (fun _ => Tb 1) false (Tb 0) S (Tr 2 S) 20 75 20 75 = true ∧ Ck 2 1 1 .free (Tb 3 S) (fun _ => Tb 1) false (Tb 0) S (Tr 3 S) 20 75 20 75 = true ∧
    Ck 2 1 1 .shut (Tb 4 S) (fun _ => Tb 1) false (Tb 0) S (Tr 4 S) 20 75 20 75 = true ∧ Ck 1 1 1 .free (Tb 5 S) (fun z => if z then Tb 3 else Tb 2) true (Tb 4) S (Tr 5 S) 20 75 20 75 = true ∧
    Ck 1 1 1 .shut (Tb 6 S) (fun z => if z then Tb 3 else Tb 2) true (Tb 4) S (Tr 6 S) 20 75 20 75 = true ∧ Ck 1 2 2 .arrive (Tb 0 S) (fun _ => Tb 5) true (Tb 6) S (Tr 1 S) 20 75 20 75 = true ∧
    Ck 1 2 2 .arrive (Tb 0 S) (fun _ => Tb 0) false (Tb 0) S (Tr 0 S) 20 75 20 75 = true := by decide +kernel
/-- Read from the other end, `t` behind column `M + 2`: the last column before `t`, the one before it, all others of the second half; columns `M`, `M - 1`. -/
theorem fanAboveHumpOddFar_good_far : ∀ S : Bool,
    Ck 2 1 1 .free (Tb 8 S) (fun _ => Tb 7) false (Tb 0) S (Tr 8 S) 20 75 20 75 = true ∧ Ck 2 1 1 .shut (Tb 9 S) (fun _ => Tb 7) false (Tb 0) S (Tr 9 S) 20 75 20 75 = true ∧
    Ck 2 1 1 .free (Tb 10 S) (fun _ => Tb 8) true (Tb 9) S (Tr 14 S) 20 75 20 75 = true ∧ Ck 2 1 1 .shut (Tb 11 S) (fun _ => Tb 8) true (Tb 9) S (Tr 25 S) 20 75 20 75 = true ∧
    Ck 2 1 1 .free (Tb 10 S) (fun _ => Tb 10) true (Tb 11) S (Tr 10 S) 20 75 20 75 = true ∧ Ck 2 1 1 .shut (Tb 11 S) (fun _ => Tb 10) true (Tb 11) S (Tr 11 S) 20 75 20 75 = true ∧
    Ck 1 1 1 .free (Tb 12 S) (fun _ => Tb 10) true (Tb 11) S (Tr 12 S) 20 75 20 75 = true ∧ Ck 1 1 1 .shut (Tb 13 S) (fun _ => Tb 10) true (Tb 11) S (Tr 13 S) 20 75 20 75 = true ∧
    Ck 1 2 2 .arrive (Tb 0 S) (fun _ => Tb 12) true (Tb 13) S (Tr 7 S) 20 75 20 75 = true := by decide +kernel
/-- Read as given, `t` in column `M + 2`: columns `M + 1`, `M`, `M - 1`, `M - 2`, the columns before, and the column of `s`. -/
theorem fanAboveHumpOddFar_good_given : ∀ S : Bool,
    Ck 2 1 2 .free (Tb 15 S) (fun _ => Tb 14) false (Tb 0) S (Tr 15 S) 20 75 20 75 = true ∧ Ck 2 1 2 .shut (Tb 16 S) (fun _ => Tb 14) false (Tb 0) S (Tr 16 S) 20 75 20 75 = true ∧
    Ck 1 1 1 .free (Tb 17 S) (fun _ => Tb 15) true (Tb 16) S (Tr 17 S) 20 75 20 75 = true ∧ Ck 1 1 1 .shut (Tb 18 S) (fun _ => Tb 15) true (Tb 16) S (Tr 18 S) 20 75 20 75 = true ∧
    Ck 1 2 1 .free (Tb 19 S) (fun _ => Tb 17) true (Tb 18) S (Tr 19 S) 20 75 20 75 = true ∧ Ck 1 2 1 .shut (Tb 20 S) (fun _ => Tb 17) true (Tb 18) S (Tr 20 S) 20 75 20 75 = true ∧
    Ck 1 2 1 .arrive (Tb 21 S) (fun _ => Tb 17) true (Tb 18) S (Tr 21 S) 20 75 20 75 = true ∧ Ck 1 2 1 .free (Tb 22 S) (fun _ => Tb 19) true (Tb 20) S (Tr 22 S) 20 75 20 75 = true ∧
    Ck 1 2 1 .arrive (Tb 24 S) (fun _ => Tb 19) true (Tb 20) S (Tr 24 S) 20 75 20 75 = true ∧ Ck 1 2 1 .arrive (Tb 22 S) (fun _ => Tb 22) false (Tb 0) S (Tr 26 S) 20 75 20 75 = true := by decide +kernel
theorem fanAboveHumpOddFar_good_same : Ck 1 2 1 .arrive (Tb 23 true) (fun _ => Tb 19) true (Tb 20) true (Tr 23 true) 20 75 20 75 = true := by decide +kernel
/-- The past at `s` against the start tables. -/
theorem fanAboveHumpOddFar_good_start : (∀ S o J : Bool, Tb 0 S o J = -fanAboveHumpEvenFarPhi true o J) ∧ (∀ S o J : Bool, Tb 22 S o J = -fanAboveHumpEvenFarPhi false o J) ∧
    ∀ S o J : Bool, 5 * fanAboveHumpEvenPast false o J - 400 ≤ -Tb 21 S (!o) J ∧ 5 * fanAboveHumpEvenPast false o J - 400 ≤ -Tb 23 S (!o) J := by decide +kernel

/-! ### Column after column -/

/-- The columns before the middle: a bound that is won at column `J` and passes the check for one growing column is won at every earlier column, also at `s`. -/
theorem fanAboveHumpOddFar_run (H : RungsLadder G B K c) (hy : y ≤ K) {M J : ℕ} (hK : K = 2 * M + 1) (hJ : J ≤ M) (hJy : J < y) {k : ℕ} {T : Bool → FanAboveHumpOddFarRule} (chk : ∀ S, Ck 1 2 (if t then 2 else 1) .arrive (Tb k S) (fun _ => Tb k) false (Tb 0) S (T S) 20 75 20 75 = true)
    (top : ∀ a, FanAboveHumpOddFarWin G B t K c b b' x y .free (Tb k (a == b')) a J) : ∀ d j, j + d + 1 = J → x ≤ j → ∀ a, FanAboveHumpOddFarWin G B t K c b b' x y .arrive (Tb k (a == b')) a j
  | 0, j, hj, hx, a => by
    obtain rfl : J = j + 1 := by omega
    exact fanAboveHumpOddFar_step H hy hx (by omega) (fanAboveHumpOddFar_grow hK hJ) (fun _ e => top e) (fun h => absurd h Bool.false_ne_true) (chk _)
  | d + 1, j, hj, hx, a => fanAboveHumpOddFar_step H hy hx (by omega) (fanAboveHumpOddFar_grow hK (by omega))
      (fun _ e => fanAboveHumpOddFar_win_free H (by omega) (fanAboveHumpOddFar_run H hy hK hJ hJy chk top d (j + 1) (by omega) (by omega) e)) (fun h => absurd h Bool.false_ne_true) (chk _)

/-- Read from the other end: the columns between the middle and `t`, at least two columns before `t`. -/
theorem fanAboveHumpOddFar_second (H : RungsLadder G B K c) (hy : y ≤ K) {M : ℕ} (hK : K = 2 * M + 1) (hx : x ≤ M) : ∀ d j, j + d + 2 = y → M + 1 ≤ j →
    ∀ a, FanAboveHumpOddFarWin G B true K c b b' x y .free (Tb 10 (a == b')) a j ∧ FanAboveHumpOddFarWin G B true K c b b' x y .shut (Tb 11 (a == b')) a j
  | 0, j, hj, hM, a => by
    have B0 : ∀ a, FanAboveHumpOddFarWin G B true K c b b' x y .free (Tb 7 (a == b')) a (j + 1 + 1) := fun a => by
      obtain rfl : y = j + 1 + 1 := by omega
      exact fanAboveHumpOddFar_base H (by omega) hy (by omega) (fun _ => fanAboveHumpOddFar_good_base.2.1) (fun _ => fanAboveHumpOddFar_good_base.2.2.1) a
    have s1 := fanAboveHumpOddFar_fall (t := true) hK (show M + 1 ≤ j + 1 by omega) (by omega)
    have B1 : ∀ a, FanAboveHumpOddFarWin G B true K c b b' x y .free (Tb 8 (a == b')) a (j + 1) := fun a => fanAboveHumpOddFar_step H hy (by omega) (by omega) s1 (fun _ => B0) (fun h => absurd h Bool.false_ne_true) (fanAboveHumpOddFar_good_far _).1
    have B2 : ∀ a, FanAboveHumpOddFarWin G B true K c b b' x y .shut (Tb 9 (a == b')) a (j + 1) := fun a => fanAboveHumpOddFar_step H hy (by omega) (by omega) s1 (fun _ => B0) (fun h => absurd h Bool.false_ne_true) (fanAboveHumpOddFar_good_far _).2.1
    have s0 := fanAboveHumpOddFar_fall (t := true) hK hM (by omega)
    exact ⟨fanAboveHumpOddFar_step H hy (by omega) (by omega) s0 (fun _ => B1) (fun _ => B2) (fanAboveHumpOddFar_good_far _).2.2.1, fanAboveHumpOddFar_step H hy (by omega) (by omega) s0 (fun _ => B1) (fun _ => B2) (fanAboveHumpOddFar_good_far _).2.2.2.1⟩
  | d + 1, j, hj, hM, a => by
    have ih := fanAboveHumpOddFar_second H hy hK hx d (j + 1) (by omega) (by omega)
    have s0 := fanAboveHumpOddFar_fall (t := true) hK hM (by omega)
    exact ⟨fanAboveHumpOddFar_step H hy (by omega) (by omega) s0 (fun _ e => (ih e).1) (fun _ e => (ih e).2) (fanAboveHumpOddFar_good_far _).2.2.2.2.1, fanAboveHumpOddFar_step H hy (by omega) (by omega) s0 (fun _ e => (ih e).1) (fun _ e => (ih e).2) (fanAboveHumpOddFar_good_far _).2.2.2.2.2.1⟩

/-- Read from the other end: the last column before the middle columns. -/
theorem fanAboveHumpOddFar_last (H : RungsLadder G B K c) (hy : y ≤ K) {i : ℕ} (hi : 1 ≤ i) (hK : K = 2 * (i + 1) + 1) (hx : x ≤ i) (far : i + 3 ≤ y) (a : Bool) : FanAboveHumpOddFarWin G B true K c b b' x y .arrive (Tb 0 (a == b')) a i := by
  have s2 := fanAboveHumpOddFar_fall (t := true) hK (le_refl (i + 1 + 1)) (by omega)
  have s1 := fanAboveHumpOddFar_mid (t := true) hK
  have s0 := fanAboveHumpOddFar_grow (t := true) hK (le_refl (i + 1))
  rcases Nat.lt_or_eq_of_le far with lt | e
  · have W := fanAboveHumpOddFar_second (b := b) (b' := b') H hy hK (show x ≤ i + 1 by omega) (y - i - 4) (i + 1 + 1) (by omega) le_rfl
    have B1 : ∀ a, FanAboveHumpOddFarWin G B true K c b b' x y .free (Tb 12 (a == b')) a (i + 1) := fun a => fanAboveHumpOddFar_step H hy (by omega) (by omega) s1 (fun _ e => (W e).1) (fun _ e => (W e).2) (fanAboveHumpOddFar_good_far _).2.2.2.2.2.2.1
    have B2 : ∀ a, FanAboveHumpOddFarWin G B true K c b b' x y .shut (Tb 13 (a == b')) a (i + 1) := fun a => fanAboveHumpOddFar_step H hy (by omega) (by omega) s1 (fun _ e => (W e).1) (fun _ e => (W e).2) (fanAboveHumpOddFar_good_far _).2.2.2.2.2.2.2.1
    exact fanAboveHumpOddFar_step H hy hx (by omega) s0 (fun _ => B1) (fun _ => B2) (fanAboveHumpOddFar_good_far _).2.2.2.2.2.2.2.2
  · obtain rfl : y = i + 1 + 1 + 1 := by omega
    have B0 : ∀ a, FanAboveHumpOddFarWin G B true K c b b' x (i + 1 + 1 + 1) .free (Tb 1 (a == b')) a (i + 1 + 1 + 1) := fun a => fanAboveHumpOddFar_base H (by omega) hy (by omega) (fun _ => fanAboveHumpOddFar_good_base.1) (fun h => absurd h (by omega)) a
    have A : ∀ a, FanAboveHumpOddFarWin G B true K c b b' x (i + 1 + 1 + 1) .free (Tb 2 (a == b')) a (i + 1 + 1) := fun a => fanAboveHumpOddFar_step H hy (by omega) (by omega) s2 (fun _ => B0) (fun h => absurd h Bool.false_ne_true) (fanAboveHumpOddFar_good_near _).1
    have A' : ∀ a, FanAboveHumpOddFarWin G B true K c b b' x (i + 1 + 1 + 1) .free (Tb 3 (a == b')) a (i + 1 + 1) := fun a => fanAboveHumpOddFar_step H hy (by omega) (by omega) s2 (fun _ => B0) (fun h => absurd h Bool.false_ne_true) (fanAboveHumpOddFar_good_near _).2.1
    have A'' : ∀ a, FanAboveHumpOddFarWin G B true K c b b' x (i + 1 + 1 + 1) .shut (Tb 4 (a == b')) a (i + 1 + 1) := fun a => fanAboveHumpOddFar_step H hy (by omega) (by omega) s2 (fun _ => B0) (fun h => absurd h Bool.false_ne_true) (fanAboveHumpOddFar_good_near _).2.2.1
    have both : ∀ z e, FanAboveHumpOddFarWin G B true K c b b' x (i + 1 + 1 + 1) .free ((fun z : Bool => if z then Tb 3 else Tb 2) z (e == b')) e (i + 1 + 1) := fun z e => by
      cases z
      exacts [A e, A' e]
    have B1 : ∀ a, FanAboveHumpOddFarWin G B true K c b b' x (i + 1 + 1 + 1) .free (Tb 5 (a == b')) a (i + 1) := fun a => fanAboveHumpOddFar_step H hy (by omega) (by omega) s1 both (fun _ => A'') (fanAboveHumpOddFar_good_near _).2.2.2.1
    have B2 : ∀ a, FanAboveHumpOddFarWin G B true K c b b' x (i + 1 + 1 + 1) .shut (Tb 6 (a == b')) a (i + 1) := fun a => fanAboveHumpOddFar_step H hy (by omega) (by omega) s1 both (fun _ => A'') (fanAboveHumpOddFar_good_near _).2.2.2.2.1
    exact fanAboveHumpOddFar_step H hy hx (by omega) s0 (fun _ => B1) (fun _ => B2) (fanAboveHumpOddFar_good_near _).2.2.2.2.2.1

/-- **Read from the other end**, `s` before and `t` behind the two middle columns. -/
theorem fanAboveHumpOddFar_turned (H : RungsLadder G B K c) (hy : y ≤ K) {M : ℕ} (hM : 2 ≤ M) (hK : K = 2 * M + 1) (hx : x + 1 ≤ M) (far : M + 2 ≤ y) (a : Bool) : FanAboveHumpOddFarWin G B true K c b b' x y .arrive (Tb 0 (a == b')) a x := by
  obtain ⟨i, rfl⟩ : ∃ i, M = i + 1 := ⟨M - 1, by omega⟩
  have L := fun a => fanAboveHumpOddFar_last (b := b) (b' := b') H hy (show 1 ≤ i by omega) hK (show x ≤ i by omega) (by omega) a
  rcases Nat.lt_or_eq_of_le (show x ≤ i by omega) with lt | rfl
  · exact fanAboveHumpOddFar_run (t := true) (k := 0) (T := Tr 0) H hy hK (show i ≤ i + 1 by omega) (by omega) (fun S => (fanAboveHumpOddFar_good_near S).2.2.2.2.2.2) (fun a => fanAboveHumpOddFar_win_free H (by omega) (L a)) (i - x - 1) x (by omega) le_rfl a
  · exact L a

/-- **Read as given**, `t` in the first column behind the two middle columns; the start table is `21` (`s` in the last column before them), `23` (`s` one column before, on the side of `t`), `24` (`s` in column `0`) or `22`. -/
theorem fanAboveHumpOddFar_given (H : RungsLadder G B K c) {i : ℕ} (hK : K = 2 * (i + 1 + 1) + 1) (hy : i + 1 + 1 + 1 + 1 ≤ K) :
    (x = i + 1 → ∀ a, FanAboveHumpOddFarWin G B false K c b b' x (i + 1 + 1 + 1 + 1) .arrive (Tb 21 (a == b')) a x) ∧ (x = i → ∀ a, FanAboveHumpOddFarWin G B false K c b b' x (i + 1 + 1 + 1 + 1) .arrive (Tb 24 (a == b')) a x) ∧
    (x = i → FanAboveHumpOddFarWin G B false K c b' b' x (i + 1 + 1 + 1 + 1) .arrive (Tb 23 true) b' x) ∧ (x < i → ∀ a, FanAboveHumpOddFarWin G B false K c b b' x (i + 1 + 1 + 1 + 1) .arrive (Tb 22 (a == b')) a x) := by
  have s3 := fanAboveHumpOddFar_fall (t := false) hK (le_refl (i + 1 + 1 + 1)) (by omega)
  have s2 := fanAboveHumpOddFar_mid (t := false) hK
  have s1 := fanAboveHumpOddFar_grow (t := false) hK (le_refl (i + 1 + 1))
  have s0 := fanAboveHumpOddFar_grow (t := false) (j := i) hK (by omega)
  have B0 : x ≤ i + 1 → ∀ b a, FanAboveHumpOddFarWin G B false K c b b' x (i + 1 + 1 + 1 + 1) .free (Tb 14 (a == b')) a (i + 1 + 1 + 1 + 1) := fun hx b a => fanAboveHumpOddFar_base H (by omega) hy (by omega) (fun _ => fanAboveHumpOddFar_good_base.2.2.2) (fun h => absurd h (by omega)) a
  have B1 : x ≤ i + 1 → ∀ b a, FanAboveHumpOddFarWin G B false K c b b' x (i + 1 + 1 + 1 + 1) .free (Tb 15 (a == b')) a (i + 1 + 1 + 1) := fun hx b a => fanAboveHumpOddFar_step H hy (by omega) (by omega) s3 (fun _ => B0 hx b) (fun h => absurd h Bool.false_ne_true) (fanAboveHumpOddFar_good_given _).1
  have B2 : x ≤ i + 1 → ∀ b a, FanAboveHumpOddFarWin G B false K c b b' x (i + 1 + 1 + 1 + 1) .shut (Tb 16 (a == b')) a (i + 1 + 1 + 1) := fun hx b a => fanAboveHumpOddFar_step H hy (by omega) (by omega) s3 (fun _ => B0 hx b) (fun h => absurd h Bool.false_ne_true) (fanAboveHumpOddFar_good_given _).2.1
  have C1 : x ≤ i + 1 → ∀ b a, FanAboveHumpOddFarWin G B false K c b b' x (i + 1 + 1 + 1 + 1) .free (Tb 17 (a == b')) a (i + 1 + 1) := fun hx b a => fanAboveHumpOddFar_step H hy (by omega) (by omega) s2 (fun _ => B1 hx b) (fun _ => B2 hx b) (fanAboveHumpOddFar_good_given _).2.2.1
  have C2 : x ≤ i + 1 → ∀ b a, FanAboveHumpOddFarWin G B false K c b b' x (i + 1 + 1 + 1 + 1) .shut (Tb 18 (a == b')) a (i + 1 + 1) := fun hx b a => fanAboveHumpOddFar_step H hy (by omega) (by omega) s2 (fun _ => B1 hx b) (fun _ => B2 hx b) (fanAboveHumpOddFar_good_given _).2.2.2.1
  have D1 : x ≤ i + 1 → ∀ b a, FanAboveHumpOddFarWin G B false K c b b' x (i + 1 + 1 + 1 + 1) .free (Tb 19 (a == b')) a (i + 1) := fun hx b a => fanAboveHumpOddFar_step H hy hx (by omega) s1 (fun _ => C1 hx b) (fun _ => C2 hx b) (fanAboveHumpOddFar_good_given _).2.2.2.2.1
  have D2 : x ≤ i + 1 → ∀ b a, FanAboveHumpOddFarWin G B false K c b b' x (i + 1 + 1 + 1 + 1) .shut (Tb 20 (a == b')) a (i + 1) := fun hx b a => fanAboveHumpOddFar_step H hy hx (by omega) s1 (fun _ => C1 hx b) (fun _ => C2 hx b) (fanAboveHumpOddFar_good_given _).2.2.2.2.2.1
  refine ⟨fun e a => ?_, fun e a => ?_, fun e => ?_, fun lt a => ?_⟩
  · subst e
    exact fanAboveHumpOddFar_step H hy le_rfl (by omega) s1 (fun _ => C1 le_rfl b) (fun _ => C2 le_rfl b) (fanAboveHumpOddFar_good_given _).2.2.2.2.2.2.1
  · subst e
    exact fanAboveHumpOddFar_step H hy le_rfl (by omega) s0 (fun _ => D1 (by omega) b) (fun _ => D2 (by omega) b) (fanAboveHumpOddFar_good_given _).2.2.2.2.2.2.2.2.1
  · subst e
    exact fanAboveHumpOddFar_step H hy le_rfl (by omega) s0 (fun _ => D1 (by omega) b') (fun _ => D2 (by omega) b') (by rw [beq_self_eq_true]; exact fanAboveHumpOddFar_good_same)
  · have E : ∀ a, FanAboveHumpOddFarWin G B false K c b b' x (i + 1 + 1 + 1 + 1) .free (Tb 22 (a == b')) a i := fun a => fanAboveHumpOddFar_step H hy lt.le (by omega) s0 (fun _ => D1 (by omega) b) (fun _ => D2 (by omega) b) (fanAboveHumpOddFar_good_given _).2.2.2.2.2.2.2.1
    exact fanAboveHumpOddFar_run (t := false) (k := 22) (T := Tr 26) H hy hK (show i ≤ i + 1 + 1 by omega) (by omega) (fun S => (fanAboveHumpOddFar_good_given S).2.2.2.2.2.2.2.2.2) E (i - x - 1) x (by omega) le_rfl a

/-! ### The column of `s` -/

/-- **The past at `s`**, the left loop counted as the rung, is within the bound `N`. -/
def FanAboveHumpOddFarStart (t : Bool) (K : ℕ) (c : Bool → ℕ → V) (b b' : Bool) (x y : ℕ) (N : Bool → Bool → ℤ) : Prop :=
  ∀ w, FanAboveHumpAllNear t K c w → ∀ m n, FanAboveHumpUse K (b, x) (b', y) m n → (∀ i, n i ≤ 2) → (∀ a j, m a j ≤ 2) → ∃ J, St m n x = (decide (0 < n x) || J) ∧
    Bef (rungsRung c w) (rungsSide c w) x - rungsRung c w x + (N (Od (n x + m b x)) J : ℝ) * (Sz K x : ℝ) / 400 ≤ 39 / 20 * fanAboveHumpEvenGone c w m n x

theorem fanAboveHumpOddFar_start_any (hxy : x < y) (hx : 2 * x ≤ K) {N : Bool → Bool → ℤ} (hN : ∀ o J, N o J = -fanAboveHumpEvenFarPhi t o J) : FanAboveHumpOddFarStart t K c b b' x y N := fun w near m n u n2 m2 => by
  obtain ⟨J, h1, h2⟩ := fanAboveHumpEvenFar_start_past near u n2 m2 hxy hx
  refine ⟨J, h1, ?_⟩
  rw [hN, show Sz K x = 2 ^ x by simp only [fanAboveHumpAllSize, show min x (K - x) = x by omega]]
  push_cast
  linarith

theorem fanAboveHumpOddFar_start_later (hxy : x < y) (h0 : x ≠ 0) (hx : 2 * x ≤ K) {N : Bool → Bool → ℤ} (hN : ∀ o J, 5 * fanAboveHumpEvenPast t o J - 400 ≤ -N (!o) J) : FanAboveHumpOddFarStart t K c b b' x y N := fun w near m n u n2 m2 => by
  obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 := ⟨x - 1, by omega⟩
  have p := fanAboveHumpEven_past near u n2 m2 hxy.le hx i (by omega)
  have r := (near.1 (i + 1) (by omega)).1
  have g0 := fanAboveHumpAll_gap_par u i
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at g0
  have h1 := fanAboveHumpAll_par u b i
  rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega)] at h1
  have e : m b i % 2 = m false i % 2 := by cases b <;> omega
  have flip : Od (n (i + 1) + m b (i + 1)) = !Od (m false i) := by
    unfold fanAboveHumpAllOdd
    rcases Nat.mod_two_eq_zero_or_one (m false i) with q | q
    · simp [q, show (n (i + 1) + m b (i + 1)) % 2 = 1 by omega]
    · simp [q, show (n (i + 1) + m b (i + 1)) % 2 = 0 by omega]
  refine ⟨_, fanAboveHumpEven_join _ _ _ _, ?_⟩
  rw [flip]
  have k : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 (hN (Od (m false i)) (fanAboveHumpAllJoin (St m n i) 0 (m false i) (m true i)))
  have z0 : (0 : ℝ) ≤ (Sz K (i + 1) : ℝ) := by
    unfold fanAboveHumpAllSize
    push_cast
    positivity
  have k' := mul_le_mul_of_nonneg_right k z0
  push_cast at p k'
  linear_combination p + r + k' / 400

theorem fanAboveHumpOddFar_start_zero (hy : 0 < y) {N : Bool → Bool → ℤ} (hN : N true false = 0) : FanAboveHumpOddFarStart t K c b b' 0 y N := fun w _ m n u _ _ => by
  refine ⟨false, (Bool.or_false _).symm, ?_⟩
  have e0 : (n 0 + m b 0) % 2 = 1 := by
    have h := Nat.even_iff.1 (u.even (b, 0))
    simp only [fanStatesDeg, Prod.mk.injEq, ite_true] at h
    rw [ite_eq_right (by omega)] at h
    omega
  rw [show Od (n 0 + m b 0) = true from decide_eq_true e0, hN, show Bef (rungsRung c w) (rungsSide c w) 0 = rungsRung c w 0 by simp [fanAboveHumpTwoBefore], show fanAboveHumpEvenGone c w m n 0 = 0 by simp [fanAboveHumpEvenGone]]
  norm_num

/-! ### The plans -/

variable [DecidableEq V]

/-- **From a rule that wins at `s` to a plan.** -/
theorem fanAboveHumpOddFar_modes (H : RungsLadder G B K c) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpAllNear t K c w) (hxy : x < y) (hy : y ≤ K) {N : Bool → Bool → ℤ}
    (win : FanAboveHumpOddFarWin G B t K c b b' x y .arrive N b x) (start : FanAboveHumpOddFarStart t K c b b' x y N) : ∃ W, ModesPlan G Ok B (c b x) (c b' y) (39 / 20) W := by
  obtain ⟨F, p1, g1⟩ := win
  refine fanAboveHumpEqual_modes (fanAboveHumpEvenFar_from_start H (by omega) b p1) (fun v hv => hv) fun w hw Q hQ => ?_
  obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H (show x ≤ K by omega) hy hQ
  obtain ⟨J, q1, q2⟩ := start w (h w hw) m n u n2 m2
  have R := g1 w trivial (h w hw) m n u n2 m2 J _ q1 (by rw [ite_eq_right (by omega), add_zero]; exact q2)
  linarith [mul_le_mul_of_nonneg_left (hc w (nn w hw)) (show (0 : ℝ) ≤ 39 / 20 by norm_num)]

/-- The pairs that are settled here, by the length `n`: `s` behind and `t` before the middle columns, or `t` in the first column behind them and `s` before them, except `s` two columns before them, not in column `0`, on the other side. -/
def FanAboveHumpOddFarDone (n : ℕ) (b b' : Bool) (x y : ℕ) : Prop := (n + 3 ≤ 2 * x ∧ 2 * y + 3 ≤ n) ∨ (2 * x + 3 ≤ n ∧ 2 * y = n + 3 ∧ (2 * x + 5 = n → x = 0 ∨ b = b'))

/-- **The plan**, odd length at least `5`. -/
theorem fanAboveHumpOddFar_plan (H : RungsLadder G B K c) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpAllNear false K c w) (h5 : 5 ≤ K) (odd : K % 2 = 1) (hx : x ≤ K) (hy : y ≤ K) (done : FanAboveHumpOddFarDone K b b' x y) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) (39 / 20) W := by
  rcases done with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨x', rfl, hx'⟩ : ∃ x', x = K - x' ∧ x' ≤ K := ⟨K - x, by omega, by omega⟩
    obtain ⟨y', rfl, hy'⟩ : ∃ y', y = K - y' ∧ y' ≤ K := ⟨K - y, by omega, by omega⟩
    have R := fanAboveHumpOddFar_modes (c := fun a j => c a (K - j)) (b := b) (b' := b') (x := x') (y := y') H.turn nn (fun w hw => fanAboveHumpAll_near_turn (h w hw)) (show x' < y' by omega) hy' (fanAboveHumpOddFar_turned H.turn hy' (M := K / 2) (by omega) (by omega) (by omega) (by omega) b)
      (fanAboveHumpOddFar_start_any (by omega) (by omega) (fanAboveHumpOddFar_good_start.1 _))
    exact R
  · obtain ⟨i, hi⟩ : ∃ i, K = 2 * (i + 1 + 1) + 1 := ⟨K / 2 - 2, by omega⟩
    obtain rfl : y = i + 1 + 1 + 1 + 1 := by omega
    obtain ⟨w1, w2, w3, w4⟩ := fanAboveHumpOddFar_given (b := b) (b' := b') (x := x) H hi hy
    rcases Nat.lt_trichotomy x i with lt | e | gt
    · exact fanAboveHumpOddFar_modes H nn h (by omega) hy (w4 lt b) (fanAboveHumpOddFar_start_any (by omega) (by omega) (fanAboveHumpOddFar_good_start.2.1 _))
    · by_cases x0 : x = 0
      · have w2' := w2 e b
        subst x0
        exact fanAboveHumpOddFar_modes H nn h (by omega) hy w2' (fanAboveHumpOddFar_start_zero (by omega) rfl)
      · obtain rfl : b = b' := (h3 (by omega)).resolve_left x0
        exact fanAboveHumpOddFar_modes H nn h (by omega) hy (w3 e) (fanAboveHumpOddFar_start_later (by omega) x0 (by omega) fun o J => (fanAboveHumpOddFar_good_start.2.2 true o J).2)
    · have e : x = i + 1 := by omega
      exact fanAboveHumpOddFar_modes H nn h (by omega) hy (w1 e b) (fanAboveHumpOddFar_start_later (by omega) (by omega) (by omega) fun o J => (fanAboveHumpOddFar_good_start.2.2 _ o J).1)

/-- **Full-size links, odd `n ≥ 5`, the pairs `FanAboveHumpOddFarDone`**: ratio at most `39/20` for all `1 ≤ ϑ ≤ 15/4`. -/
theorem fanAboveHumpOddFar_start {n : ℕ} (hn : 5 ≤ n) (odd : n % 2 = 1) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (done : FanAboveHumpOddFarDone n b b' x y) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 :=
  fanAboveHumpCross_ratio h1 h2 b b' hx hy (fun e => by rw [Prod.mk.injEq] at e; unfold FanAboveHumpOddFarDone at done; omega) fun _ _ _ _ H nn near => fanAboveHumpOddFar_plan H nn near hn odd hx hy done

/-- **What was open before** (hub task #8056, item 1): odd `n ≥ 5`, `s` and `t` in different halves, neither in a middle column. -/
def FanAboveHumpOddFarOld (n x y : ℕ) : Prop := 5 ≤ n ∧ n % 2 = 1 ∧ x ≤ n ∧ y ≤ n ∧ ((2 * x < n ∧ n < 2 * y) ∨ (2 * y < n ∧ n < 2 * x)) ∧ ¬(2 * x + 1 = n ∨ 2 * x = n + 1 ∨ 2 * y + 1 = n ∨ 2 * y = n + 1)
/-- **What is still open**: `s` before and `t` behind the middle columns, `t` not in the first column behind them, or there with `s` on the other side two columns before the middle columns and not in column `0`. -/
def FanAboveHumpOddFarLeft (n : ℕ) (b b' : Bool) (x y : ℕ) : Prop := 5 ≤ n ∧ n % 2 = 1 ∧ y ≤ n ∧ 2 * x + 3 ≤ n ∧ (n + 5 ≤ 2 * y ∨ (2 * y = n + 3 ∧ 2 * x + 5 = n ∧ x ≠ 0 ∧ b ≠ b'))

/-- **The rest is contained in the old rest, and what it leaves out is settled.** -/
theorem fanAboveHumpOddFar_rest {n : ℕ} {b b' : Bool} {x y : ℕ} : (FanAboveHumpOddFarLeft n b b' x y → FanAboveHumpOddFarOld n x y) ∧ (FanAboveHumpOddFarOld n x y → ¬FanAboveHumpOddFarLeft n b b' x y → FanAboveHumpOddFarDone n b b' x y) := by
  unfold FanAboveHumpOddFarLeft FanAboveHumpOddFarOld FanAboveHumpOddFarDone
  by_cases hb : b = b' <;> simp only [hb, ne_eq, not_true_eq_false, not_false_eq_true, or_true, or_false, and_false, and_true, implies_true] <;> omega

/-- **Together with `fanAboveHumpCross_odd`: odd `n ≥ 5`, `s` and `t` in different halves, outside `FanAboveHumpOddFarLeft`.** -/
theorem fanAboveHumpOddFar_halves {n : ℕ} (hn : 5 ≤ n) (odd : n % 2 = 1) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (halves : (2 * x < n ∧ n < 2 * y) ∨ (2 * y < n ∧ n < 2 * x)) (rest : ¬FanAboveHumpOddFarLeft n b b' x y) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 := by
  by_cases mid : 2 * x + 1 = n ∨ 2 * x = n + 1 ∨ 2 * y + 1 = n ∨ 2 * y = n + 1
  · exact fanAboveHumpCross_odd hn odd h1 h2 b b' hx hy halves mid
  · exact fanAboveHumpOddFar_start hn odd h1 h2 b b' hx hy (fanAboveHumpOddFar_rest.2 ⟨hn, odd, hx, hy, halves, mid⟩ rest)

/-- The same as `min ϑ 2 - 1/20`, for `2 < ϑ < 941/251`, where row E2 is open. -/
theorem fanAboveHumpOddFar_halves_below {n : ℕ} (hn : 5 ≤ n) (odd : n % 2 = 1) {θ : ℝ} (h1 : 2 < θ) (h2 : θ < 941 / 251) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (halves : (2 * x < n ∧ n < 2 * y) ∨ (2 * y < n ∧ n < 2 * x)) (rest : ¬FanAboveHumpOddFarLeft n b b' x y) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ min θ 2 - 1 / 20 := by
  obtain ⟨I, c, H, hv, h0, e1, e2, g1, g2, -, k⟩ := fanAboveHumpOddFar_halves hn odd (by linarith) (by linarith) b b' hx hy halves rest
  refine ⟨I, c, H, hv, h0, e1, e2, g1, g2, fun J hJ => ⟨(k J hJ).1, (k J hJ).2.trans ?_⟩⟩
  rw [min_eq_right h1.le]; norm_num

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpOddFar
