module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpLong
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ min(j, n - j)`: one walk with ratio `39/20` for all `n ≥ 3` if `s` and `t` are in the same half (not opposite in the middle column), and the last pair for `n = 3`, for all `ϑ ≤ 15/4`

Hub task #7995 (continues `EstimatesFanAboveHumpLong`, #7949), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task is proved**: the pair left out for `n = 3` has a rule, so `n = 3` is closed for all pairs (Result 1).
**Item (2)** (full-size links, all `n`, one constant below `2`) **is proved for a part of the pairs only**: `s` and `t` in the same half of the ladder and not opposite each other in the middle column (Result 2).  This part is by an argument for all `n ≥ 3` at once, not by a table for each `n`.  The other pairs stay open for `n ≥ 4`.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  The size of column `i` and of gap `i` is `2 ^ min(i, n - i)`.  All lower ends are equal to the sizes, upper ends are `ϑ` times the lower ends, `1 ≤ ϑ ≤ 15/4`, and `s ≠ t`.

1. `fanAboveHumpAll_three`: `n = 3`, **all** pairs `s ≠ t`: ratio at most `199/100`.  New is `s` in column `0` and `t` in column `3` on the other side.
2. `fanAboveHumpAll_half`: **all `n ≥ 3`**, `s` and `t` in columns `x`, `y` with `2x, 2y ≥ n` or `2x, 2y ≤ n`, except `x = y = n/2`: ratio at most `39/20`.  The plan is **one walk that does not look at the weights** and does not depend on `ϑ`.  For `2 < ϑ < 941/251` the bound is `min(ϑ, 2) - 1/20` (`fanAboveHumpAll_half_below`).
3. `fanAboveHumpAll_plan`: the same for each block that is such a ladder, with weights between the size and `15/4` times the size.

## The rules

*Result 2.*  Take `x ≤ y` and `2x ≥ n`; the other cases are the same walk backwards, or the ladder read from its other end.
From `s = (b, x)` the robot walks along its side to column `0`, over rung `0`, and back on the other side to `(!b, x)`.
Then it passes each gap up to column `y` once and crosses each rung strictly between the columns `x` and `y` (the zigzag).
From column `y` it walks to column `n`, over the last rung and back to column `y`, and crosses rung `y` if `t` is on the other side.  If `y = n` it crosses the last rung once or twice.  If `x = y < n` it makes both loops and crosses rung `x` between them.
Example: `n = 4`, `s = (b, 2)`, `t = (!b, 4)`: `(b, 2)`, `(b, 1)`, `(b, 0)`, `(!b, 0)`, `(!b, 1)`, `(!b, 2)`, `(!b, 3)`, `(b, 3)`, `(b, 4)`, `(!b, 4)`.

*Result 1.*  `s = (b, 0)`, `t = (!b, 3)`: the robot walks `(b, 1)`, `(b, 0)`, `(!b, 0)`, `(!b, 1)`.  Let `u` be the side link of gap `0` on the side `b` and `v` that of gap `1` on the side `!b`.
If `u + v ≤ 15/2` it goes on to `(!b, 2)`, `(b, 2)`, `(b, 3)`; if not, to `(b, 1)`, `(b, 2)`, with at most two more tests.  The tree is `fanAboveHumpAllThree`; it is a tree in the sense of `EstimatesFanAboveHumpLong`.

## Proof of Result 2

*One link* (`fanAboveHumpAllPay`, `fanAboveHumpAll_link`).  A link of size `S` that the walk uses `p` times and a tour `k` times adds at most `S/80` times an integer to `walk - 39/20 · tour`, for each weight in `[S, 15/4 · S]`.
*The tours.*  `fanAboveHump_use` gives the passages of a tour: at most two of each link, the right parities, connected.  Read the tour from column `0` on.  The state at column `i` is the parity of its passages of gap `i`, and whether its part up to column `i` joins the two sides (`fanAboveHumpAllState`).
If it does not, both side links of gap `i` are used (`fanAboveHumpAll_fine`); at the last column it does (`fanAboveHumpAll_whole`).
*The bounds.*  The excess is at most (a number for the state) times (the size of the column): `fanAboveHumpAllLeft` for the part up to column `i` in the left loop, `fanAboveHumpAllZig` and `fanAboveHumpAllRight` for the part behind column `i` in the zigzag and in the right loop.  From one column to the next the size doubles, stays or halves.
So each step is one of finitely many inequalities between integers, the same for all `n` (`fanAboveHumpAll_left_step` and the nine theorems after it, `decide +kernel`).  Induction over the columns gives an excess of at most `0` (`fanAboveHumpAll_total`, `fanAboveHumpAll_total_ring`).
For `x = y = n/2` the last inequality fails with these numbers.

## By computation (no theorem rests on this)

Local Python, about 28 CPU-minutes by estimate (the task allows 30; not all runs were timed): the tree for `n = 3`, the numbers of the bounds, and searches for the pairs that stay open.
The proofs use only that the tree and the numbers pass the checks, which the kernel evaluates.

* `s`, `t` opposite each other in the middle column: the walk of Result 2 has a positive excess for `n = 2, 4, 6`, so there it does not have the ratio `39/20` nor `199/100`.
* `s`, `t` in different halves: games on parts of the ladder with few weights for each link gave no hint of a lower bound `2`, but such grids give lower estimates only, and no rule was found.

## Status

"Ladder" means `RungsLadder`; "passages" means `FanAboveHumpUse`; "plan" means `ModesPlan`; "same half" means `n ≤ 2x, 2y` or `2x, 2y ≤ n`; "not the middle" means not (`x = y` and `2x = n`).

| source | Lean | status |
|---|---|---|
| (none) excess of a link, sizes, bounds, states | `fanAboveHumpAllPay`, `…Size`, `…Gap`, `…Left`, `…Right`, `…Zig`, `…Odd`, `…Join`, `…Fine`, `…Up`, `…Down`, `…State` | DEFINED |
| (none) the finite steps | `fanAboveHumpAll_left_step`, `…_left_base`, `…_left_zig`, `…_left_right`, `…_left_last`, `…_zig_step`, `…_zig_right`, `…_zig_last`, `…_right_step`, `…_right_last` | PROVED (finite checks by the kernel) |
| (none) small facts | `fanAboveHumpAll_join_comm`, `…_state_succ`, `…_odd`, `…_sum_succ`, `…_turn_succ` | PROVED (no hypotheses; equal parities for `…_odd`; `x ≤ i` for `…_turn_succ`) |
| (none) sizes of neighbouring columns | `fanAboveHumpAll_sizes` | PROVED (hypothesis: `i < K`) |
| (none) a set that separates the sides | `fanAboveHumpAll_apart` | PROVED (hypothesis: the sides are not joined up to column `i`) |
| (none) joined at the end; one piece; parities | `fanAboveHumpAll_whole`, `…_fine`, `…_par`, `…_gap_par` | PROVED (hypotheses: passages; for `…_fine` also `i < K`) |
| (none) the walk and the excess | `fanAboveHumpAllTurn`, `…Side`, `…Meet`, `…Rung`, `…Ring`, `…Sum` | DEFINED |
| (none) values of its passages | `fanAboveHumpAll_side_one`, `…_side_on`, `…_side_off`, `…_side_in`, `…_side_two`, `…_rung_two`, `…_ring_two` | PROVED (hypotheses: position of the gap; for `…_side_in` the link is used; none for the last three) |
| (none) left loop | `fanAboveHumpAll_left` | PROVED (hypotheses: passages, at most two of each link, `x ≤ y`, `x ≤ K ≤ 2x`, `3 ≤ K`, the walk makes the left loop, `i + 1 < x`) |
| (none) right loop | `fanAboveHumpAll_right` | PROVED (hypotheses: passages, at most two of each link, `x ≤ y`, `K ≤ 2x`, the walk makes the right loop, `y ≤ i < K`) |
| (none) zigzag | `fanAboveHumpAll_zig` | PROVED (hypotheses: passages, at most two of each link, `y ≤ K ≤ 2x`, `x ≤ i < y`) |
| (none) the excess is at most `0` | `fanAboveHumpAll_total`, `fanAboveHumpAll_total_ring` | PROVED (hypotheses: passages, at most two of each link, `3 ≤ K`; `x < y ≤ K ≤ 2x` for the first; `x = y ≤ K < 2x` and different sides for the second) |
| (none) the walk is a tour | `fanAboveHumpAll_all`, `fanAboveHumpAll_walk`, `fanAboveHumpAll_walk_ring` | PROVED (hypotheses: the set does not separate a column or a gap; `0 < x < y ≤ K`; `0 < x ≤ K`) |
| (none) one link; the price | `fanAboveHumpAll_link`, `fanAboveHumpAll_price` | PROVED (hypotheses: weights in `[size, 15/4 size]`, at most two passages of each link; for the second also excess at most `0`) |
| (none) weights near the sizes | `FanAboveHumpAllNear` | DEFINED |
| (none) backwards; from the other end | `fanAboveHumpAll_swap`, `fanAboveHumpAll_near_turn` | PROVED (hypotheses: passages; weights near the sizes) |
| (none) one walk for all weights; its plan | `fanAboveHumpAll_late`, `fanAboveHumpAll_plan_late` | PROVED (hypotheses: `3 ≤ K`, `x, y ≤ K ≤ 2x, 2y`, two different nodes, not the middle; for the second also ladder, weights `≥ 0` and near the sizes) |
| (none) **the plan** (Result 3) | `fanAboveHumpAll_plan` | PROVED (hypotheses: ladder, weights `≥ 0` and near the sizes, `3 ≤ K`, `x, y ≤ K`, same half, two different nodes, not the middle) |
| (none) **full-size links, all `n ≥ 3`** (item (2), a part) | `fanAboveHumpAll_half` | PROVED (hypotheses: `3 ≤ n`, `1 ≤ θ ≤ 15/4`, `x, y ≤ n`, same half, two different nodes, not the middle) |
| (none) the same as `min θ 2 - 1/20` | `fanAboveHumpAll_half_below` | PROVED (hypotheses: `3 ≤ n`, `2 < θ < 941/251`, `x, y ≤ n`, same half, two different nodes, not the middle) |
| (none) the tree for the last pair, `n = 3` | `fanAboveHumpAllThree` | DEFINED |
| (none) it passes the check | `fanAboveHumpAll_three_ok` | PROVED (finite check by the kernel) |
| (none) **`n = 3`, all pairs** (item (1)) | `fanAboveHumpAll_three` | PROVED (hypotheses: `1 ≤ θ ≤ 15/4`, `x, y ≤ 3`, two different nodes) |
| (none) full-size links, `n ≥ 4`, different halves (rest of item (2)) | none | NOT STATED: no rule, no lower bound for `ϑ > 5997/1990` |
| (none) full-size links, even `n ≥ 4`, opposite nodes of the middle column (rest of item (2)) | none | NOT STATED: no rule, no lower bound for `ϑ > 5997/1990` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Full-size links, `n ≥ 4`, `s` and `t` in different halves** (one column `< n/2`, the other `> n/2`), `5997/1990 < ϑ < 941/251`: no rule and no lower bound.
2. **Full-size links, even `n ≥ 4`, `s` and `t` opposite each other in the middle column**, `5997/1990 < ϑ < 941/251`: no rule and no lower bound.
3. **A lower bound for every rule** at some `ϑ < 941/251`.
4. **Side links shorter than the size** for `n ≥ 3`, below `1990/5997 ϑ` times the size, or at all for `ϑ > 5997/1990`; for `n = 2` the configuration left out in `EstimatesFanAboveHumpLong`; two short side links in the same gap; rungs with other lower ends than the sizes.
5. `ϑ > 15/4`.
6. **Factors other than `2`** (`q ^ min(j, n - j)`, `q ≠ 2`).
7. The case `s = t`, and the ladder with one column (`n = 0`).
8. The constants `39/20` and `199/100` are not optimised.
9. The growing ladder; graphs that are not ladders; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpAll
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAbove
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHump
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLook
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpTwo
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpShort
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEqual
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLong

/-! ### `n = 3` -/

/-- The tree for `n = 3`, `s` in column `0`, `t` in column `3` on the other side, with the passages of the tours. -/
def fanAboveHumpAllThree : List FanAboveHumpLongRow := [
  ((false, 0), (true, 3), [1011100121, 1012011101, 1011120101, 1210011101, 121011101, 1011101012, 2101011101, 1011102101, 1010211101, 1011101210, 120122101, 120121012, 2102100121, 2102102101, 2120101012, 2102101012, 2102101210, 1010212210, 2100121210, 2120101210, 1010210212, 121012012, 1210010212, 1012210210, 121210012, 122101012, 122120101, 120121210, 122101210, 1012010212, 2101012012, 120120121, 121210210, 2100121012, 2101010212, 2120120101, 2101012210, 2100122101, 2100120121, 1210012012, 2102120101, 2101210210, 121010212, 1210210210, 1210210012, 1210012210, 1012012012, 1012012210, 2101210012, 2120100121, 2120102101, 122100121, 122102101, 1012210012, 1010212012, 121012210],
    .go [(false, 0), (false, 1), (false, 0), (true, 0), (true, 1)] (.ask [0, 1, 0, 0, 0, 1, 0, 0, 0, 0] (30) (.go [(true, 1), (true, 2), (false, 2), (false, 3)] (.stop [[(false, 3), (true, 3)]] [([1], []), ([1], [100])])) (.go [(true, 1), (false, 1), (false, 2)] (.ask [0, 0, 0, 0, 0, 0, 1, 0, 0, 0] (24) (.go [(false, 2), (true, 2)] (.ask [0, 0, 0, 0, 0, 0, 1, 1, -1, 0] (13) (.go [(true, 2), (false, 2), (false, 3)] (.stop [[(false, 3), (true, 3)]] [([1], [0, 1, 199]), ([1], []), ([1], [200]), ([1], [0, 200, 398]), ([1], [199, 1, 199])])) (.go [(true, 2), (true, 3)] (.stop [[(true, 3), (false, 3), (true, 3)]] [([1], [100, 1, 199]), ([1], [0, 100]), ([1], [99])])))) (.go [(false, 2), (false, 3), (true, 3)] (.stop [[(true, 3), (true, 2), (true, 3)]] [([1], [199, 199]), ([1], [398]), ([1], []), ([1], [0, 398])]))))))]

/-- The tree passes the check. -/
theorem fanAboveHumpAll_three_ok : fanAboveHumpAllThree.all (fanAboveHumpLongRowOk 3 199 100 fanAboveHumpLongBoxThree fanAboveHumpLongCutsThree) = true := by decide +kernel

/-- **Full-size links, `n = 3`, all pairs `s ≠ t`**: ratio at most `199/100` for all `1 ≤ ϑ ≤ 15/4`. -/
theorem fanAboveHumpAll_three {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ 3) (hy : y ≤ 3) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ 3 c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ 3, rungsRung c I.lo i = 2 ^ min i (3 - i)) ∧ (∀ a, ∀ j < 3, rungsSide c I.lo a j = 2 ^ min j (3 - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (199 / 100)) J ∧ ratio (fanAboveLastRule (199 / 100)) J ≤ 199 / 100 := by
  by_cases k : x = 0 ∧ y = 3 ∧ b' ≠ b
  · obtain ⟨rfl, rfl, k⟩ := k
    have r := fanAboveHumpLong_ratio (by norm_num) (by norm_num) fanAboveHumpLong_cuts_three fanAboveHumpAll_three_ok h1 h2 (e := fun _ j => 2 ^ min j (3 - j)) (fun _ j => ⟨by positivity, le_rfl⟩) b b' (Nat.zero_le _) le_rfl hne
      (by have : (b' ^^ b) = true := by revert k; cases b <;> cases b' <;> decide
          rw [this]; decide) fun W hr hs => fanAboveHumpLong_box_three hr hs
    exact_mod_cast r
  · exact fanAboveHumpLong_three h1 h2 b b' hx hy hne k

/-! ### All `n`: the finite steps -/

/-- Excess of a link of size `1`, in units of `1/80`: the walk uses it `p` times, the tour `k` times. -/
def fanAboveHumpAllPay (p k : ℕ) : ℤ := if 39 * k < 20 * p then 15 * (20 * p - 39 * k) else 4 * (20 * p - 39 * k)
/-- Size of column `i`. -/
def fanAboveHumpAllSize (K i : ℕ) : ℤ := 2 ^ min i (K - i)
/-- Size of gap `j`: that of the column before it, or (`t`) behind it. -/
def fanAboveHumpAllGap (t : Bool) (K j : ℕ) : ℤ := fanAboveHumpAllSize K (if t then j + 1 else j)
/-- Bound for the past in the left loop. -/
def fanAboveHumpAllLeft : Bool → Bool → ℤ
  | false, true => -270
  | false, false => -48
  | true, true => -114
  | true, false => -152
/-- Bound for the future in the right loop. -/
def fanAboveHumpAllRight : Bool → Bool → ℤ
  | false, true => -48
  | false, false => -348
  | true, _ => -114
/-- Bound for the future in the zigzag. -/
def fanAboveHumpAllZig : Bool → Bool → ℤ
  | true, true => 106
  | false, true => 250
  | _, false => -88
/-- Odd. -/
def fanAboveHumpAllOdd (k : ℕ) : Bool := decide (k % 2 = 1)
/-- Are the two sides joined after the next column? -/
def fanAboveHumpAllJoin (J : Bool) (k kf kt : ℕ) : Bool := decide (0 < k) || (decide (0 < kf) && decide (0 < kt) && J)
/-- The passages of a gap keep the tour in one piece. -/
def fanAboveHumpAllFine (J : Bool) (kf kt : ℕ) : Bool := decide (0 < kf + kt) && (J || (decide (0 < kf) && decide (0 < kt)))
/-- Size of the column behind a gap: sizes double (`0`), stay (`1`) or halve (`2`). -/
def fanAboveHumpAllUp (r : ℕ) : ℤ := if r = 0 then 2 else 1
/-- Size of the column before a gap. -/
def fanAboveHumpAllDown (r : ℕ) : ℤ := if r = 2 then 2 else 1

local notation "Py" => fanAboveHumpAllPay
local notation "Sz" => fanAboveHumpAllSize
local notation "Od" => fanAboveHumpAllOdd
local notation "Jn" => fanAboveHumpAllJoin
local notation "Fi" => fanAboveHumpAllFine
local notation "Up" => fanAboveHumpAllUp
local notation "Dn" => fanAboveHumpAllDown
local notation "Lf" => fanAboveHumpAllLeft
local notation "Rt" => fanAboveHumpAllRight
local notation "Zg" => fanAboveHumpAllZig

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpAll_left_step : ∀ J t : Bool, ∀ kf < 3, ∀ kt < 3, ∀ k < 3, ∀ r < 3, kf % 2 = kt % 2 → Fi J kf kt = true →
    Lf (Od kf) J * Dn r + (Py 1 kf + Py 1 kt) * (if t then Up r else Dn r) + Py 0 k * Up r ≤ Lf (Od (kf + k)) (Jn J k kf kt) * Up r := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpAll_left_base : ∀ t : Bool, ∀ k₀ < 3, ∀ kf < 3, ∀ kt < 3, ∀ k < 3, k₀ % 2 = kf % 2 → kf % 2 = kt % 2 → Fi (decide (0 < k₀)) kf kt = true →
    Py 1 k₀ + (Py 1 kf + Py 1 kt) * (if t then 2 else 1) + Py 0 k * 2 ≤ Lf (Od (kf + k)) (Jn (decide (0 < k₀)) k kf kt) * 2 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpAll_left_zig : ∀ J t : Bool, ∀ kf < 3, ∀ kt < 3, ∀ k < 3, ∀ r < 3, kf % 2 = kt % 2 → Fi J kf kt = true →
    Lf (Od kf) J * Dn r + (Py 1 kf + Py 1 kt) * (if t then Up r else Dn r) + Py 0 k * Up r + Zg (Od (kf + k)) (Jn J k kf kt) * Up r ≤ 0 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpAll_left_right : ∀ J t : Bool, ∀ kf < 3, ∀ kt < 3, ∀ k < 3, ∀ r < 3, r ≠ 0 → kf % 2 = kt % 2 → Fi J kf kt = true →
    Lf (Od kf) J * Dn r + (Py 1 kf + Py 1 kt) * (if t then Up r else Dn r) + Py 1 k * Up r + Rt (Od (kf + k + 1)) (Jn J k kf kt) * Up r ≤ 0 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpAll_left_last : ∀ J t : Bool, ∀ kf < 3, ∀ kt < 3, ∀ k < 3, kf % 2 = kt % 2 → Fi J kf kt = true → (kf + k) % 2 = 1 → Jn J k kf kt = true →
    Lf (Od kf) J * 2 + (Py 1 kf + Py 1 kt) * (if t then 1 else 2) + Py 0 k ≤ 0 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpAll_zig_step : ∀ J t : Bool, ∀ ka < 3, ∀ kb < 3, ∀ k < 3, (ka + kb) % 2 = 1 → Fi J ka kb = true →
    (Py 1 ka + Py 0 kb) * (if t then 1 else 2) + Py 1 k + Zg (Od (kb + k)) (Jn J k ka kb) ≤ Zg (Od ka) J * 2 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpAll_zig_right : ∀ J t : Bool, ∀ ka < 3, ∀ kb < 3, ∀ k < 3, ∀ e < 2, (ka + kb) % 2 = 1 → Fi J ka kb = true →
    (Py 1 ka + Py 0 kb) * (if t then 1 else 2) + Py e k + Rt (Od (ka + k + e)) (Jn J k ka kb) ≤ Zg (Od ka) J * 2 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpAll_zig_last : ∀ J t : Bool, ∀ ka < 3, ∀ kb < 3, ∀ k < 3, ∀ e < 2, (ka + kb) % 2 = 1 → Fi J ka kb = true → (ka + k + e) % 2 = 0 → Jn J k ka kb = true →
    (Py 1 ka + Py 0 kb) * (if t then 1 else 2) + Py (1 + e) k ≤ Zg (Od ka) J * 2 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpAll_right_step : ∀ J t : Bool, ∀ kf < 3, ∀ kt < 3, ∀ k < 3, kf % 2 = kt % 2 → Fi J kf kt = true →
    (Py 1 kf + Py 1 kt) * (if t then 1 else 2) + Py 0 k + Rt (Od (kf + k)) (Jn J k kf kt) ≤ Rt (Od kf) J * 2 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpAll_right_last : ∀ J t : Bool, ∀ kf < 3, ∀ kt < 3, ∀ k < 3, kf % 2 = kt % 2 → Fi J kf kt = true → (kf + k) % 2 = 0 → Jn J k kf kt = true →
    (Py 1 kf + Py 1 kt) * (if t then 1 else 2) + Py 1 k ≤ Rt (Od kf) J * 2 := by decide +kernel

theorem fanAboveHumpAll_join_comm (J : Bool) (k kf kt : ℕ) : Jn J k kf kt = Jn J k kt kf := by
  unfold fanAboveHumpAllJoin; rw [Bool.and_comm (decide (0 < kf))]

/-- Sizes of two columns next to each other. -/
theorem fanAboveHumpAll_sizes {K i : ℕ} (hi : i < K) : ∃ u : ℤ, 0 ≤ u ∧ ∃ r < 3, Sz K i = Dn r * u ∧ Sz K (i + 1) = Up r * u ∧ (∀ t, fanAboveHumpAllGap t K i = (if t then Up r else Dn r) * u) ∧ (K ≤ 2 * i → r = 2) ∧ (K < 2 * (i + 1) → r ≠ 0) := by
  have fin : ∀ {u : ℤ} {r : ℕ}, 0 ≤ u → r < 3 → Sz K i = Dn r * u → Sz K (i + 1) = Up r * u → (K ≤ 2 * i → r = 2) → (K < 2 * (i + 1) → r ≠ 0) →
      ∃ u : ℤ, 0 ≤ u ∧ ∃ r < 3, Sz K i = Dn r * u ∧ Sz K (i + 1) = Up r * u ∧ (∀ t, fanAboveHumpAllGap t K i = (if t then Up r else Dn r) * u) ∧ (K ≤ 2 * i → r = 2) ∧ (K < 2 * (i + 1) → r ≠ 0) :=
    fun {u r} h0 hr h1 h2 h3 h4 => ⟨u, h0, r, hr, h1, h2, fun t => by cases t <;> simp [fanAboveHumpAllGap, h1, h2], h3, h4⟩
  rcases lt_trichotomy (2 * i + 1) K with h | h | h
  · refine fin (u := 2 ^ i) (r := 0) (by positivity) (by omega) ?_ ?_ (by omega) (by omega)
    · simp [fanAboveHumpAllSize, fanAboveHumpAllDown, show min i (K - i) = i by omega]
    · simp [fanAboveHumpAllSize, fanAboveHumpAllUp, show min (i + 1) (K - (i + 1)) = i + 1 by omega, pow_succ, mul_comm]
  · refine fin (u := 2 ^ i) (r := 1) (by positivity) (by omega) ?_ ?_ (by omega) (by omega)
    · simp [fanAboveHumpAllSize, fanAboveHumpAllDown, show min i (K - i) = i by omega]
    · simp [fanAboveHumpAllSize, fanAboveHumpAllUp, show min (i + 1) (K - (i + 1)) = i by omega]
  · refine fin (u := 2 ^ (K - (i + 1))) (r := 2) (by positivity) (by omega) ?_ ?_ (by omega) (by omega)
    · simp [fanAboveHumpAllSize, fanAboveHumpAllDown, show min i (K - i) = K - (i + 1) + 1 by omega, pow_succ, mul_comm]
    · simp [fanAboveHumpAllSize, fanAboveHumpAllUp, show min (i + 1) (K - (i + 1)) = K - (i + 1) by omega]

/-- Are the two sides joined by the part of the tour up to column `i`? -/
def fanAboveHumpAllState (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) : ℕ → Bool
  | 0 => decide (0 < n 0)
  | i + 1 => Jn (fanAboveHumpAllState m n i) (n (i + 1)) (m false i) (m true i)

local notation "St" => fanAboveHumpAllState

theorem fanAboveHumpAll_state_succ (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (a : Bool) (i : ℕ) : St m n (i + 1) = Jn (St m n i) (n (i + 1)) (m a i) (m (!a) i) := by
  cases a
  · rfl
  · exact fanAboveHumpAll_join_comm _ _ _ _

/-- If the two sides are not joined, there is a set that separates them and is closed up to column `i`. -/
theorem fanAboveHumpAll_apart (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) : ∀ i, St m n i = false → ∃ U : Bool → ℕ → Prop, (∀ a, ∀ j < i, m a j ≠ 0 → (U a j ↔ U a (j + 1))) ∧ (∀ j ≤ i, n j ≠ 0 → (U false j ↔ U true j)) ∧ U false i ∧ ¬U true i
  | 0, h => by
    have h0 : n 0 = 0 := by simpa [fanAboveHumpAllState] using h
    refine ⟨fun a _ => a = false, fun a j hj => absurd hj (Nat.not_lt_zero _), fun j hj h => ?_, rfl, by simp⟩
    obtain rfl : j = 0 := by omega
    exact absurd h0 h
  | i + 1, h => by
    have h' : n (i + 1) = 0 ∧ (m false i = 0 ∨ m true i = 0 ∨ St m n i = false) := by
      simp only [fanAboveHumpAllState, fanAboveHumpAllJoin, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, Nat.le_zero] at h
      tauto
    obtain ⟨h0, h1 | h1 | h1⟩ := h'
    · refine ⟨fun a j => a = false ∧ j = i + 1, fun a j hj hm => ?_, fun j hj hn => ?_, ⟨rfl, rfl⟩, by simp⟩
      · by_cases e : j = i
        · subst e
          cases a
          · exact absurd h1 hm
          · simp
        · exact ⟨fun ⟨_, h⟩ => by omega, fun ⟨_, h⟩ => by omega⟩
      · have : j ≠ i + 1 := fun e => hn (e ▸ h0)
        simp [this]
    · refine ⟨fun a j => ¬(a = true ∧ j = i + 1), fun a j hj hm => ?_, fun j hj hn => ?_, by simp, by simp⟩
      · by_cases e : j = i
        · subst e
          cases a
          · simp
          · exact absurd h1 hm
        · exact not_congr ⟨fun ⟨_, h⟩ => by omega, fun ⟨_, h⟩ => by omega⟩
      · have : j ≠ i + 1 := fun e => hn (e ▸ h0)
        simp [this]
    · obtain ⟨U, u1, u2, u3, u4⟩ := fanAboveHumpAll_apart m n i h1
      refine ⟨fun a j => if j ≤ i then U a j else a = false, fun a j hj hm => ?_, fun j hj hn => ?_, by simp, by simp⟩
      · by_cases e : j = i
        · subst e
          cases a <;> simp [u3, u4]
        · dsimp only
          rw [ite_eq_left (show j ≤ i by omega), ite_eq_left (show j + 1 ≤ i by omega)]
          exact u1 a j (by omega) hm
      · have : j ≠ i + 1 := fun e => hn (e ▸ h0)
        dsimp only
        rw [ite_eq_left (show j ≤ i by omega), ite_eq_left (show j ≤ i by omega)]
        exact u2 j (by omega) hn

variable {K : ℕ} {s t : Bool × ℕ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}

/-- At the last column the two sides are joined. -/
theorem fanAboveHumpAll_whole (u : FanAboveHumpUse K s t m n) : St m n K = true := by
  by_contra h
  obtain ⟨U, u1, u2, u3, u4⟩ := fanAboveHumpAll_apart m n K (by simpa using h)
  exact u4 ((u.all U ⟨fun a j hm => u1 a j (u.inside.1 a j hm) hm, fun i hn => u2 i (u.inside.2 i hn) hn⟩ false K true K le_rfl le_rfl).1 u3)

/-- The passages of a gap keep the tour in one piece. -/
theorem fanAboveHumpAll_fine (u : FanAboveHumpUse K s t m n) {i : ℕ} (hi : i < K) (a : Bool) : Fi (St m n i) (m a i) (m (!a) i) = true := by
  have pos : m a i ≠ 0 ∨ m (!a) i ≠ 0 := by
    by_contra h
    push Not at h
    have z : ∀ a', m a' i = 0 := fun a' => by cases a <;> cases a' <;> simp_all
    have := (u.all (fun _ j => j ≤ i) ⟨fun a' j hm => ?_, fun _ _ => Iff.rfl⟩ false 0 false K (Nat.zero_le _) le_rfl).1 (Nat.zero_le _)
    · omega
    · have : j ≠ i := fun e => hm (e ▸ z a')
      omega
  have both : St m n i = false → ∀ a', m a' i ≠ 0 := fun h a' h0 => by
    obtain ⟨U, u1, u2, u3, u4⟩ := fanAboveHumpAll_apart m n i h
    obtain ⟨X, x1, x2, x3, x4⟩ : ∃ X : Bool → ℕ → Prop, (∀ a, ∀ j < i, m a j ≠ 0 → (X a j ↔ X a (j + 1))) ∧ (∀ j ≤ i, n j ≠ 0 → (X false j ↔ X true j)) ∧ X a' i ∧ ¬X (!a') i := by
      cases a'
      · exact ⟨U, u1, u2, u3, u4⟩
      · exact ⟨fun a j => ¬U a j, fun a j hj hm => not_congr (u1 a j hj hm), fun j hj hn => not_congr (u2 j hj hn), u4, not_not.2 u3⟩
    refine x4 ((u.all (fun a j => j ≤ i ∧ X a j) ⟨fun a j hm => ?_, fun j hn => ?_⟩ a' i (!a') i hi.le hi.le).1 ⟨le_rfl, x3⟩).2
    · rcases lt_trichotomy j i with e | e | e
      · have := x1 a j e hm
        exact ⟨fun h => ⟨e, this.1 h.2⟩, fun h => ⟨e.le, this.2 h.2⟩⟩
      · subst e
        have : a = !a' := by
          cases a <;> cases a' <;> simp_all
        subst this
        exact ⟨fun h => absurd h.2 x4, fun h => absurd h.1 (by omega)⟩
      · exact ⟨fun h => absurd h.1 (by omega), fun h => absurd h.1 (by omega)⟩
    · exact and_congr_right fun h => x2 j h hn
  unfold fanAboveHumpAllFine
  cases h : St m n i
  · have := both h a; have := both h (!a); simp; omega
  · simp; omega

/-- Parity at a node. -/
theorem fanAboveHumpAll_par {b b' : Bool} {x y : ℕ} (u : FanAboveHumpUse K (b, x) (b', y) m n) (a : Bool) (i : ℕ) :
    (n (i + 1) + m a i + m a (i + 1) + (if a = b ∧ i + 1 = x then 1 else 0) + if a = b' ∧ i + 1 = y then 1 else 0) % 2 = 0 := by
  have h := Nat.even_iff.1 (u.even (a, i + 1))
  simpa [fanStatesDeg] using h

/-- Parity of the passages of a gap. -/
theorem fanAboveHumpAll_gap_par {b b' : Bool} {x y : ℕ} (u : FanAboveHumpUse K (b, x) (b', y) m n) : ∀ i, (m false i + m true i + (if x ≤ i then 1 else 0) + if y ≤ i then 1 else 0) % 2 = 0
  | 0 => by
    have h := fun a => Nat.even_iff.1 (u.even (a, 0))
    have h1 := h false
    have h2 := h true
    simp only [fanStatesDeg, Prod.mk.injEq, ite_true] at h1 h2
    cases b <;> cases b' <;> simp at h1 h2 <;> split_ifs at * <;> omega
  | i + 1 => by
    have ih := fanAboveHumpAll_gap_par u i
    have h1 := fanAboveHumpAll_par u false i
    have h2 := fanAboveHumpAll_par u true i
    cases b <;> cases b' <;> simp at h1 h2 <;> split_ifs at * <;> omega

/-- The side on which the zigzag passes the gap `j`. -/
def fanAboveHumpAllTurn (b : Bool) (x j : ℕ) : Bool := if (j - x) % 2 = 0 then !b else b
/-- Passages of the side links by the walk. -/
def fanAboveHumpAllSide (K : ℕ) (b : Bool) (x y : ℕ) (a : Bool) (j : ℕ) : ℕ := if K ≤ j then 0 else if (x ≤ j ∧ j < y) ∧ a ≠ fanAboveHumpAllTurn b x j then 0 else 1
/-- Does the walk come to column `y` on the side of `t`? -/
def fanAboveHumpAllMeet (b b' : Bool) (x y : ℕ) : ℕ := if b' = fanAboveHumpAllTurn b x (y - 1) then 1 else 0
/-- Passages of the rungs by the walk, `x < y`. -/
def fanAboveHumpAllRung (K : ℕ) (b b' : Bool) (x y i : ℕ) : ℕ :=
  if i = 0 then 1 else if i ≤ x then 0 else if i < y then 1 else if i = y then (if y < K then 0 else 1) + fanAboveHumpAllMeet b b' x y else if i = K then 1 else 0
/-- Passages of the rungs by the walk, `x = y`. -/
def fanAboveHumpAllRing (K x i : ℕ) : ℕ := if i = 0 ∨ (x < K ∧ (i = x ∨ i = K)) then 1 else 0

local notation "Tu" => fanAboveHumpAllTurn

/-- The excess of the walk `(p, q)` over the tour `(m, n)` up to column `i`. -/
def fanAboveHumpAllSum (t : Bool) (K : ℕ) (p m : Bool → ℕ → ℕ) (q n : ℕ → ℕ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range i, (Py (p false j) (m false j) + Py (p true j) (m true j)) * fanAboveHumpAllGap t K j + ∑ j ∈ Finset.range (i + 1), Py (q j) (n j) * Sz K j

theorem fanAboveHumpAll_sum_succ (t : Bool) (K : ℕ) (p m : Bool → ℕ → ℕ) (q n : ℕ → ℕ) (a : Bool) (i : ℕ) : fanAboveHumpAllSum t K p m q n (i + 1) =
    fanAboveHumpAllSum t K p m q n i + (Py (p a i) (m a i) + Py (p (!a) i) (m (!a) i)) * fanAboveHumpAllGap t K i + Py (q (i + 1)) (n (i + 1)) * Sz K (i + 1) := by
  unfold fanAboveHumpAllSum
  rw [Finset.sum_range_succ _ i, Finset.sum_range_succ _ (i + 1)]
  cases a <;> simp only [Bool.not_false, Bool.not_true] <;> ring

theorem fanAboveHumpAll_odd {i j : ℕ} (h : i % 2 = j % 2) : Od i = Od j := by unfold fanAboveHumpAllOdd; rw [h]

variable {b b' : Bool} {x y : ℕ} {p : Bool → ℕ → ℕ} {q : ℕ → ℕ}

/-- **The left loop.** -/
theorem fanAboveHumpAll_left (t : Bool) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hxy : x ≤ y) (hx : x ≤ K) (hK : K ≤ 2 * x) (hK3 : 3 ≤ K) (hp : ∀ a, ∀ j < x, p a j = 1) (q0 : q 0 = 1) (hq : ∀ i, 0 < i → i < x → q i = 0) :
    ∀ i, i + 1 < x → fanAboveHumpAllSum t K p m q n (i + 1) ≤ Lf (Od (m false (i + 1))) (St m n (i + 1)) * Sz K (i + 1)
  | 0, hi => by
    have g0 := fanAboveHumpAll_gap_par u 0
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at g0
    have h0 := fanAboveHumpAll_par u false 0
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h0
    have e0 : (n 0 + m false 0) % 2 = 0 := by
      have h := Nat.even_iff.1 (u.even (false, 0))
      simp only [fanStatesDeg, Prod.mk.injEq, ite_true] at h
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
      omega
    have F := fanAboveHumpAll_fine u (show 0 < K by omega) false
    have k := fanAboveHumpAll_left_base t (n 0) (by have := n2 0; omega) (m false 0) (by have := m2 false 0; omega) (m true 0) (by have := m2 true 0; omega) (n 1) (by have := n2 1; omega) (by omega) (by omega) F
    rw [fanAboveHumpAll_sum_succ t K p m q n false 0, Bool.not_false, hp false 0 (by omega), hp true 0 (by omega), hq (0 + 1) (by omega) hi, fanAboveHumpAll_odd (show m false (0 + 1) % 2 = (m false 0 + n 1) % 2 by simp only [zero_add] at h0 ⊢; omega)]
    have s0 : Sz K 0 = 1 := by simp [fanAboveHumpAllSize]
    have s1 : Sz K (0 + 1) = 2 := by simp [fanAboveHumpAllSize, show min 1 (K - 1) = 1 by omega]
    have sg : fanAboveHumpAllGap t K 0 = if t then 2 else 1 := by cases t <;> simp [fanAboveHumpAllGap, s0] ; exact s1
    have z : fanAboveHumpAllSum t K p m q n 0 = Py 1 (n 0) := by simp [fanAboveHumpAllSum, q0, s0]
    rw [z, sg, s1]
    exact k
  | i + 1, hi => by
    have ih := fanAboveHumpAll_left t u n2 m2 hxy hx hK hK3 hp q0 hq i (by omega)
    generalize hj : i + 1 = j at *
    obtain ⟨v, v0, r, r3, z1, z2, z3, -, -⟩ := fanAboveHumpAll_sizes (show j < K by omega)
    have g0 := fanAboveHumpAll_gap_par u j
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at g0
    have h0 := fanAboveHumpAll_par u false j
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h0
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpAll_left_step (St m n j) t (m false j) (by have := m2 false j; omega) (m true j) (by have := m2 true j; omega) (n (j + 1)) (by have := n2 (j + 1); omega) r r3 (by omega) (fanAboveHumpAll_fine u (by omega) false)) v0
    rw [fanAboveHumpAll_sum_succ t K p m q n false j, Bool.not_false, hp false j (by omega), hp true j (by omega), hq (j + 1) (by omega) hi, fanAboveHumpAll_odd (show m false (j + 1) % 2 = (m false j + n (j + 1)) % 2 by omega), fanAboveHumpAll_state_succ m n false j, Bool.not_false, z2, z3]
    rw [z1] at ih
    linear_combination k + ih

/-- **The right loop.** -/
theorem fanAboveHumpAll_right (t : Bool) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hxy : x ≤ y) (hK : K ≤ 2 * x) (hp : ∀ a j, y ≤ j → j < K → p a j = 1) (hq : ∀ i, y < i → i < K → q i = 0) (qK : y < K → q K = 1) (a : Bool) :
    ∀ d i, i + d + 1 = K → y ≤ i → fanAboveHumpAllSum t K p m q n K - fanAboveHumpAllSum t K p m q n i ≤ Rt (Od (m a i)) (St m n i) * Sz K i := by
  intro d i hd hi
  obtain ⟨v, v0, r, r3, z1, z2, z3, z4, -⟩ := fanAboveHumpAll_sizes (show i < K by omega)
  obtain rfl := z4 (by omega)
  have g0 := fanAboveHumpAll_gap_par u i
  rw [ite_eq_left (by omega), ite_eq_left (by omega)] at g0
  have g1 : m a i % 2 = m (!a) i % 2 := by cases a <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  have h0 := fanAboveHumpAll_par u a i
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h0
  have F := fanAboveHumpAll_fine u (show i < K by omega) a
  have S := fanAboveHumpAll_sum_succ t K p m q n a i
  rw [hp a i hi (by omega), hp _ i hi (by omega), z3, z2] at S
  have D2 : Dn 2 = 2 := rfl
  have U2 : Up 2 = 1 := rfl
  rw [D2] at z1 S
  rw [U2] at z2 S
  have ka := m2 a i
  have kb := m2 (!a) i
  have kn := n2 (i + 1)
  cases d with
  | zero =>
    obtain rfl : i + 1 = K := by omega
    have W := fanAboveHumpAll_whole u
    rw [fanAboveHumpAll_state_succ m n a i] at W
    have mK : m a (i + 1) = 0 := by
      by_contra h
      exact absurd (u.inside.1 a _ h) (lt_irrefl _)
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpAll_right_last (St m n i) t (m a i) (by omega) (m (!a) i) (by omega) (n (i + 1)) (by omega) g1 F (by omega) W) v0
    rw [S, z1, qK (by omega)]
    linear_combination k
  | succ d =>
    have ih := fanAboveHumpAll_right t u n2 m2 hxy hK hp hq qK a d (i + 1) (by omega) (by omega)
    rw [hq (i + 1) (by omega) (by omega)] at S
    rw [fanAboveHumpAll_odd (show m a (i + 1) % 2 = (m a i + n (i + 1)) % 2 by omega), fanAboveHumpAll_state_succ m n a i, z2] at ih
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpAll_right_step (St m n i) t (m a i) (by omega) (m (!a) i) (by omega) (n (i + 1)) (by omega) g1 F) v0
    rw [z1]
    linear_combination k + ih + S

theorem fanAboveHumpAll_turn_succ (b : Bool) {x i : ℕ} (h : x ≤ i) : Tu b x (i + 1) = !Tu b x i := by
  unfold fanAboveHumpAllTurn
  rcases Nat.mod_two_eq_zero_or_one (i - x) with e | e
  · rw [ite_eq_right (show ¬(i + 1 - x) % 2 = 0 by omega), ite_eq_left e, Bool.not_not]
  · rw [ite_eq_left (show (i + 1 - x) % 2 = 0 by omega), ite_eq_right (by omega)]

theorem fanAboveHumpAll_side_one (b a : Bool) {j : ℕ} (hj : j < K) (h : j < x ∨ y ≤ j) : fanAboveHumpAllSide K b x y a j = 1 := by
  unfold fanAboveHumpAllSide
  rw [ite_eq_right (by omega), ite_eq_right fun k => by omega]

theorem fanAboveHumpAll_side_on (b : Bool) {j : ℕ} (hj : j < K) : fanAboveHumpAllSide K b x y (Tu b x j) j = 1 := by
  unfold fanAboveHumpAllSide
  rw [ite_eq_right (by omega), ite_eq_right fun k => k.2 rfl]

theorem fanAboveHumpAll_side_off (b : Bool) {j : ℕ} (hj : j < K) (h1 : x ≤ j) (h2 : j < y) : fanAboveHumpAllSide K b x y (!Tu b x j) j = 0 := by
  unfold fanAboveHumpAllSide
  rw [ite_eq_right (by omega), ite_eq_left ⟨⟨h1, h2⟩, by simp⟩]

/-- **The zigzag.** -/
theorem fanAboveHumpAll_zig (t : Bool) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hy : y ≤ K) (hK : K ≤ 2 * x) :
    ∀ d i, i + d + 1 = y → x ≤ i → fanAboveHumpAllSum t K (fanAboveHumpAllSide K b x y) m (fanAboveHumpAllRung K b b' x y) n K - fanAboveHumpAllSum t K (fanAboveHumpAllSide K b x y) m (fanAboveHumpAllRung K b b' x y) n i ≤ Zg (Od (m (Tu b x i) i)) (St m n i) * Sz K i := by
  intro d i hd hi
  have tu := fanAboveHumpAll_turn_succ b hi
  have po := fanAboveHumpAll_side_on (x := x) (y := y) b (show i < K by omega)
  have pf := fanAboveHumpAll_side_off (x := x) (y := y) b (show i < K by omega) hi (by omega)
  have me : i + 1 = y → fanAboveHumpAllMeet b b' x y = if Tu b x i = b' then 1 else 0 := fun h => by
    unfold fanAboveHumpAllMeet; rw [show y - 1 = i by omega]; simp only [eq_comm]
  generalize Tu b x i = a at *
  obtain ⟨v, v0, r, r3, z1, z2, z3, z4, -⟩ := fanAboveHumpAll_sizes (show i < K by omega)
  obtain rfl := z4 (by omega)
  have g0 := fanAboveHumpAll_gap_par u i
  rw [ite_eq_left (by omega), ite_eq_right (by omega)] at g0
  have g1 : (m a i + m (!a) i) % 2 = 1 := by cases a <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  have F := fanAboveHumpAll_fine u (show i < K by omega) a
  have S := fanAboveHumpAll_sum_succ t K (fanAboveHumpAllSide K b x y) m (fanAboveHumpAllRung K b b' x y) n a i
  rw [po, pf, z3, z2] at S
  have D2 : Dn 2 = 2 := rfl
  have U2 : Up 2 = 1 := rfl
  rw [D2] at z1 S
  rw [U2] at z2 S
  have ka := m2 a i
  have kb := m2 (!a) i
  have kn := n2 (i + 1)
  cases d with
  | zero =>
    have hy' : i + 1 = y := by omega
    have h0 := fanAboveHumpAll_par u a i
    have me := me hy'
    obtain ⟨e, he⟩ : ∃ e, e = if a = b' then 1 else 0 := ⟨_, rfl⟩
    have e2 : e < 2 := by rw [he]; split_ifs <;> omega
    rw [ite_eq_right (by omega), show (if a = b' ∧ i + 1 = y then 1 else 0) = e by rw [he]; simp [hy']] at h0
    rw [← he] at me
    rcases Nat.lt_or_ge y K with h | h
    · have R := fanAboveHumpAll_right t u n2 m2 (by omega) hK (p := fanAboveHumpAllSide K b x y) (q := fanAboveHumpAllRung K b b' x y) (fun a j h1 h2 => fanAboveHumpAll_side_one b a h2 (Or.inr h1))
        (fun i h1 h2 => by unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
        (fun h1 => by unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]) a (K - y - 1) (i + 1) (by omega) (by omega)
      rw [fanAboveHumpAll_odd (show m a (i + 1) % 2 = (m a i + n (i + 1) + e) % 2 by omega), fanAboveHumpAll_state_succ m n a i, z2] at R
      have q1 : fanAboveHumpAllRung K b b' x y (i + 1) = e := by
        unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hy', ite_eq_left h, me, zero_add]
      rw [q1] at S
      have k := mul_le_mul_of_nonneg_right (fanAboveHumpAll_zig_right (St m n i) t (m a i) (by omega) (m (!a) i) (by omega) (n (i + 1)) (by omega) e e2 g1 F) v0
      rw [z1]
      linear_combination k + R + S
    · obtain rfl : y = K := by omega
      subst hy'
      have W := fanAboveHumpAll_whole u
      rw [fanAboveHumpAll_state_succ m n a i] at W
      have mK : m a (i + 1) = 0 := by
        by_contra h
        exact absurd (u.inside.1 a _ h) (lt_irrefl _)
      have q1 : fanAboveHumpAllRung (i + 1) b b' x (i + 1) (i + 1) = 1 + e := by
        unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), me]
      rw [q1] at S
      have k := mul_le_mul_of_nonneg_right (fanAboveHumpAll_zig_last (St m n i) t (m a i) (by omega) (m (!a) i) (by omega) (n (i + 1)) (by omega) e e2 g1 F (by omega) W) v0
      rw [z1]
      linear_combination k + S
  | succ d =>
    have h0 := fanAboveHumpAll_par u (!a) i
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h0
    have ih := fanAboveHumpAll_zig t u n2 m2 hy hK d (i + 1) (by omega) (by omega)
    have q1 : fanAboveHumpAllRung K b b' x y (i + 1) = 1 := by
      unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [q1] at S
    rw [tu, fanAboveHumpAll_odd (show m (!a) (i + 1) % 2 = (m (!a) i + n (i + 1)) % 2 by omega), fanAboveHumpAll_state_succ m n a i, z2] at ih
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpAll_zig_step (St m n i) t (m a i) (by omega) (m (!a) i) (by omega) (n (i + 1)) (by omega) g1 F) v0
    rw [z1]
    linear_combination k + ih + S

/-- **`x < y`: the excess of the walk is not positive.** -/
theorem fanAboveHumpAll_total (t : Bool) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hxy : x < y) (hy : y ≤ K) (hK : K ≤ 2 * x) (hK3 : 3 ≤ K) :
    fanAboveHumpAllSum t K (fanAboveHumpAllSide K b x y) m (fanAboveHumpAllRung K b b' x y) n K ≤ 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 + 1 := ⟨x - 2, by omega⟩
  have q0 : ∀ j, 0 < j → j ≤ i + 1 + 1 → fanAboveHumpAllRung K b b' (i + 1 + 1) y j = 0 := fun j h1 h2 => by
    unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_left h2]
  have L := fanAboveHumpAll_left t u n2 m2 hxy.le (by omega) hK hK3 (p := fanAboveHumpAllSide K b (i + 1 + 1) y) (fun a j hj => fanAboveHumpAll_side_one b a (by omega) (Or.inl hj)) rfl (fun j h1 h2 => q0 j h1 h2.le) i (by omega)
  have Z := fanAboveHumpAll_zig t u n2 m2 hy hK (y - (i + 1 + 1) - 1) (i + 1 + 1) (by omega) le_rfl
  have po : ∀ a, fanAboveHumpAllSide K b (i + 1 + 1) y a (i + 1) = 1 := fun a => fanAboveHumpAll_side_one b a (by omega) (Or.inl (by omega))
  have tu : Tu b (i + 1 + 1) (i + 1 + 1) = !b := by simp [fanAboveHumpAllTurn]
  rw [tu] at Z
  have q1 := q0 (i + 1 + 1) (by omega) le_rfl
  have h0 := fanAboveHumpAll_par u (!b) (i + 1)
  rw [ite_eq_right (by simp), ite_eq_right (by omega)] at h0
  generalize i + 1 = j at *
  obtain ⟨v, v0, r, r3, z1, z2, z3, -, -⟩ := fanAboveHumpAll_sizes (show j < K by omega)
  have g0 := fanAboveHumpAll_gap_par u j
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at g0
  have g1 : m (!b) j % 2 = m false j % 2 := by cases b <;> first | rfl | (rw [Bool.not_false]; omega)
  have ka := m2 false j
  have kb := m2 true j
  have kn := n2 (j + 1)
  have S := fanAboveHumpAll_sum_succ t K (fanAboveHumpAllSide K b (j + 1) y) m (fanAboveHumpAllRung K b b' (j + 1) y) n false j
  have F := fanAboveHumpAll_fine u (show j < K by omega) false
  rw [Bool.not_false] at S F
  rw [po, po, q1, z3, z2] at S
  rw [fanAboveHumpAll_odd (show m (!b) (j + 1) % 2 = (m false j + n (j + 1)) % 2 by omega), fanAboveHumpAll_state_succ m n false j, Bool.not_false, z2] at Z
  have k := mul_le_mul_of_nonneg_right (fanAboveHumpAll_left_zig (St m n j) t (m false j) (by omega) (m true j) (by omega) (n (j + 1)) (by omega) r r3 (by omega) F) v0
  rw [z1] at L
  linear_combination k + L + Z + S

/-- **`x = y`: the excess of the walk is not positive**, if this is not the middle column. -/
theorem fanAboveHumpAll_total_ring (t : Bool) (u : FanAboveHumpUse K (b, x) (!b, x) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hy : x ≤ K) (hK : K < 2 * x) (hK3 : 3 ≤ K) :
    fanAboveHumpAllSum t K (fanAboveHumpAllSide K b x x) m (fanAboveHumpAllRing K x) n K ≤ 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 + 1 := ⟨x - 2, by omega⟩
  have side : ∀ a, ∀ j < K, fanAboveHumpAllSide K b (i + 1 + 1) (i + 1 + 1) a j = 1 := fun a j hj => fanAboveHumpAll_side_one b a hj (by omega)
  have L := fanAboveHumpAll_left t u n2 m2 le_rfl hy hK.le hK3 (fun a j hj => side a j (by omega)) (q := fanAboveHumpAllRing K (i + 1 + 1)) rfl (fun j h1 h2 => by unfold fanAboveHumpAllRing; rw [ite_eq_right (by omega)]) i (by omega)
  have po := fun a => side a (i + 1) (by omega)
  have h0 := fanAboveHumpAll_par u false (i + 1)
  generalize i + 1 = j at *
  have h1 : (n (j + 1) + m false j + m false (j + 1) + 1) % 2 = 0 := by cases b <;> simpa using h0
  obtain ⟨v, v0, r, r3, z1, z2, z3, z4, z5⟩ := fanAboveHumpAll_sizes (show j < K by omega)
  have g0 := fanAboveHumpAll_gap_par u j
  rw [ite_eq_right (by omega)] at g0
  have ka := m2 false j
  have kb := m2 true j
  have kn := n2 (j + 1)
  have S := fanAboveHumpAll_sum_succ t K (fanAboveHumpAllSide K b (j + 1) (j + 1)) m (fanAboveHumpAllRing K (j + 1)) n false j
  have F := fanAboveHumpAll_fine u (show j < K by omega) false
  rw [Bool.not_false] at S F
  rw [po, po, z3, z2] at S
  rw [z1] at L
  rcases Nat.lt_or_ge (j + 1) K with h | h
  · have R := fanAboveHumpAll_right t u n2 m2 le_rfl hK.le (p := fanAboveHumpAllSide K b (j + 1) (j + 1)) (q := fanAboveHumpAllRing K (j + 1)) (fun a i _ h2 => side a i h2)
      (fun i h1 h2 => by unfold fanAboveHumpAllRing; rw [ite_eq_right (by omega)]) (fun h1 => by unfold fanAboveHumpAllRing; rw [ite_eq_left (by omega)]) false (K - (j + 1) - 1) (j + 1) (by omega) le_rfl
    rw [show fanAboveHumpAllRing K (j + 1) (j + 1) = 1 by unfold fanAboveHumpAllRing; rw [ite_eq_left (by omega)]] at S
    rw [fanAboveHumpAll_odd (show m false (j + 1) % 2 = (m false j + n (j + 1) + 1) % 2 by omega), fanAboveHumpAll_state_succ m n false j, Bool.not_false, z2] at R
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpAll_left_right (St m n j) t (m false j) (by omega) (m true j) (by omega) (n (j + 1)) (by omega) r r3 (z5 (by omega)) (by omega) F) v0
    linear_combination k + L + R + S
  · obtain rfl : K = j + 1 := by omega
    have W := fanAboveHumpAll_whole u
    rw [fanAboveHumpAll_state_succ m n false j] at W
    have mK : m false (j + 1) = 0 := by
      by_contra h
      exact absurd (u.inside.1 _ _ h) (lt_irrefl _)
    obtain rfl := z4 (by omega)
    rw [show fanAboveHumpAllRing (j + 1) (j + 1) (j + 1) = 0 by unfold fanAboveHumpAllRing; rw [ite_eq_right (by omega)]] at S
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpAll_left_last (St m n j) t (m false j) (by omega) (m true j) (by omega) (n (j + 1)) (by omega) (by omega) F (by omega) W) v0
    have D2 : Dn 2 = 2 := rfl
    have U2 : Up 2 = 1 := rfl
    rw [D2] at L S
    rw [U2] at S
    linear_combination k + L + S

/-! ### The walk is a tour -/

theorem fanAboveHumpAll_side_in (b a : Bool) {j : ℕ} (h : fanAboveHumpAllSide K b x y a j ≠ 0) : j < K := by
  by_contra k
  exact h (by unfold fanAboveHumpAllSide; rw [ite_eq_left (by omega)])

/-- A set that does not separate the two sides of a column, nor in each gap the ends of some side link, holds all nodes or none. -/
theorem fanAboveHumpAll_all {U : Bool → ℕ → Prop} (h1 : ∀ i ≤ K, (U false i ↔ U true i)) (h2 : ∀ i < K, ∃ a, U a i ↔ U a (i + 1)) (a : Bool) (i : ℕ) (a' : Bool) (i' : ℕ) (hi : i ≤ K) (hi' : i' ≤ K) : U a i ↔ U a' i' := by
  have flat : ∀ (a a' : Bool), ∀ i ≤ K, (U a i ↔ U a' i) := fun a a' i hi => by
    have := h1 i hi
    cases a <;> cases a' <;> tauto
  have zero : ∀ i ≤ K, (U false i ↔ U false 0) := fun i => by
    induction i with
    | zero => exact fun _ => Iff.rfl
    | succ i ih =>
      intro hi
      obtain ⟨a, ha⟩ := h2 i (by omega)
      exact (flat false a _ hi).trans (ha.symm.trans ((flat a false i (by omega)).trans (ih (by omega))))
  exact (flat a false i hi).trans ((zero i hi).trans ((zero i' hi').symm.trans (flat false a' i' hi')))

/-- **`x < y`: the walk has such passages.** -/
theorem fanAboveHumpAll_walk (b b' : Bool) (hx : 0 < x) (hxy : x < y) (hy : y ≤ K) : FanAboveHumpUse K (b, x) (b', y) (fanAboveHumpAllSide K b x y) (fanAboveHumpAllRung K b b' x y) := by
  have r0 : fanAboveHumpAllRung K b b' x y 0 = 1 := rfl
  have r1 : ∀ i, 0 < i → i ≤ x → fanAboveHumpAllRung K b b' x y i = 0 := fun i h1 h2 => by unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_left h2]
  have r2 : ∀ i, x < i → i < y → fanAboveHumpAllRung K b b' x y i = 1 := fun i h1 h2 => by unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
  have r3 : fanAboveHumpAllRung K b b' x y y = (if y < K then 0 else 1) + fanAboveHumpAllMeet b b' x y := by unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have r4 : ∀ i, y < i → fanAboveHumpAllRung K b b' x y i = if i = K then 1 else 0 := fun i h1 => by unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have s0 : ∀ a j, K ≤ j → fanAboveHumpAllSide K b x y a j = 0 := fun a j h => by unfold fanAboveHumpAllSide; rw [ite_eq_left h]
  have s1 : ∀ a j, j < K → (j < x ∨ y ≤ j) → fanAboveHumpAllSide K b x y a j = 1 := fun a j h h' => fanAboveHumpAll_side_one b a h h'
  have s2 : ∀ a j, x ≤ j → j < y → fanAboveHumpAllSide K b x y a j = if a = Tu b x j then 1 else 0 := fun a j h h' => by
    unfold fanAboveHumpAllSide; rw [ite_eq_right (by omega)]; by_cases e : a = Tu b x j <;> simp [e, h, h']
  refine ⟨⟨fun a j h => fanAboveHumpAll_side_in b a h, fun i h => ?_⟩, fun ⟨a, i⟩ => ?_, fun U hU => fanAboveHumpAll_all (fun i hi => ?_) fun i hi => ?_⟩
  · by_contra k
    exact h (by rw [r4 i (by omega), ite_eq_right (by omega)])
  · rw [Nat.even_iff]
    rcases i with _ | i
    · simp only [fanStatesDeg, r0, s1 a 0 (by omega) (Or.inl hx), Prod.mk.injEq, ite_true]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp only [fanStatesDeg, Prod.mk.injEq, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
      have tx : Tu b x x = !b := by simp [fanAboveHumpAllTurn]
      rcases lt_trichotomy (i + 1) x with h | h | h
      · rw [r1 _ (by omega) h.le, s1 a i (by omega) (by omega), s1 a (i + 1) (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [r1 _ (by omega) h.le, s1 a i (by omega) (by omega), s2 a (i + 1) (by omega) (by omega), h, tx, ite_eq_right (show ¬(a = b' ∧ x = y) by omega)]
        cases a <;> cases b <;> simp
      · have tu := fanAboveHumpAll_turn_succ b (show x ≤ i by omega)
        rw [ite_eq_right (show ¬(a = b ∧ i + 1 = x) by omega)]
        rcases lt_trichotomy (i + 1) y with h' | h' | h'
        · rw [r2 _ h h', s2 a i (by omega) (by omega), s2 a (i + 1) (by omega) (by omega), tu, ite_eq_right (show ¬(a = b' ∧ i + 1 = y) by omega)]
          generalize Tu b x i = e
          cases a <;> cases e <;> simp
        · have me : fanAboveHumpAllMeet b b' x y = if b' = Tu b x i then 1 else 0 := by unfold fanAboveHumpAllMeet; rw [show y - 1 = i by omega]
          rw [s2 a i (by omega) (by omega), h', r3, me]
          generalize Tu b x i = e
          rcases Nat.lt_or_ge y K with k | k
          · rw [s1 a y k (Or.inr le_rfl), ite_eq_left k]
            cases a <;> cases e <;> cases b' <;> simp
          · rw [s0 a y k, ite_eq_right (by omega)]
            cases a <;> cases e <;> cases b' <;> simp
        · rw [r4 _ h', ite_eq_right (show ¬(a = b' ∧ i + 1 = y) by omega)]
          rcases lt_trichotomy (i + 1) K with k | k | k
          · rw [s1 a i (by omega) (by omega), s1 a (i + 1) k (by omega), ite_eq_right (by omega)]
          · rw [s1 a i (by omega) (by omega), s0 a (i + 1) (by omega), ite_eq_left k]
          · rw [s0 a i (by omega), s0 a (i + 1) (by omega), ite_eq_right (by omega)]
  · have left : ∀ i ≤ x, (U false i ↔ U true i) := fun i => by
      induction i with
      | zero => exact fun _ => hU.2 0 (by rw [r0]; omega)
      | succ i ih =>
        intro hi
        exact (hU.1 false i (by rw [s1 _ i (by omega) (by omega)]; omega)).symm.trans ((ih (by omega)).trans (hU.1 true i (by rw [s1 _ i (by omega) (by omega)]; omega)))
    have right : ∀ d i, i + d = K → y ≤ i → (U false i ↔ U true i) := fun d => by
      induction d with
      | zero =>
        intro i h1 h2
        obtain rfl : i = K := by omega
        refine hU.2 i ?_
        rcases Nat.lt_or_ge y i with k | k
        · rw [r4 i k, ite_eq_left rfl]; omega
        · obtain rfl : y = i := by omega
          rw [r3, ite_eq_right (by omega)]; omega
      | succ d ih =>
        intro i h1 h2
        exact (hU.1 false i (by rw [s1 _ i (by omega) (by omega)]; omega)).trans ((ih (i + 1) (by omega) (by omega)).trans (hU.1 true i (by rw [s1 _ i (by omega) (by omega)]; omega)).symm)
    rcases Nat.lt_or_ge x i with h | h
    · rcases Nat.lt_or_ge i y with h' | h'
      · exact hU.2 i (by rw [r2 i h h']; omega)
      · exact right (K - i) i (by omega) h'
    · exact left i h
  · exact ⟨Tu b x i, hU.1 _ i (by rw [fanAboveHumpAll_side_on b hi]; omega)⟩

/-- **`x = y`: the walk has such passages.** -/
theorem fanAboveHumpAll_walk_ring (b : Bool) (hx : 0 < x) (hy : x ≤ K) : FanAboveHumpUse K (b, x) (!b, x) (fanAboveHumpAllSide K b x x) (fanAboveHumpAllRing K x) := by
  have s0 : ∀ a j, K ≤ j → fanAboveHumpAllSide K b x x a j = 0 := fun a j h => by unfold fanAboveHumpAllSide; rw [ite_eq_left h]
  have s1 : ∀ a j, j < K → fanAboveHumpAllSide K b x x a j = 1 := fun a j h => fanAboveHumpAll_side_one b a h (by omega)
  refine ⟨⟨fun a j h => fanAboveHumpAll_side_in b a h, fun i h => ?_⟩, fun ⟨a, i⟩ => ?_, fun U hU => fanAboveHumpAll_all (fun i => ?_) fun i hi => ⟨false, hU.1 _ i (by rw [s1 _ i hi]; omega)⟩⟩
  · by_contra k
    exact h (by unfold fanAboveHumpAllRing; rw [ite_eq_right (by omega)])
  · rw [Nat.even_iff]
    have two : (if a = b ∧ i = x then 1 else 0) + (if a = !b ∧ i = x then 1 else 0) = if i = x then 1 else 0 := by cases a <;> cases b <;> simp
    simp only [fanStatesDeg, Prod.mk.injEq]
    rw [add_assoc, two]
    unfold fanAboveHumpAllRing
    rcases i with _ | i
    · rw [s1 a 0 (by omega), ite_eq_right (show ¬0 = x by omega)]; simp
    · simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, false_or]
      rcases lt_trichotomy (i + 1) K with k | k | k
      · rw [s1 a i (by omega), s1 a (i + 1) k]; split_ifs <;> omega
      · rw [s1 a i (by omega), s0 a (i + 1) (by omega)]; split_ifs <;> omega
      · rw [s0 a i (by omega), s0 a (i + 1) (by omega)]; split_ifs <;> omega
  · induction i with
    | zero => exact fun _ => hU.2 0 (by simp [fanAboveHumpAllRing])
    | succ i ih =>
      intro hi
      exact (hU.1 false i (by rw [s1 _ i (by omega)]; omega)).symm.trans ((ih (by omega)).trans (hU.1 true i (by rw [s1 _ i (by omega)]; omega)))

/-! ### The price -/

/-- What one link adds to the price of the walk minus `39/20` times the price of the tour. -/
theorem fanAboveHumpAll_link {S : ℤ} {w : ℝ} {p k : ℕ} (hp : p ≤ 2) (hk : k ≤ 2) (h1 : (S : ℝ) ≤ w) (h2 : w ≤ 15 / 4 * S) : (p : ℝ) * w - 39 / 20 * (k * w) ≤ ((Py p k * S : ℤ) : ℝ) / 80 := by
  interval_cases p <;> interval_cases k <;> norm_num [fanAboveHumpAllPay] <;> linarith

/-- Weights between the size and `15/4` times the size.  `t`: the ladder is read from its other end. -/
def FanAboveHumpAllNear {V : Type} (t : Bool) (K : ℕ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) : Prop :=
  (∀ i ≤ K, (Sz K i : ℝ) ≤ rungsRung c w i ∧ rungsRung c w i ≤ 15 / 4 * Sz K i) ∧ ∀ a, ∀ j < K, (fanAboveHumpAllGap t K j : ℝ) ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ 15 / 4 * fanAboveHumpAllGap t K j

variable {V : Type} {c : Bool → ℕ → V} {w : Sym2 V → ℝ}

theorem fanAboveHumpAll_price {t : Bool} (h : FanAboveHumpAllNear t K c w) (p2 : ∀ a j, p a j ≤ 2) (q2 : ∀ i, q i ≤ 2) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (e : fanAboveHumpAllSum t K p m q n K ≤ 0) :
    fanStatesCost K c w p q ≤ 39 / 20 * fanStatesCost K c w m n := by
  have a1 : ∀ j ∈ Finset.range K, ((p false j : ℝ) * rungsSide c w false j + p true j * rungsSide c w true j) - 39 / 20 * ((m false j : ℝ) * rungsSide c w false j + m true j * rungsSide c w true j) ≤
      (((Py (p false j) (m false j) + Py (p true j) (m true j)) * fanAboveHumpAllGap t K j : ℤ) : ℝ) / 80 := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have x1 := fanAboveHumpAll_link (p2 false j) (m2 false j) (h.2 false j hj).1 (h.2 false j hj).2
    have x2 := fanAboveHumpAll_link (p2 true j) (m2 true j) (h.2 true j hj).1 (h.2 true j hj).2
    push_cast at x1 x2 ⊢
    linear_combination x1 + x2
  have a2 : ∀ i ∈ Finset.range (K + 1), (q i : ℝ) * rungsRung c w i - 39 / 20 * ((n i : ℝ) * rungsRung c w i) ≤ ((Py (q i) (n i) * Sz K i : ℤ) : ℝ) / 80 := fun i hi =>
    have hi := Finset.mem_range.1 hi
    fanAboveHumpAll_link (q2 i) (n2 i) (h.1 i (by omega)).1 (h.1 i (by omega)).2
  have b1 := Finset.sum_le_sum a1
  have b2 := Finset.sum_le_sum a2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at b1 b2
  have e' : ((fanAboveHumpAllSum t K p m q n K : ℤ) : ℝ) ≤ 0 := by exact_mod_cast e
  unfold fanAboveHumpAllSum at e'
  rw [Int.cast_add, Int.cast_sum, Int.cast_sum] at e'
  unfold fanStatesCost
  linear_combination b1 + b2 + e' / 80

theorem fanAboveHumpAll_side_two (a : Bool) (j : ℕ) : fanAboveHumpAllSide K b x y a j ≤ 2 := by unfold fanAboveHumpAllSide; split_ifs <;> omega
theorem fanAboveHumpAll_rung_two (i : ℕ) : fanAboveHumpAllRung K b b' x y i ≤ 2 := by unfold fanAboveHumpAllRung fanAboveHumpAllMeet; split_ifs <;> omega
theorem fanAboveHumpAll_ring_two (i : ℕ) : fanAboveHumpAllRing K x i ≤ 2 := by unfold fanAboveHumpAllRing; split_ifs <;> omega

/-- The same passages, from `t` to `s`. -/
theorem fanAboveHumpAll_swap (u : FanAboveHumpUse K s t m n) : FanAboveHumpUse K t s m n := ⟨u.inside, fun z => by rw [add_right_comm]; exact u.even z, u.all⟩

/-- **One walk for all weights**, if both columns are in the second half. -/
theorem fanAboveHumpAll_late {t : Bool} (hK3 : 3 ≤ K) (hx : x ≤ K) (hy : y ≤ K) (h1 : K ≤ 2 * x) (h2 : K ≤ 2 * y) (hne : (b, x) ≠ (b', y)) (hm : ¬(x = y ∧ 2 * x = K)) :
    ∃ p q, FanAboveHumpUse K (b, x) (b', y) p q ∧ ∀ (V : Type) (c : Bool → ℕ → V) (w : Sym2 V → ℝ), FanAboveHumpAllNear t K c w → ∀ m n, FanAboveHumpUse K (b, x) (b', y) m n → (∀ i, n i ≤ 2) → (∀ a j, m a j ≤ 2) →
      fanStatesCost K c w p q ≤ 39 / 20 * fanStatesCost K c w m n := by
  rcases lt_trichotomy x y with h | h | h
  · exact ⟨_, _, fanAboveHumpAll_walk b b' (by omega) h hy, fun V c w hw m n u n2 m2 => fanAboveHumpAll_price hw fanAboveHumpAll_side_two fanAboveHumpAll_rung_two n2 m2 (fanAboveHumpAll_total t u n2 m2 h hy h1 hK3)⟩
  · subst h
    obtain rfl : b' = !b := by revert hne; cases b <;> cases b' <;> simp
    exact ⟨_, _, fanAboveHumpAll_walk_ring b (by omega) hy, fun V c w hw m n u n2 m2 => fanAboveHumpAll_price hw fanAboveHumpAll_side_two fanAboveHumpAll_ring_two n2 m2 (fanAboveHumpAll_total_ring t u n2 m2 hy (by omega) hK3)⟩
  · exact ⟨_, _, fanAboveHumpAll_swap (fanAboveHumpAll_walk b' b (by omega) h hx), fun V c w hw m n u n2 m2 => fanAboveHumpAll_price hw fanAboveHumpAll_side_two fanAboveHumpAll_rung_two n2 m2 (fanAboveHumpAll_total t (fanAboveHumpAll_swap u) n2 m2 h hx h2 hK3)⟩

variable [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {Ok : (Sym2 V → ℝ) → Prop}

/-- **The plan with one walk**, both columns in the second half. -/
theorem fanAboveHumpAll_plan_late {t : Bool} (H : RungsLadder G B K c) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpAllNear t K c w)
    (hK3 : 3 ≤ K) (hx : x ≤ K) (hy : y ≤ K) (h1 : K ≤ 2 * x) (h2 : K ≤ 2 * y) (hne : (b, x) ≠ (b', y)) (hm : ¬(x = y ∧ 2 * x = K)) : ∃ l, ModesPlan G Ok B (c b x) (c b' y) (39 / 20) fun _ => l := by
  obtain ⟨p, q, u, hu⟩ := fanAboveHumpAll_late (t := t) hK3 hx hy h1 h2 hne hm
  obtain ⟨l, l1, l2⟩ := u.tour H hx hy hne
  refine ⟨l, fun _ _ => Or.inl rfl, fun _ => l1, fun w hw Q hQ => ?_⟩
  obtain ⟨m, n, u', n2, m2, hc⟩ := fanAboveHump_use H hx hy hQ
  exact (l2 w (nn w hw)).trans ((hu V c w (h w hw) m n u' n2 m2).trans (mul_le_mul_of_nonneg_left (hc w (nn w hw)) (by norm_num)))

omit [DecidableEq V] in
/-- The same ladder, read from its other end. -/
theorem fanAboveHumpAll_near_turn (h : FanAboveHumpAllNear false K c w) : FanAboveHumpAllNear true K (fun a j => c a (K - j)) w := by
  have e : ∀ i ≤ K, Sz K i = Sz K (K - i) := fun i hi => by unfold fanAboveHumpAllSize; rw [show K - (K - i) = i by omega, min_comm]
  refine ⟨fun i hi => ?_, fun a j hj => ?_⟩
  · rw [e i hi]; exact h.1 (K - i) (by omega)
  · have e1 : fanAboveHumpAllGap true K j = fanAboveHumpAllGap false K (K - (j + 1)) := e (j + 1) hj
    have e2 : rungsSide (fun a j => c a (K - j)) w a j = rungsSide c w a (K - (j + 1)) := by
      show w s(c a (K - j), c a (K - (j + 1))) = w s(c a (K - (j + 1)), c a (K - (j + 1) + 1))
      rw [show K - (j + 1) + 1 = K - j by omega, Sym2.eq_swap]
    rw [e1, e2]; exact h.2 a _ (by omega)

/-- **The plan with one walk**, both columns in the same half. -/
theorem fanAboveHumpAll_plan (H : RungsLadder G B K c) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpAllNear false K c w)
    (hK3 : 3 ≤ K) (hx : x ≤ K) (hy : y ≤ K) (half : (K ≤ 2 * x ∧ K ≤ 2 * y) ∨ (2 * x ≤ K ∧ 2 * y ≤ K)) (hne : (b, x) ≠ (b', y)) (hm : ¬(x = y ∧ 2 * x = K)) : ∃ l, ModesPlan G Ok B (c b x) (c b' y) (39 / 20) fun _ => l := by
  rcases half with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact fanAboveHumpAll_plan_late H nn h hK3 hx hy h1 h2 hne hm
  · have := fanAboveHumpAll_plan_late (b := b) (b' := b') (x := K - x) (y := K - y) H.turn nn (fun w hw => fanAboveHumpAll_near_turn (h w hw)) hK3 (by omega) (by omega) (by omega) (by omega)
      (fun e => hne (by rw [Prod.mk.injEq] at e ⊢; exact ⟨e.1, by omega⟩)) (by omega)
    simpa only [Nat.sub_sub_self hx, Nat.sub_sub_self hy] using this

/-- **Full-size links, any `n ≥ 3`, `s` and `t` in the same half**, not opposite each other in the middle column: ratio at most `39/20` for all `1 ≤ ϑ ≤ 15/4`, by a walk that does not look at the weights. -/
theorem fanAboveHumpAll_half {n : ℕ} (hn : 3 ≤ n) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (half : (n ≤ 2 * x ∧ n ≤ 2 * y) ∨ (2 * x ≤ n ∧ 2 * y ≤ n)) (hne : (b, x) ≠ (b', y)) (hm : ¬(x = y ∧ 2 * x = n)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ l, ModesGlobal I (39 / 20) fun _ => l) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 := by
  have pp : ∀ i : ℕ, (0 : ℝ) < 2 ^ min i (n - i) := fun i => by positivity
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2⟩ := fanAboveHumpLook_instance (n := n) (r := fun i => 2 ^ min i (n - i)) (α := fun i => 2 ^ min i (n - i)) (β := fun i => 2 ^ min i (n - i)) pp pp pp h1 hx hy hne
  have side : ∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j) := fun a j hj => by
    cases a
    exacts [e3 j hj, e2 j hj]
  have sz : ∀ i, ((Sz n i : ℤ) : ℝ) = 2 ^ min i (n - i) := fun i => by simp [fanAboveHumpAllSize]
  have near : ∀ w : Sym2 (Fin I.n) → ℝ, (∀ E ∈ I.G.edgeSet, I.lo E ≤ w E ∧ w E ≤ I.hi E) → FanAboveHumpAllNear false n c w := fun w hw => by
    refine ⟨fun i hi => ?_, fun a j hj => ?_⟩
    · have a : I.lo s(c false i, c true i) ≤ rungsRung c w i ∧ rungsRung c w i ≤ I.hi s(c false i, c true i) := hw _ (H.rung false hi).1
      have a' : I.lo s(c false i, c true i) = 2 ^ min i (n - i) := e1 i hi
      rw [hhi, a'] at a
      rw [sz]
      exact ⟨a.1, a.2.trans (mul_le_mul_of_nonneg_right h2 (pp i).le)⟩
    · have k : I.lo s(c a j, c a (j + 1)) ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ I.hi s(c a j, c a (j + 1)) := hw _ (H.side _ hj).1
      have k' : I.lo s(c a j, c a (j + 1)) = 2 ^ min j (n - j) := side a j hj
      rw [hhi, k'] at k
      rw [show ((fanAboveHumpAllGap false n j : ℤ) : ℝ) = 2 ^ min j (n - j) from sz j]
      exact ⟨k.1, k.2.trans (mul_le_mul_of_nonneg_right h2 (pp j).le)⟩
  obtain ⟨l, hl⟩ := fanAboveHumpAll_plan (b := b) (b' := b') (Ok := fun w => ∀ E ∈ I.G.edgeSet, I.lo E ≤ w E ∧ w E ≤ I.hi E) H (fun w hw u v huv => (I.lo_pos _ huv.1).le.trans (hw _ huv.1).1) near hn hx hy half hne hm
  rw [← g1, ← g2] at hl
  have gl : ModesGlobal I (39 / 20) fun _ => l := opposite_global le_rfl hl fun w hw => hw
  refine ⟨I, c, H, hv, hhi, e1, side, g1, g2, ⟨l, gl⟩, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by norm_num) ⟨_, gl⟩

/-- For `2 < ϑ < 941/251` this is below `min(ϑ, 2)`. -/
theorem fanAboveHumpAll_half_below {n : ℕ} (hn : 3 ≤ n) {θ : ℝ} (h1 : 2 < θ) (h2 : θ < 941 / 251) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (half : (n ≤ 2 * x ∧ n ≤ 2 * y) ∨ (2 * x ≤ n ∧ 2 * y ≤ n)) (hne : (b, x) ≠ (b', y)) (hm : ¬(x = y ∧ 2 * x = n)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ min θ 2 - 1 / 20 := by
  obtain ⟨I, c, H, hv, -, e1, e2, g1, g2, -, h⟩ := fanAboveHumpAll_half hn (by linarith) (h2.le.trans (by norm_num)) b b' hx hy half hne hm
  refine ⟨I, c, H, hv, e1, e2, g1, g2, fun J hJ => ⟨(h J hJ).1, (h J hJ).2.trans ?_⟩⟩
  rw [min_eq_right h1.le]
  norm_num

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpAll
